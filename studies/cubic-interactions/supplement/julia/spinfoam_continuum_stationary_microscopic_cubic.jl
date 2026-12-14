include("spinfoam_continuum_stationary_regge_seam.jl")
isdefined(@__MODULE__,:cap_cut_lift) || include("spinfoam_continuum_cutoff_sew.jl")

function cap_microscopic_relative_normal(M,W,cut)
    # One-sided normal lift from the lower slab, made orthogonal to
    # the gauge of the complete interval. Its common-gauge complement
    # is the relative endpoint normal coordinate.
    L=bloch_matched_mesh(M.T,M.n,W[1].l,W[1].N;steps=cut)
    pos=Dict(M.key[i]=>j for (j,i) in pairs(M.free))
    v=zeros(ComplexF64,length(M.free))
    for j in 1:length(L.free)
        u=L.Q[j,end]; iszero(u) && continue
        v[pos[L.key[L.free[j]]]]=u
    end
    v-=M.Q*((M.Q'*M.Q)\(M.Q'*v))
    normalize(v)
end

function cap_microscopic_sewn_leg(Q,data,M,W,P,x,b,cut;robin=.7)
    l=W[1].l; m=size(Q.X,1); p=size(P.JD,1)
    split=cap_cut_lift(Q,data,M,l,cut,P.A,P.area_pivots)
    s=cap_cut_equilibrate(split.K)
    # The shared variable is the interior spatial-triangle spin.
    f=findall(v->v[1]==cut && Q.face_types[v[2]][1]==0 && Q.face_types[v[2]][5]==0,Q.face_addresses)
    freeze=m+split.nr .+ f
    @assert all(iszero,split.owners[freeze])
    normal=zeros(ComplexF64,size(P.A,1))
    normal[p .+ (1:length(M.free))]=cap_microscopic_relative_normal(M,W,cut)
    normal=split.E*normal
    rs=hcat(split.E*b,normal)
    chart=robin>0 ? cap_cut_robin_lift(s.K,s.D.*rs,split.owners,robin) : nothing
    own=isnothing(chart) ? cap_cut_safe_owners(s.K,split.owners) : (;own=chart.own,unsafe=0)
    out=isnothing(chart) ? cap_cut_split(s.K,s.D.*rs,own.own;crunch=freeze) :
                          cap_cut_split(chart.K,chart.R,chart.own;crunch=freeze)
    ids=1:length(s.D)
    z=s.D.*out.x[ids,:]
    k=size(x,2)
    restored=z[:,1:k]
    frozen=s.D.*out.conditional.x[ids,1:k]
    u=z[:,end]
    response=dot(normal,u)
    @assert abs(response)>1e-12
    n0=restored-u*((normal'*restored)/response)
    check=norm(split.E'*restored-x)/norm(x)
    @assert check<1e-6 && out.residual<1e-7 (;check,out.residual,width=out.width,
        stationary=norm(split.K*restored-split.E*b)/norm(b),embedding=norm(split.K*cap_cut_known_solution(split,x)-split.E*b)/norm(b))
    pack(z)=(;raw=split.E'*z,port=z[split.extra,:])
    (;restored=pack(restored),frozen=pack(frozen),normal_fixed=pack(n0),
      check,out.residual,width=out.width,unsafe=own.unsafe,spins=length(f),
      ports=isnothing(chart) ? 0 : chart.nr)
end

function cap_microscopic_decode(Q,M,W,field,P,x)
    cap_quantum_leg_readout(Q,M,W,field,x;res=0.,
        c=P.c,gamma=2P.c,area_frame=P.area_frame,
        area_pivots=P.area_pivots,area_pivot_scales=P.area_pivot_scales)
end

function cap_microscopic_prescribed_aux(Q,M,p,z,trial)
    w=size(p.JD,1)
    A=p.A[1:w,1:w]
    D=spdiagm(1 ./sqrt.(vec(maximum(abs,A;dims=2))))
    F=spinfoam_sparse_lu(D*A*D)
    Y=-im*p.c*p.JD*trial
    ds(r)=D*(F\(D*r))
    a=ds(Y); a+=ds(Y-A*a)
    err=norm(A*a-Y)/max(norm(Y),eps())
    @assert err<1e-8
    # The trial is already in the output clock chart. Keep the
    # auxiliary data solved at precisely that metric, without a
    # second infinitesimal clock projection at roundoff scale.
    nr=size(Q.X,1); ns=size(Q.W,2); np=size(p.area_frame,2)
    lift=zeros(ComplexF64,size(trial))
    m=a[nr+ns.+(1:np),:]
    lift[M.free[p.area_pivots],:]=m./p.area_pivot_scales
    u=p.area_frame*m
    spins=a[nr.+(1:ns),:]
    v=merge(z,(;field=trial,rays=a[1:nr,:],spins,lift,v=u,normalspin=spins-Q.areas.*u))
    (;v,err)
end

function cap_microscopic_wedge_cubic(data,M,sol;cut=0,ports=nothing,drop_cut_ray=false,pols=CAP_CUBIC_POLS)
    n=M.n; steps=M.steps; gamma=data.gamma
    A=zeros(ComplexF64,length(pols)); B=copy(A); S=copy(A); cutA=copy(A); cutS=copy(A)
    # Each cubic wedge monomial has one factor from every leg. A pure
    # length leg has neither rays nor a spin insertion. Keep the full
    # path for explicit split ports and for wedge counting on a cut.
    if cut==0 && isnothing(ports) && any(s->iszero(s.rays) && iszero(s.spins),sol)
        return (;bulk=A,exterior=B,spin=S,cutA,cutS)
    end
    pos=Dict(k=>i for (i,k) in pairs(sol[1].face_addresses))
    count=0
    for s in data.terms
        ns=length(s.ids); off=round.(Int,s.ts)
        times=vec(off[1,:]); lo,hi=extrema(times)
        spatial=[bxphase(W[1].l,d,n) for W in M.waves,d in eachcol(off)]
        leftdim=length(s.left.g_ids)+length(s.left.z_ids)
        port=CappedSpin.BR.spinor_part(Matrix{ComplexF64}(I,2,2),normalize(s.left.G\s.left.z),Int[],[ns+1,ns+2])
        crossing=cut>0 && hi>lo
        crossing && (count+=1)
        for t in -hi:steps-1-lo
            live=findall(j->0<=t+times[j]<steps,1:ns)
            isempty(live) && continue
            ids=data.m.*(t.+times[live]).+s.ids[live]
            split=crossing && t==cut-hi
            interior=length(live)==ns
            spinidx=get(pos,(t,s.face),0)
            for (j,p) in pairs(pols)
                x=zeros(ComplexF64,ns+2,3)
                for k in 1:3
                    x[live,k]=spatial[k,live].*sol[k].rays[ids,p[k]]
                    if split && !drop_cut_ray
                        x[ns+1:end,k]=ports[k][2count-1:2count,p[k]]
                    end
                end
                jet=if split
                    cap_link_jet(s.left,port,x,gamma)+cap_link_jet(port,s.right,x,gamma)
                elseif interior
                    cap_link_jet(s.left,s.right,x,gamma)
                elseif first(live)>leftdim
                    cap_link_jet(port,s.right,x,gamma)
                else
                    cap_link_jet(s.left,port,x,gamma)
                end
                wedge=2n*data.area[s.face]*jet[8]
                if interior
                    A[j]+=wedge
                else
                    B[j]+=wedge
                end
                split && (cutA[j]+=wedge)
                if !iszero(spinidx)
                    sv=n^3*cap_wedge_spin_mixed(jet,ntuple(k->sol[k].spins[spinidx,p[k]],3))
                    S[j]+=sv
                    split && (cutS[j]+=sv)
                end
            end
        end
    end
    @assert cut==0 || count==24
    (;bulk=A,exterior=B,spin=S,cutA,cutS)
end

function cap_microscopic_insertion(data,prep,model,sol;pols=CAP_CUBIC_POLS,kw...)
    q=cap_cubic_contract(model.layout,getproperty.(sol,:field),model.n;pols)
    a=cap_area_constraint_vertex(model,data,sol;pols)
    d=cap_deficit_vertex(model,prep.cells,sol,data.gamma;pols)
    w=cap_microscopic_wedge_cubic(data,model,sol;pols,kw...)
    (;metric=im*data.gamma*q,d,plane=a.plane,variance=a.variance,
       ray=w.bulk+w.exterior,spin=w.spin,cutA=w.cutA,cutS=w.cutS)
end

function cap_microscopic_cubic_scan(n;steps=n,gamma=.01,robin=.7,cuts=unique([steps÷4,steps÷2,3steps÷4]))
    T=continuum_fem_setup(); prep=cap_cubic_cells(T)
    reg=CappedSpin.grav_mesh_data(BigFloat.(T.L))
    data=CappedSpin.bloch_terms(CappedSpin.bloch_geometry(gamma))
    cov=([.83,-.10,.21],[.16,.64,-.17],[-.99,-.54,-.04])
    model=cap_cubic_inputs(T,prep,n,cov,(1,1,-1);steps)
    sources=cap_stationary_external.(model.meshes,model.waves)
    legs=map(model.meshes,model.waves,model.fields,sources) do M,W,F,S
        q=capped_spin_blocks(T,reg,data,M,W[1].l)
        P=cap_metric_factor(q,M,gamma,gamma)
        field=copy(F); field[M.boundary,:]=S.both
        b=-vcat(im*P.c*P.JD[:,P.o]*S.both,im*P.H[P.i,P.o]*S.both,zeros(ComplexF64,P.g,2))
        x=P.D*(P.f\(P.D*b))
        x+=P.D*(P.f\(P.D*(b-P.A*x)))
        (;q,P,field,b,x)
    end
    decode(xs)=map(legs,model.meshes,model.waves,xs) do d,M,W,x
        cap_microscopic_decode(d.q,M,W,d.field,d.P,x)
    end
    bypass=cap_microscopic_insertion(data,prep,model,decode(getproperty.(legs,:x)))
    labels=(:metric,:d,:plane,:variance,:ray,:spin)
    floor=1e-6norm(bypass.metric)
    relative(u,v,k)=norm(getproperty(u,k)-getproperty(v,k))/max(norm(getproperty(v,k)),floor)
    normmap(u)=NamedTuple{labels}(Tuple(norm(getproperty(u,j)) for j in labels))
    magnitudes=normmap(bypass)
    println("CAP_MICRO_CUBIC_DIRECT ",(;n,steps,gamma,magnitudes,floor));flush(stdout)
    ref=im*gamma*cap_stationary_continuum(T,prep,model.meshes,model.waves,sources).response
    classic=cap_stationary_unpack.(model.meshes,cap_stationary_dirichlet.(model.meshes),getproperty.(sources,:both))
    ctrl=cap_cubic_normal_clock.(model.meshes,model.waves,classic)
    regge=im*gamma*cap_cubic_contract(model.layout,getproperty.(ctrl,:field),n)
    # The retained terms form one explicit hybrid action jet. This
    # does not include a nonlinear measure or a full EPRL vertex.
    hybrid=sum(getproperty(bypass,j) for j in labels)
    println("CAP_MICRO_CUBIC_REFERENCE ",(;n,steps,
        classical=Float64(norm(regge-ref)/norm(ref)),
        dressed_metric=Float64(norm(bypass.metric-ref)/norm(ref)),
        partial_hybrid=Float64(norm(hybrid-ref)/norm(ref)),
        auxiliary_vs_metric=norm(hybrid-bypass.metric)/norm(bypass.metric)))
    flush(stdout)
    for cut in cuts
        solves=map(legs,model.meshes,model.waves) do d,M,W
            cap_microscopic_sewn_leg(d.q,data,M,W,d.P,d.x,d.b,cut;robin)
        end
        function run(k;drop_cut_ray=false)
            v=getproperty.(solves,k)
            cap_microscopic_insertion(data,prep,model,decode(getproperty.(v,:raw));
                                     cut,ports=getproperty.(v,:port),drop_cut_ray)
        end
        f=run(:restored); s=run(:frozen); q=run(:normal_fixed)
        p=run(:restored;drop_cut_ray=true)
        error(v)=NamedTuple{labels}(Tuple(relative(v,bypass,j) for j in labels))
        println("CAP_MICRO_CUBIC_SPLIT ",(;n,steps,cut,gamma,robin,
            stationary=maximum(getproperty.(solves,:check)),seam_width=getproperty.(solves,:width),
            robin_ports=getproperty.(solves,:ports),
            frozen_spins=getproperty.(solves,:spins),agreement=error(f),freeze_error=error(s),
            normal_fixed_error=error(q),cut_ray_error=error(p),cut_ray=norm(f.cutA),cut_spin=norm(f.cutS)))
        flush(stdout)
        @assert maximum(error(f))<1e-5
    end
end

if abspath(PROGRAM_FILE)==@__FILE__
    setprecision(BigFloat,256); BLAS.set_num_threads(2)
    let n=parse(Int,ARGS[1]), robin=length(ARGS)>1 ? parse(Float64,ARGS[2]) : .7
        locations="--reference" in ARGS ? Int[] : "--middle" in ARGS ? [n÷2] : [n÷4,n÷2,3n÷4]
        cap_microscopic_cubic_scan(n;robin,cuts=locations)
    end
end
