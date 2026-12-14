include("audit_native_cutoff_exchange.jl")
include("audit_native_exact_complex_shell.jl")
include("audit_regge_exact_shell_tree.jl")
include("regge_high_precision_poles.jl")

const REFLECTED_SIGNS=(-1,-1,1,1)

function reflected_shell_kinematics(shared,separation,angle)
    (;T,transfer)=shared
    delta=separation*[.11,-.16,.13]
    tree_balanced_momenta(T,transfer/2+delta,transfer/2-delta,angle)
end

function reflected_cutoff_term(root,omega,f,g,scale)
    c=root.contraction
    -scale*c.left(g)*c.source(f)/(c.slope*(omega-root.z))
end

function reflected_cutoff_seed(T,n,l)
    n<4096 && return nothing
    asymptote=only(cubic_cutoff_asymptotes(T,l))
    asymptote.z*n+asymptote.intercept
end

function reflected_bare_cutoff_root(T,n,l,gamma)
    A=shell_regge_pencil(T,l,n,gamma)
    S=shell_scaled(A)
    m,h,p=S.P
    phi(z)=cis(z/n)
    symbol(z)=h+m/phi(z)+p*phi(z)
    function residue(z,a,b)
        slope=dot(a,(im/n)*(p*phi(z)-m/phi(z))*b)
        (;slope,source=f->dot(a,S.D*f),left=g->sum(g.*(S.D*b)))
    end
    # The limiting lattice pole and its first spatial derivative identify
    # this same branch even when the companion pencil loses accuracy.
    seed=reflected_cutoff_seed(T,n,l)
    cutoff_exchange_residue(T,n,l,(;symbol,residue),nothing,true;seed)
end

function reflected_bare_gauge(T,l,z,n,gamma,direction,norm_length)
    x=zeros(promote_type(ComplexF64,eltype(T.L),typeof(z)),19)
    for (j,e) in pairs(overspanned_edges)
        phase=z^e[1]*cis(dot(l,e[2:4])/n)
        x[j]=2dot(T.L*e,T.eta*direction)*(phase-1)/n^2
    end
    x*=norm_length/norm(x)
    A=shell_regge_pencil(T,l,n,gamma)
    H=A[1]/z+A[2]+A[3]*z
    @assert norm(H[1:15,:]*x)<1e-11norm(H[1:15,1:15])*norm(x)
    x
end

function reflected_bare_profile(T,l,z,n,u,polarization)
    # Compare the length polarization after minimizing over the four exact
    # vertex-displacement directions at this same lattice momentum.
    q=1:15
    G=reduce(vcat,[begin
        v=T.L*e
        phase=z^e[1]*cis(dot(l,e[2:4])/n)
        (2*(phase-1)/n^2)*transpose(T.eta*v)
    end for e in overspanned_edges])
    target=[begin
        v=T.L*e
        a=(e[1]*log(z)+im*dot(l,e[2:4])/n)/2
        kernel=iszero(a) ? 1 : exp(a)*sinh(a)/a
        (transpose(v)*polarization*v)*kernel/n^2
    end for e in overspanned_edges]
    delta=G*(qr(G)\(target-u[q]))
    moved=copy(u)
    moved[q].+=delta
    (;moved,error=norm(moved[q]-target)/norm(target),displacement=norm(delta)/norm(u[q]))
end

function reflected_refine_bare_shell(T,Tbig,L0,n,gamma,rough;retain_precision=false)
    (;branch,ρ,w)=rough
    s=(L0[1]+L0[2])/2
    d=-L0[3]-s
    incoming=[regge_precise_poles(T,Tbig,L0[j],n,-1,gamma;seed=w[j].ω,retain_precision)[branch[j]] for j in 1:2]
    function sample(r)
        L=[L0[1],L0[2],-s-r*d,-s+r*d]
        out=[regge_precise_poles(T,Tbig,L[j],n,1,gamma;seed=w[j].ω,retain_precision)[branch[j]] for j in 3:4]
        poles=vcat(incoming,out)
        (;L,w=poles,closure=sum(p->p.ω,poles))
    end
    for _ in 1:6
        a=sample(ρ)
        abs(a.closure)<1e-13 && return (;branch,ρ,a.L,a.w)
        h=1e-4
        slope=(sample(ρ+h).closure-sample(ρ-h).closure)/(2h)
        step=a.closure/slope
        @assert abs(step)<.025 (;n,branch,step,a.closure)
        ρ-=step
    end
    error("High precision reflected shell did not balance at n=$n, branch=$branch")
end

function reflected_shell_bare(shared,n,L0,branches,rec,Tbig=nothing;precise_vertices=false)
    (;T,transfer)=shared
    gamma=shared.setup.data.gamma
    probe=cap_cubic_wave(T,L0[1],1,-1)
    directions=(probe.N,normalize(T.L[:,2]))
    pole_solver(T,l,n,s,gamma)=shell_real_poles(T,l,n,-s,gamma)
    configs=if precise_vertices && n>=1024
        # Use the continuum centers in the Hermitian pair solver. At fine
        # spacing the double companion pencil can misresolve the splitting.
        seeds=[(;ω=cap_cubic_wave(T,L0[j],1,REFLECTED_SIGNS[j]).ct) for j in 1:4]
        [(;branch,ρ=1.,w=seeds) for branch in branches]
    else
        shell_balanced_configuration(T,L0,n,gamma;branch_list=branches,pole_solver,radial_bracket=(.4,1.6))
    end
    root=reflected_bare_cutoff_root(T,n,transfer,gamma)
    inverse=isnothing(Tbig) ? shell_regge_inverse : (_,l,z,n,g,f)->regge_precise_inverse(Tbig,l,z,n,g,f)
    map(configs) do rough
        X=isnothing(Tbig) ? rough : reflected_refine_bare_shell(T,Tbig,L0,n,gamma,rough;retain_precision=precise_vertices)
        (;branch,ρ,L,w)=X
        Z=getproperty.(w,:z)
        closure=sum(x->x.ω,w)
        @assert abs(closure)<1e-7 && norm(sum(L))<1e-12 (;closure,ρ)
        l=precise_vertices ? map(x->BigFloat.(x),L) : L
        legs=[shell_tensor_leg(T,L[j],w[j],n,REFLECTED_SIGNS[j]) for j in 1:4]
        U=getproperty.(legs,:u)
        A=shell_tree_amplitude(T,rec,n,gamma,U,l,Z;inverse)
        k=[cap_cubic_wave(T,L0[j],1,REFLECTED_SIGNS[j]).k for j in 1:4]
        H=[sum(ComplexF64(legs[j].tt[p])*cap_cubic_wave(T,L0[j],p,REFLECTED_SIGNS[j]).polcov for p in 1:2) for j in 1:4]
        @assert norm(sum(k))<1e-10
        V=sqrt(-det(T.L'*T.eta*T.L))
        target=im*V*(eh_quartic(k,H)-sum(eh_dedonder_exchange(k,H)))
        profile=map(eachindex(U)) do j
            h=sum(legs[j].tt[p]*cap_cubic_wave(T,L[j],p,REFLECTED_SIGNS[j]).polcov for p in 1:2)
            reflected_bare_profile(precise_vertices ? Tbig : T,l[j],Z[j],n,U[j],h)
        end
        aligned=shell_tree_amplitude(T,rec,n,gamma,getproperty.(profile,:moved),l,Z;inverse).actual
        f=shell_force(rec,U[1:2],l[1:2],Z[1:2],n,gamma)
        g=shell_force(rec,U[3:4],l[3:4],Z[3:4],n,gamma)
        part=reflected_cutoff_term(root,w[1].ω+w[2].ω,f,g,n^4/gamma)
        ward=map(directions) do d
            normalized=reflected_bare_gauge(precise_vertices ? Tbig : T,l[1],Z[1],n,gamma,d,norm(U[1][1:15]))
            shell_tree_amplitude(T,rec,n,gamma,vcat([normalized],U[2:4]),l,Z;inverse).actual
        end
        result=(;n,bare=true,branch,ρ,closure,A...,target,part,ward,
            cutoff=root.z,root.test,aligned,profile=getproperty.(profile,:error),
            gauge_shift=getproperty.(profile,:displacement))
        println("REFLECTED EXACT CUTOFF ",result)
        flush(stdout)
        result
    end
end

function reflected_shell_micro(shared,n,L0,branches;precise=false,precise_vertices=false,data=shared.setup.data)
    (;T,transfer,setup)=shared
    geometry=precise_vertices ? regge_precise_geometry(T) : T
    M=[open_tree_medium(n,7,l,shared) for l in L0]
    slots=open_tree_slots(first(M))
    @assert all(m->open_tree_slots(m)==slots,M)
    rec=open_tree_records(first(M),shared;geometry,data)
    @assert maximum(abs(x[1]) for r in vcat(rec.metric,rec.wedge,rec.area) for x in r.ξ)<=1
    if precise_vertices
        wedge=first(rec.wedge)
        x=[.1cis(.53i*j)+.07cos(.22i+2j) for i in 1:length(wedge.ids)-1,j in 1:3]
        baseline=cap_link_jet(wedge.left,wedge.right,x,setup.data.gamma)
        high=native_link_jet(wedge.left,wedge.right,Complex{BigFloat}.(x),rec.γ)
        @assert norm(high-baseline)<1e-12norm(baseline)
    end
    gamma=rec.γ
    P=native_laurent_terms(M[1],rec;geometry,data)
    native_laurent_match(M[1],P)
    native_laurent_match(M[3],P)
    D=spdiagm(M[1].C.f.d)
    B=map(l->native_complex_readout(T,l,n,slots,P.na),L0)
    s=sum(L0[1:2])/2; d=-L0[3]-s
    dir=(zero(d),zero(d),-d,d)
    W=map(1:4) do j
        p=cap_cubic_wave(T,L0[j],1,REFLECTED_SIGNS[j]).ct
        seeds=if precise
            R=(B[j]*D)/opnorm(B[j]*D)
            chart=native_complex_tt(P,D,R,L0[j],Complex{BigFloat}(p),dir[j];precise)
            sort(p.+eigvals(ComplexF64.(-(chart.Mω\chart.M)));by=real)
        else
            side=REFLECTED_SIGNS[j]==1 ? :left : :right
            modes=tree_tensor_pencil(M[j],side)
            sort!([p-im*n*log(z/cis(p/n)) for z in modes.z];by=real)
        end
        poles=sort!([native_complex_pole(P,D,B[j],L0[j],q,dir[j];precise,retain_precision=precise_vertices) for q in seeds];by=q->real(q.ω))
        if precise
            opposite=cap_cubic_wave(T,L0[j],1,-REFLECTED_SIGNS[j]).ct
            @assert maximum(abs(q.ω-p) for q in poles)<.45abs(opposite-p)
            @assert abs(dot(poles[1].tt,poles[2].tt))<.95 && all(q->REFLECTED_SIGNS[j]*imag(q.ω)>0,poles)
        else
            @assert maximum(abs(poles[i].ω-seeds[i]) for i in 1:2)<1e-6
        end
        poles
    end
    channel=open_tree_medium(n,7,transfer,shared)
    @assert open_tree_slots(channel)==slots
    seed=reflected_cutoff_seed(T,n,transfer)
    root=cutoff_exchange_residue(T,n,transfer,cutoff_exchange_kernel(channel,false),setup,false;seed)
    map(branches) do branch
        (;w,Q,ρ,closure)=native_balance_complex_poles(L0,n,branch,P,D,B,W,dir;track=true,precise,retain_precision=precise_vertices)
        println("REFLECTED CUTOFF SHELL BALANCED ",(;n,branch,ρ,closure));flush(stdout)
        A=native_shell_observable(T,L0,n,gamma,P,D,rec,w,Q;first_sign=-1,precise)
        (;x,momenta)=native_shell_vertex_inputs(rec,w,Q)
        f=native_shell_cubic_source(rec,x[1:2],momenta[1:2],w[1].z*w[2].z)
        g=native_shell_cubic_source(rec,x[3:4],momenta[3:4],w[3].z*w[4].z)
        if branch==first(branches)
            reference=spectral_force(rec,x[1:2],momenta[1:2])[:,SPECTRAL_SLICE]
            check=norm(f-reference)/norm(reference)
            @assert check<1e-7 check
            println("REFLECTED CUTOFF CENTRAL SOURCE CHECK ",(;n,check));flush(stdout)
        end
        part=reflected_cutoff_term(root,w[1].ω+w[2].ω,f,g,n^4/gamma)
        directions=(M[1].G.w.N,normalize(T.L[:,2]))
        ward=map(directions) do d
            gauge=spectral_probe(M[1],w[1].z,d;output=eltype(w[1].x)).g[:,SPECTRAL_SLICE]
            gauge*=norm(w[1].x[slots.q])/norm(gauge[slots.q])
            substituted=vcat([merge(w[1],(;x=gauge))],w[2:4])
            native_shell_response(n,gamma,P,D,rec,substituted,Q;precise).actual
        end
        result=(;n,bare=false,branch,ρ,closure,A...,part,ward,cutoff=root.z,root.test)
        println("REFLECTED EXACT CUTOFF ",result)
        flush(stdout)
        result
    end
end

function reflected_shell_summary(results,transfer)
    (;n,bare)=first(results)
    actual=getproperty.(results,:actual)
    target=getproperty.(results,:target)
    relative=norm(actual-target)/norm(target)
    aligned=bare ? norm(getproperty.(results,:aligned)-target)/norm(target) : nothing
    ward=getproperty.(results,:ward)
    println("REFLECTED EXACT CUTOFF SUMMARY ",(;n,bare,transfer,branches=length(results),relative,aligned,
        normal=norm(first.(ward)),tangential=norm(last.(ward)),cutoff=norm(getproperty.(results,:part)),
        closure=maximum(abs(r.closure) for r in results)))
    flush(stdout)
end

if abspath(PROGRAM_FILE)==@__FILE__
    angle=let j=findfirst(s->startswith(s,"--angle="),ARGS)
        isnothing(j) ? .7 : parse(Float64,split(ARGS[j],'=')[2])
    end
    separation=let j=findfirst(s->startswith(s,"--separation="),ARGS)
        isnothing(j) ? 1. : parse(Float64,split(ARGS[j],'=')[2])
    end
    geometry=cutoff_exchange_geometry()
    selection=findfirst(s->startswith(s,"--transfer="),ARGS)
    if !isnothing(selection)
        transfer=parse.(Float64,split(split(ARGS[selection],'=')[2],','))
        @assert length(transfer)==3 && norm(transfer)>0
        geometry=merge(geometry,(;transfer))
    end
    if "--continuum-only" in ARGS
        L0=reflected_shell_kinematics(geometry,separation,angle)
        continuum_spectral_ward(geometry.T,L0[[4,3,1,2]])
        exit()
    end
    shared=cutoff_exchange_setup(.01;geometry)
    L0=reflected_shell_kinematics(shared,separation,angle)
    branches="--all" in ARGS ? vec(collect(Iterators.product(fill(1:2,4)...))) :
        [(1,1,1,1),(2,2,1,1),(2,2,2,2)]
    select=findfirst(s->startswith(s,"--branch="),ARGS)
    if !isnothing(select)
        digits=collect(split(ARGS[select],'=')[2])
        @assert length(digits)==4 && all(in(('1','2')),digits)
        branches=[ntuple(j->Int(digits[j]-'0'),4)]
    end
    bare="--bare" in ARGS
    precise_frames="--precise-frames" in ARGS
    @assert !precise_frames || !bare
    precise_vertices="--precise-vertices" in ARGS || precise_frames
    precise="--precise" in ARGS || precise_vertices
    Tbig=bare && (precise || precise_vertices) ? regge_precise_geometry(shared.T) : nothing
    rec=if bare && precise_vertices
        shell_metric_records(Tbig;output=BigFloat)
    elseif bare
        shell_metric_records(shared.T)
    else
        nothing
    end
    data=if precise_frames
        L=BigFloat.(shared.T.L)
        CappedSpin.bloch_terms(CappedSpin.bloch_geometry(.01;metric=L'*shared.T.eta*L);output=BigFloat)
    else
        shared.setup.data
    end
    for n in parse.(Int,filter(s->!startswith(s,"--"),ARGS))
        results=if bare
            reflected_shell_bare(shared,n,L0,branches,rec,Tbig;precise_vertices)
        else
            reflected_shell_micro(shared,n,L0,branches;precise,precise_vertices,data)
        end
        reflected_shell_summary(results,shared.transfer)
    end
end
