include("audit_spinfoam_full_interface_ray_seam.jl")
include("spinfoam_continuum_stationary_microscopic_cubic.jl")

function cap_shape_cubic_solve(p,source)
    a=cap_metric_outer_sources(p,source)
    solve(b)=p.D*(p.f\(p.D*b))
    x=-solve(a.R)
    for _ in 1:2
        x-=solve(p.A*x+a.R)
    end
    @assert norm(p.A*x+a.R)<1e-8norm(a.R)
    (;x,a...)
end

function cap_shape_cubic_fixture(T,reg,data,M,W,cut)
    w=first(W); l=w.l; gamma=data.gamma; n=M.n
    q=capped_spin_blocks(T,reg,data,M,l)
    port=cap_ray_open_fixture(T,reg,data,M,q,w,cut)
    q0=merge(port.open,(;q.face_addresses,q.face_types))
    p=cap_metric_factor(q0,M,gamma,gamma;local_area_chart=true,determinant_safe=true)
    # The joined Gaussian uses rays anchored at the tetrahedron. The
    # geometric cubic wedge expects the ray in the face-anchor chart.
    phases=repeat([p.pp for p in port.B.ports if p.t==cut];inner=2)
    @assert length(phases)==length(port.ir)
    (;q,q0,p,port,phases)
end

function cap_shape_cubic_leg(T,reg,data,M,W,field,external,cut)
    (;q,q0,p,port,phases)=cap_shape_cubic_fixture(T,reg,data,M,W,cut)
    gamma=data.gamma; n=M.n
    closed=cap_metric_factor(q,M,gamma,gamma;local_area_chart=true,determinant_safe=true)
    direct=cap_shape_cubic_solve(closed,external.both)
    open=cap_shape_cubic_solve(p,external.both)
    skip=setdiff(axes(open.x,1),port.ir)
    replay=norm(open.x[skip,:]-direct.x)/norm(direct.x)
    @assert replay<1e-8
    f=copy(field); f[M.boundary,:]=external.both
    function pack(x;isopen=true)
        if !isopen
            return (;sol=cap_microscopic_decode(q,M,W,f,closed,x),port=nothing)
        end
        (;sol=cap_microscopic_decode(q0,M,W,f,p,x),port=phases.*x[port.ir,:])
    end
    aux=size(q0.X,1).+port.face
    ids=vcat(port.ir,aux)
    function impose(V)
        C=hcat(V',-(n^2/2)*V'*port.A)
        B=Matrix(qr(C').Q[:,1:size(C,1)])
        x=cap_metric_direct_pin(p,open.R,open.L,open.E,ids,B;field=true)
        @assert x.residual<1e-8 && norm(C*x.stationary[ids,:])<1e-8max(norm(x.stationary[ids,:]),eps())
        pack(x.stationary)
    end
    N=nullspace(hcat(port.R,port.S)')
    Y=nullspace(port.R')
    (;direct=pack(direct.x;isopen=false),full=pack(open.x),
      normal=impose(N),fixed=impose(Y),replay,p,q0,port,phases,open)
end

function cap_shape_cubic_gauge_leg(M,d,cut,component)
    # Match a physical displacement of one cell, supported on exactly
    # one internal vertex layer. Normalized M.Q columns alone do not
    # have a mesh-independent displacement normalization.
    j=1+4(cut-1)+component
    g=Array(M.Q[:,j])*(M.gauge_scale[j]/M.n)
    p=d.p; k=size(p.JD,1); r=p.A[1:k,k.+(1:length(M.free))]*g
    A=p.A[1:k,1:k]
    D=spdiagm(1 ./sqrt.(vec(maximum(abs,A;dims=2))))
    F=spinfoam_sparse_lu(D*A*D)
    z=-D*(F\(D*r))
    x=vcat(z,g,zeros(ComplexF64,p.g))
    # Include the exact microscopic dressing of the length gauge
    # generator, but do not clock-fix away the test displacement.
    gap=norm((p.A*x)[1:k+length(M.free)])/max(norm(p.A)*norm(x),eps())
    src=d.full.sol; q=d.q0
    field=zeros(ComplexF64,length(M.key)); field[M.free]=g
    a=size(q.X,1); b=size(q.W,2)
    v=p.area_frame*z[a+b+1:a+b+size(p.area_frame,2)]
    lift=zeros(ComplexF64,length(M.key))
    lift[M.free[p.area_pivots]]=z[a+b+1:a+b+size(p.area_frame,2)]./p.area_pivot_scales
    spins=z[a+1:a+b]
    twice(a)=hcat(a,a)
    sol=merge(src,(;field=twice(field),rays=twice(z[1:a]),spins=twice(spins),lift=twice(lift),
        v=twice(v),normalspin=twice(spins-q.areas.*v)))
    (;sol,port=twice(d.phases.*z[d.port.ir]),gap)
end

function cap_shape_cubic_scan(n;cuts=[n÷4,n÷2],axis_aligned=false,case=1,ward=false,gamma=.01)
    T=continuum_fem_setup(); prep=cap_cubic_cells(T)
    reg=CappedSpin.grav_mesh_data(BigFloat.(T.L))
    data=CappedSpin.bloch_terms(CappedSpin.bloch_geometry(gamma))
    # The oblique triad is the independent nonlinear reference. The
    # collinear triad reuses the quadratic bands as a separate check.
    case=axis_aligned ? 3 : case
    cov=cap_shape_triad(case)
    model=cap_cubic_inputs(T,prep,n,cov,(1,1,-1))
    sources=cap_stationary_external.(model.meshes,model.waves)
    ref=ComplexF64.(im*gamma*cap_stationary_continuum(T,prep,model.meshes,model.waves,sources).response)
    scale=norm(ref)
    labels=(:metric,:d,:plane,:variance,:ray,:spin)
    hybrid(z)=sum(getproperty(z,k) for k in labels)
    map(cuts) do cut
        solves=map(model.meshes,model.waves,model.fields,sources) do M,W,f,s
            cap_shape_cubic_leg(T,reg,data,M,W,f,s,cut)
        end
        function run(key;split=false)
            v=getproperty.(solves,key)
            if split
                cap_microscopic_insertion(data,prep,model,getproperty.(v,:sol);cut,ports=getproperty.(v,:port))
            else
                cap_microscopic_insertion(data,prep,model,getproperty.(v,:sol))
            end
        end
        direct=run(:direct)
        full0=run(:full); full=run(:full;split=true)
        normal=run(:normal;split=true)
        fixed=run(:fixed;split=true)
        fixed0=run(:fixed)
        normbase=norm(hybrid(direct))
        rel(u,v,k)=norm(getproperty(u,k)-getproperty(v,k))/max(norm(getproperty(v,k)),1e-7normbase)
        sep(u,v)=NamedTuple{labels}(Tuple(rel(u,v,k) for k in labels))
        row=(;n,cut,case,axis_aligned,scale,replay=maximum(getproperty.(solves,:replay)),
             uncut_insertion_replay=sep(full0,direct),split_insertion_replay=sep(full,direct),
             closure_only=sep(normal,full),shape_omission=sep(fixed,full),
             without_cut_vertex=sep(fixed0,full0),
             total_split=norm(hybrid(full)-hybrid(direct))/normbase,
             total_closure=norm(hybrid(normal)-hybrid(full))/normbase,
             total_shape=norm(hybrid(fixed)-hybrid(full))/normbase,
             metric_einstein=norm(direct.metric-ref)/max(scale,eps()),
             hybrid_einstein=norm(hybrid(direct)-ref)/max(scale,eps()))
        println("SHAPE_CUBIC ",row);flush(stdout)
        gauge=if ward
            # A genuine interior generator is a null direction of the
            # quadratic action. Its cubic insertion is tested against
            # independently solved exterior legs, not against a fit.
            map((1,4)) do component
                x=cap_shape_cubic_gauge_leg(model.meshes[1],solves[1],cut,component)
                v=vcat([x],getproperty.(solves[2:3],:full))
                g=cap_microscopic_insertion(data,prep,model,getproperty.(v,:sol);cut,ports=getproperty.(v,:port))
                y=(;component,quadratic_null=x.gap,cubic=norm(hybrid(g))/normbase,
                    metric=norm(g.metric)/normbase,deficit=norm(g.d)/normbase,
                    wedge=norm(g.ray+g.spin)/normbase)
                println("SHAPE_CUBIC_WARD ",(;n,cut,case,axis_aligned,y...));flush(stdout)
                y
            end
        else
            nothing
        end
        (;row,direct,full,normal,fixed,fixed0,ref,gauge)
    end
end

if abspath(PROGRAM_FILE)==@__FILE__
    setprecision(BigFloat,256); BLAS.set_num_threads(2)
    n=parse(Int,ARGS[2])
    serialize(ARGS[1],cap_shape_cubic_scan(n;axis_aligned="--axis" in ARGS,
        case="--oblique2" in ARGS ? 2 : 1,ward="--ward" in ARGS))
end
