include("audit_spinfoam_full_interface_metric_seam.jl")

function cap_ray_open_fixture(T,reg,data,M,Q,w,cut;export_split=false)
    (;n,steps)=M
    l=w.l
    left=cap_half_open(T,reg,data,l,w.N,n,cut,:upper)
    right=cap_half_open(T,reg,data,l,w.N,n,steps-cut,:lower)
    C=cap_half_join(left,right;export_split)
    ci=cap_half_lookup(C.edge); fi=cap_half_lookup(C.face)
    e=[ci[x] for x in M.key]; f=[fi[x] for x in Q.face_addresses]
    gi=cap_half_lookup(C.G.keys); g=[gi[x] for x in Q.gauge_keys]
    @assert length(g)==length(gi)
    open=(;C.open.X,W=C.open.W[:,f],A=C.A[f,e],D=C.D[f,e],
           areas=C.areas[f],G=C.open.G[:,g])
    # Reconstruct the same outgoing ray chart by tetrahedron and face
    # keys rather than assuming an ordering for arrays from the two caps.
    J=bloch_matched_mesh(T,n,l,w.N;steps=cut)
    B=microscopic_cap_wedges(capped_spin_blocks(T,reg,data,J,l),data,J,l)
    chart=cap_channel_tangent(B,data)
    j=findall(p->p.t==cut,B.ports)
    rays=reduce(vcat,[2k-1:2k for k in j])
    key=[(p.tetkey,p.face,Tuple(p.offset),h) for p in B.ports[j] for h in 1:2]
    @assert key==left.ray_keys
    groups=findall(r->r[1]==cut,chart.groups)
    sh=reduce(vcat,[2k-1:2k for k in groups])
    ro=reduce(vcat,[3k-2:3k for k in groups])
    spins=findall(s->s[1]==cut,B.spins)
    face=[findfirst(==(s),Q.face_addresses) for s in B.spins[spins]]
    @assert all(!isnothing,face)
    S=chart.S[rays,sh]; R=chart.Rcap[rays,ro]; A=chart.A[rays,spins]
    ir=size(Q.X,1).+(1:length(rays))
    @assert length(ir)==size(C.ray_block,1)
    (;open,B,chart,J,sh,rays,face=Int.(face),S,R,A,ir,split=C.split,face_order=f,ray_block=C.ray_block)
end

function cap_ray_constraint_matrix(V,spin,area,geom,gauge)
    D=V'*spin
    H=D*area+V'*geom
    # Vertex re-embeddings tangent to the seam do not change its
    # physical metric. Use the same quotient as the metric-only test.
    H-=H*gauge*gauge'
    hcat(V',-D,-H)
end

function cap_ray_geometric_constraints(Q,F,port,chart,p,jet;area_scale)
    # Work in the raw ray chart. Strip the rotation directions from
    # both the fixed-area shapes and the lift of the face variations.
    R=port.R; S=port.S; A=port.A
    geom=S*jet.map[port.sh,:]
    n=F.n
    a=size(port.open.X,1).+port.face
    j=Dict(k=>i for (i,k) in pairs(p.i))
    h=size(p.JD,1).+[j[k] for k in chart.j]
    Y=nullspace(R'); N=nullspace(hcat(R,S)')
    # y = rotation + compensated area + metric shape + independent
    # shapes. Subtract actual quotient area, not only its metric part.
    area=Q.A[port.face,chart.j]
    constraint(V,G)=cap_ray_constraint_matrix(V,area_scale*A,area,G,chart.g)
    idx=vcat(port.ir,a,h)
    (;idx,normal=constraint(N,zero(geom)),intrinsic=constraint(Y,n^2*geom),Y,N,geom,jet)
end

function cap_ray_probe(T,reg,data,n,w,waves,cut,gamma)
    l=w.l; F=bloch_matched_mesh(T,n,l,w.N)
    Q=capped_spin_blocks(T,reg,data,F,l)
    tt=M->M.X*capped_tt_lift(M,l,waves).B
    f=tt(F); ms=cap_metric_seam_chart(T,F,w,f,cut)
    closed=cap_metric_factor(Q,F,gamma,gamma;local_area_chart=true,determinant_safe=true)
    z=cap_metric_seam_response(closed,f,ms;direct=true)
    port=cap_ray_open_fixture(T,reg,data,F,Q,w,cut)
    p=cap_metric_factor(port.open,F,gamma,gamma;local_area_chart=true,determinant_safe=true)
    x=cap_metric_seam_response(p,f,ms;direct=true)
    replay=norm(x.full-z.full)/norm(z.full)
    @assert replay<1e-7
    (;E,R,L)=cap_metric_outer_sources(p,f)
    sol=-p.D*(p.f\(p.D*R))
    for _ in 1:2
        sol-=p.D*(p.f\(p.D*(R+p.A*sol)))
    end
    # Match the geometric area Jacobian before combining the local
    # coherent-ray normalization and midpoint metric variables.
    G=Matrix{ComplexF64}(I,length(ms.j),length(ms.j))
    jet=cap_length_channels(port.B,port.chart,Q,port.J,l,vcat(G,G))
    area=jet.map[size(port.chart.S,2).+findall(s->s[1]==cut,port.B.spins),:]
    physical=Matrix(Q.A[port.face,ms.j])
    units=real(dot(vec(physical),vec(area)))/sum(abs2,physical)
    @assert norm(area-units*physical)<1e-9norm(area)
    c=cap_ray_geometric_constraints(Q,F,port,ms,p,jet;area_scale=n^2*units)
    np=length(port.ir); na=length(port.face)
    y=sol[port.ir,:]
    baseline=c.normal[:,1:np]*y
    s=-c.normal[:,np+1:end]*sol[c.idx[np+1:end],:]
    rel(a,b)=norm(a-b)/max(norm(a),norm(b),eps())
    auxarea=(n^2/2)*port.A*sol[c.idx[np+1:np+na],:]
    auxnormal=c.N'*auxarea
    closure_lift=(;uncompensated=norm(baseline)/max(norm(y),eps()),
        area_to_ray=norm(s)/max(norm(y),eps()),positive=rel(baseline,s),
        negative=rel(baseline,-s),half=rel(baseline,s/2),
        native=rel(baseline,auxnormal),native_opposed=rel(baseline,-auxnormal))
    interior=size(p.JD,1).+(1:length(p.i))
    function gauge_lift()
        G=Matrix(F.Q)
        k=size(p.JD,1)
        X=p.A[1:k,1:k]
        A=spdiagm(1 ./sqrt.(vec(maximum(abs,X;dims=2))))
        F1=spinfoam_sparse_lu(A*X*A)
        r=p.A[1:k,interior]*G
        Y=-A*(F1\(A*r))
        (;V=vcat(Y,G,zeros(ComplexF64,p.g,p.g)),residual=norm(X*Y+r)/max(norm(r),eps()),X,A,F1)
    end
    g=gauge_lift()
    function pin(C;metric=true)
        A=metric ? vcat(C,hcat(zeros(ComplexF64,size(ms.z,2),length(c.idx)-length(ms.j)),ms.z')) : C
        basis=Matrix(qr(A').Q[:,1:size(A,1)])
        ggap=norm(basis'*g.V[c.idx,:])/max(norm(g.V[c.idx,:]),eps())
        sol=cap_metric_direct_pin(p,R,L,E,c.idx,basis)
        (;K=sol.K,sol.residual,ggap)
    end
    normpin=pin(c.normal); geom=pin(c.intrinsic)
    shape=pin(c.intrinsic;metric=false)
    # The raw action couples the aux spin directly to the wedge.
    # The open wedge divides its boundary spin column by 2/n² before
    # inserting it in this matrix. Test that convention independently
    # of the total geometric spin readout.
    function native(V)
        a=hcat(V',-(n^2/2)*V'*port.A,zeros(ComplexF64,size(V,2),length(ms.j)))
        pin(a)
    end
    nc=native(c.N); ng=native(c.Y)
    @assert maximum((normpin.ggap,geom.ggap,shape.ggap,nc.ggap,ng.ggap))<1e-8
    # Check closure for every interior and exterior length driving
    # column before solving the metric equation, not just TT sources.
    F0=zeros(ComplexF64,size(c.N,2),size(p.JD,1))
    F0[:,port.ir]=c.N'
    F0[:,c.idx[np+1:np+na]]=-(n^2/2)*c.N'*port.A
    D=g.A; J=g.F1
    solveleft(b)=D*(J'\(D*b))
    Y=solveleft(F0')
    for _ in 1:2
        Y+=solveleft(F0'-g.X'*Y)
    end
    defect=norm(Y'*p.JD)
    ward=(;absolute=defect,relative=defect/max(norm(Y)*norm(p.JD),eps()),
           residual=norm(g.X'*Y-F0')/norm(F0))
    function half(t)
        M=bloch_matched_mesh(T,n,l,w.N;steps=t)
        U=capped_spin_blocks(T,reg,data,M,l)
        s=cap_metric_factor(U,M,gamma,gamma;local_area_chart=true,determinant_safe=true)
        v=tt(M); a=cap_metric_outer_sources(s,v)
        a.E-a.L*(s.D*(s.f\(s.D*a.R)))
    end
    e=graviton_continuum_cap(T,w;weight=gamma)
    K(a)=graviton_bargmann(real_bloch_interleave(a)/n,e.alpha).K
    source=graviton_sew_coherent(K(half(cut)),K(half(n-cut))).K
    ref=norm(graviton_bargmann(e.E,e.alpha).K)
    bare=K(x.full); pinned=K(x.orthogonal.K)
    err(a)=norm(K(a)-source)/ref
    delta(a)=norm(K(a)-pinned)/ref
    (;replay,units,gauge_solve=g.residual,closure_lift,
      base=norm(bare-source)/ref,metric=norm(pinned-source)/ref,
      closure=err(normpin.K),geometric=err(geom.K),ray_only=err(shape.K),
      closure_delta=delta(normpin.K),geometry_delta=delta(geom.K),
      native_closure=err(nc.K),native_shape=err(ng.K),
      native_closure_delta=delta(nc.K),native_shape_delta=delta(ng.K),ward,
      gauge=(normpin.ggap,geom.ggap,shape.ggap,nc.ggap,ng.ggap),
      residual=max(normpin.residual,geom.residual,shape.residual,nc.residual,ng.residual))
end

function cap_ray_seam_run(n,axis;gamma=.01)
    T=continuum_fem_setup()
    reg=CappedSpin.grav_mesh_data(BigFloat.(T.L))
    data=CappedSpin.bloch_terms(CappedSpin.bloch_geometry(gamma))
    map(Iterators.product(1:2,(n÷2,n÷4))) do (band,cut)
        l=[j==axis ? 2pi*band/12 : 0. for j in 1:3]
        waves=[bloch_matched_wave(T,l,k) for k in 1:2]
        z=cap_ray_probe(T,reg,data,n,first(waves),waves,cut,gamma)
        println("RAY_SEAM ",(;n,axis,band,cut,z...));flush(stdout)
        z
    end
end

if abspath(PROGRAM_FILE)==@__FILE__
    setprecision(BigFloat,256); BLAS.set_num_threads(2)
    axis=parse(Int,ARGS[2]); ns=parse.(Int,ARGS[3:end])
    serialize(ARGS[1],[cap_ray_seam_run(n,axis) for n in ns])
end
