include("audit_spinfoam_full_interface_duration_composition.jl")

function cap_metric_seam_chart(T,M,w,tt,cut)
    # Intrinsic spatial-edge displacements at fixed time. The three
    # tangential vertex shifts are gauge. A normal shift changes no
    # intrinsic squared length at linear order on this flat slice.
    j=findall(k->k[1]==cut && iszero(overspanned_edges[k[2]][1]),M.key)
    offsets=[overspanned_edges[M.key[i][2]] for i in j]
    tangent=T.L[:,2:4]
    L=zeros(ComplexF64,length(j),3)
    for (k,d) in pairs(offsets)
        L[k,:]=expm1(im*dot(w.l,d[2:4])/M.n)*(transpose(tangent)*T.eta*T.L*d)*(2/M.n)
    end
    G=svd(L)
    g=G.U[:,1:3]
    @assert size(g,1)==7 && minimum(G.S)>0
    V=tt[1:length(j),1:2]
    F=svd(V-g*(g'*V))
    @assert minimum(F.S)>1e-10
    u=F.U[:,1:2]
    z=nullspace(hcat(g,u)')
    @assert size(z)==(7,2)
    (;j,g,u,z)
end

function cap_metric_direct_pin(p,R,L,E,idx,z;field=false)
    n=size(p.A,1); keep=setdiff(1:n,idx)
    U=sparse(nullspace(z'))
    V=hcat(cap_half_embed(keep,n),cap_half_embed(idx,n)*U)
    A=V'*p.A*V
    D=spdiagm(1 ./sqrt.(vec(maximum(abs,A;dims=2))))
    f=issparse(A) ? spinfoam_sparse_lu(D*A*D) : lu(Matrix(D*A*D))
    solve(x)=D*(f\(D*x))
    b=V'*R
    x=solve(b)
    for _ in 1:2
        x+=solve(b-A*x)
    end
    lifted=V*x
    r=(;K=E-L*lifted,residual=norm(A*x-b)/norm(b))
    field ? merge(r,(;stationary=-lifted)) : r
end

function cap_metric_outer_sources(p,tt)
    noaux=iszero(size(p.JD,1))
    g=p.g; o=p.o; i=p.i
    E=im*tt'*p.H[o,o]*tt
    R=vcat(noaux ? zeros(ComplexF64,0,size(tt,2)) : im*p.c*p.JD[:,o]*tt,
           im*p.H[i,o]*tt,zeros(ComplexF64,g,size(tt,2)))
    L=hcat(noaux ? zeros(ComplexF64,size(tt,2),0) : im*p.c*tt'*p.JD[:,o]',
           im*tt'*p.H[o,i],zeros(ComplexF64,size(tt,2),g))
    (;E,R,L)
end

function cap_metric_seam_response(p,tt,chart;direct=false)
    (;g,i)=p; (;E,R,L)=cap_metric_outer_sources(p,tt)
    fs=zeros(ComplexF64,size(chart.z,2),size(p.A,1))
    j=Dict(k=>h for (h,k) in pairs(i))
    aux=size(p.A,1)-length(i)-g
    ix=[aux+j[k] for k in chart.j]
    fs[:,ix]=chart.z'
    rhs=hcat(R,fs')
    solve(x)=p.D*(p.f\(p.D*x))
    q=solve(rhs)
    for _ in 1:2
        q+=solve(rhs-p.A*q)
    end
    @assert norm(p.A*q-rhs)/norm(rhs)<1e-8
    k=size(tt,2)
    Y=q[:,1:k]; Z=q[:,k+1:end]
    full=E-L*Y
    correction=(L*Z)*((fs*Z)\(fs*Y))
    gauge=norm(fs[:,aux+1:aux+length(i)]*p.A[aux+1:aux+length(i),end-g+1:end])
    pin=full+correction
    orthogonal=direct ? cap_metric_direct_pin(p,R,L,E,ix,chart.z) : nothing
    direct_error=direct ? norm(orthogonal.K-pin)/norm(orthogonal.K) : missing
    (;full,pin,correction,gauge,portcond=cond(fs*Z),orthogonal,direct_error)
end

function cap_metric_area_pins(Q,p,tt,chart,cut)
    # Keep all area variations induced by the seven intrinsic edge
    # values. Pin only the complementary face variations. The
    # projected area readout then has no residual metric column.
    face=findall(j->begin
        t,f=Q.face_addresses[j]; v=Q.face_types[f]
        t==cut && v[1]==v[5]==0
    end,eachindex(Q.face_addresses))
    A=Matrix(Q.A[face,chart.j])
    rest=setdiff(axes(Q.A,2),chart.j)
    @assert size(A)==(12,7) && norm(Q.A[face,rest])<1e-12norm(A)
    N=nullspace(A')
    j=Dict(k=>i for (i,k) in pairs(p.i))
    area=size(Q.X,1).+face
    metric=size(p.JD,1).+[j[k] for k in chart.j]
    (;E,R,L)=cap_metric_outer_sources(p,tt)
    both=cap_metric_direct_pin(p,R,L,E,vcat(metric,area),cat(chart.z,N;dims=(1,2)))
    only=cap_metric_direct_pin(p,R,L,E,area,N)
    (;both,only,nonmetric=size(N,2))
end

function cap_classical_factor(M,gamma)
    i=M.free; o=M.boundary; g=size(M.Q,2); H=gamma*M.H
    A=[im*H[i,i] M.Q; M.Q' spzeros(g,g)]
    D=spdiagm(1 ./sqrt.(vec(maximum(abs,A;dims=2))))
    f=spinfoam_sparse_lu(D*A*D)
    (;A,D,f,H,i,o,g,JD=spzeros(0,length(M.key)))
end

function cap_metric_seam_scan(n,axis,cells;gamma=.01)
    @assert iszero(n%4)
    T=continuum_fem_setup()
    reg=CappedSpin.grav_mesh_data(BigFloat.(T.L))
    data=CappedSpin.bloch_terms(CappedSpin.bloch_geometry(gamma))
    l=[j==axis ? 2pi*n/cells : 0. for j in 1:3]
    map(1:2) do band
        waves=[bloch_matched_wave(T,band*l,k) for k in 1:2]
        w=first(waves)
        mesh(steps)=bloch_matched_mesh(T,n,w.l,w.N;steps)
        F=mesh(n); H=mesh(n÷2)
        TT(M)=M.X*capped_tt_lift(M,w.l,waves).B
        f=TT(F); h=TT(H)
        chart=cap_metric_seam_chart(T,F,w,f,n÷2)
        Q=capped_spin_blocks(T,reg,data,F,w.l)
        micro(M)=cap_metric_factor(M===F ? Q : capped_spin_blocks(T,reg,data,M,w.l),M,gamma,gamma;
                                  local_area_chart=true,determinant_safe=true)
        function row(factor;areas=false)
            p=factor(F); z=cap_metric_seam_response(p,f,chart;direct=true)
            p0=factor(H); d=cap_metric_seam_chart(T,H,w,h,n÷4)
            a=cap_metric_seam_response(p0,h,d)
            E(K)=real_bloch_interleave(K)/n
            C=graviton_continuum_cap(T,w;weight=gamma)
            A(K)=graviton_bargmann(E(K),C.alpha).K
            ref=graviton_bargmann(C.E,C.alpha).K
            B=A(z.full); P=A(z.orthogonal.K); S=graviton_sew_coherent(A(a.full),A(a.full)).K
            R=norm(ref)
            r=(;seam=norm(S-B)/R,pinned_change=norm(P-B)/R,still_missing=norm(S-P)/R,
              gauge=z.gauge,condition=z.portcond,z.direct_error,direct_residual=z.orthogonal.residual,
              alignment=real(dot(vec(S-B),vec(P-B)))/max(norm(S-B)*norm(P-B),eps()))
            areas || return r
            pin=cap_metric_area_pins(Q,p,f,chart,n÷2)
            U=A(pin.only.K); W=A(pin.both.K)
            (;r...,area_only=norm(U-B)/R,both_change=norm(W-B)/R,
              both_remaining=norm(S-W)/R,pin.nonmetric,area_residual=max(pin.both.residual,pin.only.residual))
        end
        z=(;band,classical=row(M->cap_classical_factor(M,gamma)),micro=row(micro;areas=true))
        println("METRIC_SEAM ",(;n,axis,cells,z...));flush(stdout)
        z
    end
end

if abspath(PROGRAM_FILE)==@__FILE__
    setprecision(BigFloat,256); BLAS.set_num_threads(2)
    axis=parse(Int,ARGS[2]); ns=parse.(Int,ARGS[3:end])
    serialize(ARGS[1],[cap_metric_seam_scan(n,axis,12n) for n in ns])
end
