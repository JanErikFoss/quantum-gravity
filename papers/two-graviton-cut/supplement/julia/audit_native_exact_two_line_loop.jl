include("audit_native_exact_complex_shell.jl")

function exact_loop_condensed_response(condensed,n,gamma)
    scale=gamma/n^4
    A=condensed.f
    S=condensed.B
    constant=A.H0+A.Am+A.Ap
    ω->begin
        h=im*ω/n
        H=constant+expm1(-h)*A.Am+expm1(h)*A.Ap
        scale*(S*(H\S'))
    end
end

function exact_loop_line(P,D,B,l;gamma=.01,reuse=true,condensed=nothing)
    scale=gamma/P.n^4
    R= B*D
    rhs=Matrix(R')
    fresh(ω)=begin
        H=D*native_laurent_eval(P,l,cis(ω/P.n))*D
        scale*(R*(spinfoam_sparse_lu(H)\rhs))
    end
    if !isnothing(condensed)
        f=exact_loop_condensed_response(condensed,P.n,gamma)
        w1=.23+.049im
        w2=-.091+.0021im
        @assert all(norm(f(w)-fresh(w))<1e-6norm(fresh(w)) for w in (w1,w2))
        return (;P,D,B,l,f,scale)
    elseif !reuse
        return (;P,D,B,l,f=fresh,scale)
    end
    # At fixed spatial momentum the pencil has only three powers of the
    # temporal multiplier. Keep a common sparse pattern and reuse UMFPACK's
    # symbolic analysis as the quadrature moves in complex frequency.
    A=[D*native_laurent_eval(P,l,1.;time_order=t)*D for t in -1:1]
    lists=findnz.(A)
    rows=vcat(getindex.(lists,1)...); cols=vcat(getindex.(lists,2)...)
    K=sparse(rows,cols,ones(ComplexF64,length(rows)),P.na,P.na)
    i,j,_=findnz(K)
    idx=Dict((x,y)=>k for (k,(x,y)) in pairs(collect(zip(i,j))))
    c=[zeros(ComplexF64,length(i)) for _ in 1:3]
    for (v,(x,y,z)) in zip(c,lists),(a,b,t) in zip(x,y,z)
        v[idx[a,b]]=t
    end
    C0=c[1]+c[2]+c[3]
    factor=Ref{Any}()
    f=ω->begin
        h=im*ω/P.n; zm=expm1(-h); zp=expm1(h)
        nonzeros(K).=C0.+zm.*c[1].+zp.*c[3]
        if isassigned(factor)
            factor[]=lu!(factor[],K;reuse_symbolic=true)
        else
            factor[]=spinfoam_sparse_lu(K)
        end
        scale*(R*(factor[]\rhs))
    end
    ω=.23+.049im
    witness=fresh(ω)
    @assert norm(f(ω)-witness)<1e-6norm(witness)
    (;P,D,B,l,f,scale)
end

function exact_loop_poles(line,M)
    (;P,D,B,l,scale)=line
    W=tree_tensor_pencil(M,:left)
    c=cap_cubic_wave(M.G.T,l,1,1).ct
    seed=[c-im*P.n*log(z/cis(c/P.n)) for z in W.z]
    roots=[native_complex_pole(P,D,B,l,q,zero(l)) for q in seed]
    s=opnorm(B*D);R=B*D/s
    map(roots) do r
        F=native_complex_tt(P,D,R,l,r.ω,zero(l))
        X=F.M
        adj=ComplexF64[X[2,2] -X[1,2];-X[2,1] X[1,1]]
        (;q=r.ω,residue=(scale*s^2/F.pω)*adj,step=r.step)
    end
end

function exact_loop_curve(f,a,b,q)
    x,w=continuum_legendre(q)
    (b-a)*sum(w[j]*f(a+(b-a)*x[j]) for j in eachindex(x))
end

function exact_loop_upper_rectangle(f,list,q)
    a=minimum(real,list); b=maximum(real,list)
    ymin=minimum(imag,list); ymax=maximum(imag,list)
    @assert ymin>0
    margin=6ymax
    z=(a-margin+im*ymin/2,b+margin+im*ymin/2,b+margin+im*(ymax+margin),a-margin+im*(ymax+margin))
    cuts=sort!(unique(vcat(real(z[1]),real(z[2]),[clamp(real(c)+s*imag(c),real(z[1]),real(z[2]))
                                       for c in list for s in (-4,-1,0,1,4)])))
    function horizontal(y)
        sum(exact_loop_curve(f,a+im*y,b+im*y,q) for (a,b) in zip(cuts[1:end-1],cuts[2:end]))
    end
    (horizontal(imag(z[1]))+exact_loop_curve(f,z[2],z[3],q)-horizontal(imag(z[3]))+
       exact_loop_curve(f,z[4],z[1],q))/(2π*im)
end

function exact_loop_real_patch(f,q1,q2,E,c,R,nquad)
    poles=vcat(q1,[E-z for z in q2])
    # A fixed number of widths near each pole leaves a large final panel
    # with an unresolved narrow tail. Dyadic panels cover the entire
    # distance from each pole's width to the patch boundary.
    edges=sort!(unique(vcat(c-R,c+R,
        real.(poles), [clamp(real(z)+s*ldexp(abs(imag(z)),k),c-R,c+R)
        for z in poles for s in (-1,1)
        for k in 0:max(0,ceil(Int,log2(2R/abs(imag(z))))) ])))
    sum(exact_loop_curve(f,u,v,nquad) for (u,v) in zip(edges[1:end-1],edges[2:end]))/(2π)
end

function exact_loop_small_circle(f,z,r,q)
    sum(0:q-1) do j
        d=r*cispi(2j/q)
        f(z+d)*d/q
    end
end

function exact_loop_patch_pairing(x,y,E,center,width)
    h=E-x.q-y.q
    Δ(z)=log(center+width-z)-log(center-width-z)
    ((Δ(x.q)-Δ(E-y.q))/(2π*h))*kron(x.residue,y.residue)
end

# Iterative refinement for a complex bordered response. The sparse
# double factor is a preconditioner. The residual uses the actual
# high-precision stencil and is checked independently of that factor.
function exact_loop_refined_bordered(K,rhs)
    factor=spinfoam_sparse_lu(ComplexF64.(K))
    cb=eltype(rhs)
    U=cb.(factor\(ComplexF64.(rhs)))
    err=rhs-K*U
    for _ in 1:8
        norm(err)<big"1e-27" && break
        t=U+cb.(factor\ComplexF64.(err))
        new=rhs-K*t
        norm(new)<norm(err) || break
        U=t;err=new
    end
    (;U,relative=Float64(norm(err)/norm(rhs)))
end

function exact_loop_precise_inverse_at(P,D,B,l,ω)
    cb=Complex{BigFloat}
    d=Diagonal(BigFloat.(diag(D)))
    s=BigFloat(opnorm(B*D))
    R=sparse(cb.(B)*d/s)
    n=P.na
    lm=cb.(l)
    v=cb(ω)
    phase=map(P.sets) do ξ
        exp(im*(ξ[1]*v+sum(ξ[j+1]*lm[j] for j in 1:3))/P.n)
    end
    H=d*sparse(P.ix,P.jx,cb.(P.xs).*phase[P.id],n,n)*d
    rhs=vcat(zeros(cb,n,2),Matrix{cb}(I,2,2))
    K=[H R';R spzeros(cb,2,2)]
    refined=exact_loop_refined_bordered(K,rhs)
    @assert refined.relative<1e-15 refined.relative
    -ComplexF64.(refined.U[n+1:end,:]/s^2)
end

function exact_loop_precise_chart_solver(P,D,B,l)
    cb=Complex{BigFloat}
    d=Diagonal(BigFloat.(diag(D)))
    s=opnorm(B*D)
    R=sparse(cb.(B)*d/BigFloat(s))
    n=P.na
    phase=map(P.sets) do ξ
        cis(sum(BigFloat(ξ[j+1])*BigFloat(l[j]) for j in 1:3)/P.n)
    end
    function coefficient(t)
        i=findall(j->P.sets[P.id[j]][1]==t,eachindex(P.xs))
        d*sparse(P.ix[i],P.jx[i],cb.(P.xs[i]).*phase[P.id[i]],n,n)*d
    end
    Am,A0,Ap=coefficient(-1),coefficient(0),coefficient(1)
    rhs=vcat(zeros(cb,n,2),Matrix{cb}(I,2,2))
    z=zeros(cb,2,2)
    correction=Ref(0.)
    function solve(ω)
        v=cis(cb(ω)/P.n)
        H=Am/v+A0+Ap*v
        K=[H R';R sparse(z)]
        refined=exact_loop_refined_bordered(K,rhs)
        correction[]=max(correction[],refined.relative)
        @assert correction[]<1e-15 correction[]
        -ComplexF64.(refined.U[n+1:end,:])
    end
    (;solve,correction)
end

function exact_loop_condensed_refined(C,n)
    cb=Complex{BigFloat}
    B=C.B
    s=opnorm(B)
    k=size(B,2)
    R=sparse(cb.(B)/BigFloat(s))
    A=C.f
    H0,Am,Ap=map(X->sparse(cb.(X)),(A.H0,A.Am,A.Ap))
    constant=H0+Am+Ap
    rhs=vcat(zeros(cb,k,2),Matrix{cb}(I,2,2))
    trailing=spzeros(cb,2,2)
    correction=Ref(0.)
    function solve(ω)
        h=im*cb(ω)/n
        H=constant+expm1(-h)*Am+expm1(h)*Ap
        K=[H R';R trailing]
        refined=exact_loop_refined_bordered(K,rhs)
        correction[]=max(correction[],refined.relative)
        @assert refined.relative<1e-15 refined.relative
        -ComplexF64.(refined.U[k+1:end,:])
    end
    (;solve,correction,scale=s^2)
end

function exact_loop_frequency_chart(M,center,radius,gamma;count=40,precise=nothing)
    (;C,G)=M
    A=C.f; B=C.B
    k=size(B,2)
    normb=opnorm(B)
    R=B/normb
    rhs=vcat(zeros(ComplexF64,k,2),Matrix{ComplexF64}(I,2,2))
    constant=A.H0+A.Am+A.Ap
    function double_kernel(ω)
        h=im*ω/G.n
        H=constant+expm1(-h)*A.Am+expm1(h)*A.Ap
        x=[H R';R zeros(ComplexF64,2,2)]\rhs
        -x[k+1:end,:]
    end
    source_kernel=isnothing(precise) ? double_kernel : precise.solve
    θ=cispi.(2 .*collect(0:count-1)./count)
    samples=source_kernel.(center .+ radius.*θ)
    coeff=[sum(samples[j]*θ[j]^(-k) for j in eachindex(θ))/count for k in 0:count÷2]
    function kernel(ω)
        u=(ω-center)/radius
        @assert abs(u)<1
        X=copy(last(coeff)); d=zero(X)
        for C in Iterators.reverse(coeff[1:end-1])
            d=d*u+X
            X=X*u+C
        end
        (;X,d=d/radius)
    end
    scale=gamma/G.n^4*normb^2
    f(ω)=scale*inv(kernel(ω).X)
    err=maximum(begin
        w=center+radius*z
        norm(kernel(w).X-source_kernel(w))/norm(source_kernel(w))
    end for z in (.23+.17im,-.44+.11im,.57-.23im))
    @assert err<1e-6 err
    (;kernel,f,scale,err)
end

function exact_loop_chart_poles(chart,oldp)
    map(oldp) do p
        ω=p.q
        for _ in 1:10
            K=chart.kernel(ω)
            step=det(K.X)/detslope(K.X,K.d)
            abs(step)<1e-13 && break
            ω-=step
        end
        K=chart.kernel(ω); X=K.X
        adj=ComplexF64[X[2,2] -X[1,2];-X[2,1] X[1,1]]
        (;q=ω,residue=(chart.scale/detslope(X,K.d))*adj,shift=abs(ω-p.q))
    end
end

function exact_two_line_loop(n;gamma=.01,band=.5,reuse=true,condensed=false,cauchy=false,
                            precise_chart=false)
    BLAS.set_num_threads(2)
    setprecision(BigFloat,256)
    T=continuum_fem_setup(); setup=cap_planar_periodic_setup(T,gamma); shared=(;T,setup)
    l=π*[.23,-.31,band]
    M=open_tree_medium(n,7,l,shared); Q=open_tree_medium(n,7,-l,shared)
    rec=open_tree_records(M,shared); P=native_laurent_terms(M,rec)
    native_laurent_match(M,P); native_laurent_match(Q,P)
    D=spdiagm(M.C.f.d)
    B(l)=native_complex_readout(T,l,n,open_tree_slots(M),P.na)
    a=exact_loop_line(P,D,B(l),l;gamma,reuse,condensed=condensed ? M.C : nothing)
    b=exact_loop_line(P,D,B(-l),-l;gamma,reuse,condensed=condensed ? Q.C : nothing)
    p=exact_loop_poles(a,M); q=exact_loop_poles(b,Q)
    p1=getproperty.(p,:q); p2=getproperty.(q,:q)
    center=sum(real,p1)/2
    E=center+sum(real,p2)/2
    width=max(.08,12maximum(abs,vcat(p1.-center,p2.-(E-center))))
    ring_check=0.; root_shift=0.
    chart_residual=0.
    useA=a.f; useB=b.f
    if cauchy
        pa=precise_chart ? exact_loop_precise_chart_solver(P,D,B(l),l) : nothing
        pb=precise_chart ? exact_loop_precise_chart_solver(P,D,B(-l),-l) : nothing
        A=exact_loop_frequency_chart(M,center,1.7width,gamma;count=40,precise=pa)
        B=exact_loop_frequency_chart(Q,E-center,1.7width,gamma;count=40,precise=pb)
        A2=exact_loop_frequency_chart(M,center,2.3width,gamma;count=56,precise=pa)
        B2=exact_loop_frequency_chart(Q,E-center,2.3width,gamma;count=56,precise=pb)
        chart_residual=precise_chart ? max(pa.correction[],pb.correction[]) : 0.
        p=exact_loop_chart_poles(A,p); q=exact_loop_chart_poles(B,q)
        root_shift=maximum(p->p.shift,vcat(p,q))
        p1=getproperty.(p,:q); p2=getproperty.(q,:q)
        check(ω)=kron(A2.f(ω),B2.f(E-ω))
        I=exact_loop_real_patch(check,p1,p2,E,center,width,9)
        useA=A.f; useB=B.f
        preliminary=exact_loop_real_patch(ω->kron(useA(ω),useB(E-ω)),p1,p2,E,center,width,9)
        ring_check=norm(I-preliminary)/norm(preliminary)
        @assert ring_check<1e-4 ring_check
    end
    f(ω)=kron(useA(ω),useB(E-ω))
    residues=sum(kron(s.residue,useB(E-s.q)) for s in p)
    contour=exact_loop_upper_rectangle(f,p1,16)
    println("EXACT TWO LINE RECTANGLE ",(;n,condensed,gap=norm(contour-residues)/norm(contour)))
    flush(stdout)
    arc=exact_loop_curve(θ->f(center+width*cis(θ))*(im*width*cis(θ)),0.,π,36)/(2π)
    via_contour=im*contour-arc
    u=exact_loop_real_patch(f,p1,p2,E,center,width,5)
    v=exact_loop_real_patch(f,p1,p2,E,center,width,9)
    two_small=sum(exact_loop_small_circle(f,p1[j],
                   min(imag(p1[j])*.6,abs(p1[j]-p1[3-j])*.3),24) for j in 1:2)
    pole_only=sum(exact_loop_patch_pairing(x,y,E,center,width) for x in p,y in q)
    gap(A,B)=norm(A-B)/norm(B)
    quadrature=gap(u,v); closure=gap(via_contour,v); residue=gap(residues,contour)
    cluster=gap(two_small,contour)
    println("EXACT NATIVE TWO LINE LOOP ",(;n,l,p1,p2,E,width,reuse,condensed,cauchy,precise_chart,
        chart_residual,ring_check,root_shift,quadrature,closure,residue,
        cluster,regular=gap(pole_only,v),patch_norm=norm(v),pinch_trace=tr(im*contour),direct_trace=tr(v)))
    flush(stdout)
    @assert max(quadrature,closure,cluster)<1e-4
end

if abspath(PROGRAM_FILE)==@__FILE__
    exact_two_line_loop(parse(Int,ARGS[1]);reuse=!("--fresh" in ARGS),condensed="--condensed" in ARGS,
                        cauchy="--cauchy" in ARGS,precise_chart="--precise-chart" in ARGS)
end
