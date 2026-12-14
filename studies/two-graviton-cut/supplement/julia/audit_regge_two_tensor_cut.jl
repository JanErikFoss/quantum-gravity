include("audit_regge_exact_shell_tree.jl")
include("regge_high_precision_poles.jl")

function cut_refined_poles(T,l,n,sgn,γ)
    raw=shell_real_poles(T,l,n,sgn,γ)
    m,h,p=shell_regge_pencil(T,l,n,γ)
    o=matched_cap_tt_readout(T,cap_cubic_wave(T,l,1,sgn),n)
    B=zeros(ComplexF64,2,19)
    B[:,o.indices]=o.project
    function hermitian_blocks(A)
        H=A[1:15,1:15]/(im*γ); G=A[1:15,16:19]
        [H G;G' zeros(ComplexF64,4,4)]
    end
    c=sum(q->q.ω,raw)/2
    Dc=Diagonal(1 ./sqrt.(vec(maximum(abs,hermitian_blocks(m+h+p);dims=2))))
    R=B*Dc
    function chart(ω)
        z=cis(ω/n)
        A=Dc*hermitian_blocks(m/z+h+p*z)*Dc
        J=Dc*hermitian_blocks((im/n)*(p*z-m/z))*Dc
        x=[A R'; R zeros(ComplexF64,2,2)]\[zeros(ComplexF64,19,2); Matrix{ComplexF64}(I,2,2)]
        v=x[1:19,:]
        (;F=Hermitian(-x[20:21,:]),slope=Hermitian(v'*J*v),v=Dc*v)
    end
    a=chart(c)
    sign=real(tr(a.slope))>0 ? 1 : -1
    C=cholesky(sign*a.slope)
    E=eigen(Hermitian(C.L\a.F/C.L'))
    ωs=c.-sign.*E.values
    sort!(map(1:2) do j
        ω=ωs[j]; r=C.L'\E.vectors[:,j]; q=chart(ω).v*r
        q[16:19].*=im*γ
        z=cis(ω/n)
        res=norm((m/z+h+p*z)*q)/(norm(h)*norm(q))
        @assert res<1e-9 res
        (;ω,z,x=q,res,imaginary=0.)
    end;by=x->x.ω)
end

function cut_lattice_slope(T,l,z,u,n,γ)
    m,h,p=shell_regge_pencil(T,l,n,γ)
    a=u[1:15]
    J=(im/n)*(p[1:15,1:15]*z-m[1:15,1:15]/z)
    derivative=(n^4/(im*γ))*dot(a,J*a)
    @assert abs(imag(derivative))<1e-10 max(abs(real(derivative)),1)
    real(derivative)
end

function cut_radial_derivative(T,l,dl,z,u,n)
    a=u[1:15]
    R=cap_planar_anchor_pencil(T,l/n)
    ω=dot(a,(im/n)*(R[3]*z-R[1]/z)*a)
    # Differentiate the edge-anchor phase before assembly. Finite
    # differences of sorted eigenfrequencies are ill-conditioned when
    # the two low-energy polarization branches nearly coincide.
    dR=0im
    for cell in T.data
        x=[cell.v[:,i] for (i,_) in grav_edges]
        j=[overspanned_index[Tuple(cell.v[:,b]-cell.v[:,a])] for (a,b) in grav_edges]
        f=[cis(dot(d[2:4],l)/n)*z^d[1] for d in x]
        L=[dot(d[2:4],dl)/n for d in x]
        for b in eachindex(j),c in eachindex(j)
            dR+=conj(a[j[b]]*f[b])*cell.H[b,c]*im*(L[c]-L[b])*a[j[c]]*f[c]
        end
    end
    s=-dR/ω
    @assert abs(imag(s))<1e-7
    real(s)
end

function cut_exact_radius(T,Tbig,L0,X,incoming,n,γ)
    r=X.ρ
    out=X.w[3:4]
    b=X.branch
    for _ in 1:5
        L=[L0[1],L0[2],r*L0[3],r*L0[4]]
        out=[regge_precise_poles(T,Tbig,L[j],n,-1,γ;seed=out[j-2].ω)[b[j]] for j in 3:4]
        w=vcat([incoming[j][b[j]] for j in 1:2],out)
        mismatch=sum(a->a.ω,w)
        if abs(mismatch)<1e-11
            return (;branch=b,ρ=r,L,w)
        end
        dω=sum(cut_radial_derivative(T,L[j],L0[j],w[j].z,w[j].x,n) for j in 3:4)
        update=mismatch/dω
        @assert abs(update)<1e-4 update
        r-=update
    end
    error("Could not eliminate the high precision cut energy mismatch.")
end

# Evaluate the *sewn-tree target*, not a loop diagram. Each outgoing pair
# is on its own real energy shell, and the weights are obtained by
# differentiating the lattice quadratic kernel at those poles.
function regge_two_tensor_cut(n,ncos=4,nphi=8;gamma=.01,band=.5,refine_poles=false,precise=false,
                              precise_inverse=false)
    @assert !(refine_poles && precise)
    BLAS.set_num_threads(2);setprecision(BigFloat,256)
    T=continuum_fem_setup(); V=sqrt(-det(T.L'*T.eta*T.L))
    B=T.L[:,2:4]; U=cholesky(Symmetric(B'*T.eta*B)).U
    p=normalize([1.,.31,-.28])
    q=normalize(cross(p,[0.,1.,0.])); t=cross(p,q)
    l=transpose(U)*p
    rec=shell_metric_records(T)
    brackets=[(1,1,a,b) for a in 1:2 for b in 1:2][:]
    pole_solver=refine_poles ? cut_refined_poles : shell_real_poles
    incoming=[pole_solver(T,a,n,1,gamma) for a in (l,-l)]
    TB=precise || precise_inverse ? regge_precise_geometry(T) : nothing
    inverse=precise_inverse ? ((_,l,z,n,γ,f)->regge_precise_inverse(TB,l,z,n,γ,f)) : shell_regge_inverse
    precise_in=precise ? [regge_precise_poles(T,TB,a,n,1,gamma) for a in (l,-l)] : incoming
    tt=[shell_tensor_leg(T,a,precise_in[j][1],n,1).tt for (j,a) in pairs((l,-l))]
    nodes,weights=continuum_legendre(ncos)
    C=0.; R=0.; closure=0.; reciprocity=0.; solver=0.; shift=0.; slope_error=0.
    direction(x,φ)=x*p+sqrt(1-x^2)*(q*cos(φ)+t*sin(φ))
    for (a,wt) in zip(nodes,weights), b in 0:nphi-1
        x=band*(2a-1); φ=2π*(b+.5)/nphi
        axis=direction(x,φ)
        l3=-(U'*axis); l4=-l3
        L0=[l,-l,l3,l4]
        cfg=shell_balanced_configuration(T,L0,n,gamma;branch_list=brackets,incoming_poles=incoming,pole_solver)
        precise && (cfg=[cut_exact_radius(T,TB,L0,X,precise_in,n,gamma) for X in cfg])
        ref=cut_continuum_density(T,L0,tt,V)
        point=0.
        for X in cfg
            (;L,w,ρ)=X
            ε=abs(sum(z->z.ω,w))
            @assert ε<1e-7
            z=getproperty.(w,:z)
            u=[shell_tensor_leg(T,L[j],w[j],n,j<=2 ? 1 : -1).u for j in 1:4]
            Y=shell_tree_amplitude(T,rec,n,gamma,u,L,z;inverse)
            r=[cut_lattice_slope(T,L[j],z[j],u[j],n,gamma) for j in 3:4]
            @assert all(sign.(r).==sign.(ref.residues))
            jac=abs(sum(cut_radial_derivative(T,L[j],L0[j],z[j],u[j],n) for j in 3:4))
            point+=ρ^2*abs2(Y.actual)/(jac*abs(prod(r)))
            closure=max(closure,ε); shift=max(shift,abs(ρ-1))
            reciprocity=max(reciprocity,Y.reciprocity); solver=max(solver,Y.solver)
            slope_error=max(slope_error,maximum(abs.(r./ref.residues.-1)))
        end
        w=wt*(2band)*(2π/nphi)*det(U)/(2*(2π)^2)
        C+=w*point;R+=w*ref.value
    end
    θ,v=continuum_legendre(2ncos)
    Rfine=sum(vj*cut_continuum_density(T,[l,-l,-(U'*e),U'*e],tt,V).value
              for (xj,vj) in zip(θ,v),b in 0:2nphi-1
              for e in (direction(band*(2xj-1),2π*(b+.5)/(2nphi)),))
    Rfine*=(2band)*(2π/(2nphi))*det(U)/(2*(2π)^2)
    println("REGGE TWO TENSOR CUT ",(;n,ncos,nphi,band,refine_poles,precise,precise_inverse,cut=C,reference=R,
            relative=C/R-1,reference_fine=Rfine,reference_quadrature=abs(Rfine/R-1),
            closure,reciprocity,solver,shift,slope_error))
    flush(stdout)
end

if abspath(PROGRAM_FILE)==@__FILE__
    regge_two_tensor_cut(parse(Int,ARGS[1]),parse(Int,ARGS[2]),parse(Int,ARGS[3]);
                        refine_poles="--refine-poles" in ARGS,precise="--precise" in ARGS,
                        precise_inverse="--precise-inverse" in ARGS)
end
