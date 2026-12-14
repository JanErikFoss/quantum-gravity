isdefined(@__MODULE__,:bloch_effective) || include("spinfoam_uniform_mesh_bloch.jl")
isdefined(@__MODULE__,:scattering_kinematics) || include("spinfoam_uniform_mesh_scattering.jl")

function loop_gauss(n,a=-1.,b=1.)
    t=eigen(SymTridiagonal(zeros(n),[i/sqrt(4i^2-1) for i in 1:n-1]))
    return (a+b)/2 .+ (b-a)/2 .* t.values,(b-a).*abs2.(t.vectors[1,:])
end

function loop_setup(;data=nothing)
    if isnothing(data)
        data=bloch_terms(bloch_geometry(0.1))
    end
    S0=Diagonal(sqrt.(BigFloat[uniform_scale,uniform_scale,uniform_scale,1]./600))*BigFloat.(uniform_M)
    reg=grav_mesh_data(S0)
    S=Float64.(S0)
    V=abs(det(S))
    N0=svd(real.(bloch_area(data,zeros(4)).A);full=true).U[:,16:end]
    # Keep one length complement for all rotations of the metric source.
    conventional=loop_basis(Matrix{Float64}(I,4,4))
    E0=[dot(S*d,e*S*d) for d in overspanned_edges,e in conventional]
    N=svd(E0;full=true).U[:,11:15]
    return (;data,reg,S,V,N0,N)
end

function loop_basis(U)
    [U*([Float64((r==i && s==j)||(r==j && s==i)) for r in 1:4,s in 1:4])*U'
     for i in 1:4 for j in i:4]
end

function loop_screen(n)
    e=normalize(cross([0.,1.,0.],n))
    f=cross(n,e)
    U=[hcat(e,f,n) zeros(3);0 0 0 1]
    return (;U,e,f)
end

function loop_kernel(q,n,λ,ω,r;direct=false,holonomy=false,audit=false)
    (;S,V,N0,N,data,reg)=q
    basis=loop_basis(loop_screen(n).U)
    E=[dot(S*d,h*S*d) for d in overspanned_edges,h in basis]
    k=λ*(S'*vcat(r.*n,ω))
    b=bloch_effective(data,reg,k,N0,1;holonomy)
    H=direct ? b.direct_effective : b.effective
    wd=[sum(k.*d)/2 for d in overspanned_edges]
    L=[iszero(w) ? one(w) : sin(w)/w for w in wd].*E
    edge=N'*H*N
    C=transpose(L)*H*L-(transpose(L)*H*N)*(edge\(N'*H*L))
    result=(4/(V*λ^2))*grav_tt_schur(C;hermitian=false)
    if audit
        F=zeros(10,6);t=inv(sqrt(2.))
        F[1,1]=t;F[5,1]=-t;F[2,2]=t;F[1,3]=F[5,3]=t
        F[3,4]=t;F[6,5]=t;F[8,6]=1.
        P=(4/(V*λ^2))*F'*C*F
        aux=P[3:6,3:6]
        dressing=norm(aux\P[3:6,1:2])
        return (;result,edge,aux,dressing)
    end
    return result
end

function loop_affine(q,n,λ,r=1.;holonomy=false)
    h=0.0002
    C=loop_kernel(q,n,λ,r,r;holonomy)
    L=(loop_kernel(q,n,λ,r+h,r;holonomy)-loop_kernel(q,n,λ,r-h,r;holonomy))/(2h)
    Z=inv(L)
    P=-Z*C
    poles=eigvals(P)
    @assert maximum(imag,poles)<0
    return (;P,L,Z,C,poles)
end

function loop_residue(a,b,Eminus2r)
    return ((Eminus2r)*I-kron(a.P,Matrix{Float64}(I,2,2))-
            kron(Matrix{Float64}(I,2,2),b.P))\kron(a.Z,b.Z)
end

function loop_radial(a,b,R;energy_offset=0)
    P=kron(a.P,Matrix{Float64}(I,2,2))+kron(Matrix{Float64}(I,2,2),b.P)
    D=eigen(P)
    diagonal=(log.(energy_offset+2R.-D.values)-log.(energy_offset-2R.-D.values))/2
    return (D.vectors*Diagonal(diagonal))*(D.vectors\kron(a.Z,b.Z))
end

function loop_vertex_setup(q)
    S=q.S
    G0=Rational{BigInt}.(uniform_M'*Diagonal([uniform_scale,uniform_scale,uniform_scale,-1])*uniform_M)/600
    V2=-Float64(det(G0))
    coeff=scattering_data(Float64.(G0))
    cubic=[(;t.d,center=Float64.(t.center),tensor=Float64.(t.tensor)) for t in cubic_prep(G0)]
    η=Matrix(Diagonal([1.,1.,1.,-1.]))
    basis=loop_basis(Matrix{Float64}(I,4,4))
    pullk(k)=S'*k
    pullh(h)=S'*h*S
    lattice(ks,hs)=scattering_cubic_fast(cubic,pullk.(ks),pullh.(hs))/V2
    function tree(ks,hs)
        contact=scattering_contact(coeff,pullk.(ks),pullh.(hs)).result/V2
        f=scattering_exchange(lattice,ks,hs,η,basis)
        return 16(contact-sum(f.vals))
    end
    return tree
end

function loop_vertex(tree,n;tol=1e-7)
    ks=[[0.,0.,1.,1.],[0.,0.,-1.,1.],vcat(-n,-1.),vcat(n,-1.)]
    in1,in2=scattering_polarization(ks[1],-1),scattering_polarization(ks[2],-1)
    function tt(n)
        (;e,f)=loop_screen(n)
        x=vcat(e,0.)
        y=vcat(f,0.)
        return [(x*x'-y*y')/sqrt(2),(x*y'+y*x')/sqrt(2)]
    end
    # In the product basis the conjugate vertex is a row; the first
    # (second) loop propagator acts on the first (second) index.
    J=ComplexF64[tree(ks,[in1,in2,h,g]) for h in tt(n) for g in tt(-n)]
    target=abs2(16/(1-n[3]^2))
    @assert abs(sum(abs2,J)/target-1)<tol
    return J
end

function loop_analytic_angular(q,tree;holonomy=false)
    # A fixed-radius window in r encloses the two-line pinch, while
    # the radial density factors r^-1 per residue cancel r^2 in dr.
    refined="--refine-angular" in ARGS
    for λ in (refined ? (0.004375,) : (0.035,0.0175,0.00875))
        for window in (0.6,0.8)
            xs,ws=loop_gauss(refined ? 12 : 7,-window,window)
            value=0.
            target=0.
            close=0.
            worst=0.
            # Average two azimuths as finite-spacing samples. The
            # leading continuum target is azimuth-independent.
            for φ in (0.31,1.87),(c,w) in zip(xs,ws)
                n=vcat(sqrt(1-c*c).*[cos(φ),sin(φ)],c)
                J=loop_vertex(tree,n)
                a=loop_affine(q,n,λ;holonomy)
                b=loop_affine(q,-n,λ;holonomy)
                value-=w*imag(dot(J,loop_radial(a,b,0.30)*J))
                close-=w*imag(dot(J,loop_radial(a,b,0.15)*J))
                target+=w*sum(abs2,J)*pi/8
                worst=max(worst,maximum(abs,a.poles),maximum(abs,b.poles))
            end
            println((;loop_pinch_angular=true,λ,window,holonomy,nodes=length(xs),
                      cut=value/(8pi^2),smaller_radial_cut=close/(8pi^2),
                      same_nodes_target=target/(8pi^2),ratio=value/target,
                      analytic=8/pi*(window/(1-window^2)+atanh(window)),max_pole_displacement=worst))
            flush(stdout)
        end
    end
end

function loop_real_energy(q,tree)
    n=normalize([0.83,0.30,0.46])
    J=loop_vertex(tree,n)
    for λ in (0.035,0.0175)
        a=loop_affine(q,n,λ)
        b=loop_affine(q,-n,λ)
        energy=1.
        for r in (1.,)
            # Test the contour identity against real loop energy; then
            # replace the affine matrices by the unexpanded microscopic
            # Schur kernels at the very same real integration nodes.
            den=λ^2
            approx=0im
            exact=0im
            reference=den*dot(J,loop_residue(a,b,0.)*J)
            gaps=(-320.,-70.,-21.,-7.,0.,7.,21.,70.,320.)
            for j in 1:length(gaps)-1
                xs,ws=loop_gauss(8,gaps[j],gaps[j+1])
                for (x,w) in zip(xs,ws)
                    d1=(den*x*I-a.P)\a.Z
                    d2=(-den*x*I-b.P)\b.Z
                    u=inv(loop_kernel(q,n,λ,energy+den*x,r))
                    v=inv(loop_kernel(q,-n,λ,energy-den*x,r))
                    approx+=im*w*den^2*dot(J,kron(d1,d2)*J)/(2pi)
                    exact+=im*w*den^2*dot(J,kron(u,v)*J)/(2pi)
                end
            end
            println((;loop_direct_energy=true,λ,real_window=(first(gaps),last(gaps)),
                      microscopic=exact,affine_same_window=approx,affine_infinite=reference,
                      rel_micro=abs(exact-approx)/abs(approx),
                      rel_window=abs(approx-reference)/abs(reference)))
            tail=-im*dot(J,kron(a.Z,b.Z)*J)/(pi*last(gaps))
            comparison=map(0:1) do x
                ω=1+den*x
                simple=loop_kernel(q,n,λ,ω,r)
                full=loop_kernel(q,n,λ,ω,r;direct=true)
                norm(simple-full)/norm(full)
            end
            println((;loop_direct_crosscheck=true,λ,ward_reconstruction=comparison,
                      relative_tail_corrected=abs(approx+tail-reference)/abs(reference)))
            flush(stdout)
        end
    end
end

function loop_exact_poles(q,n,λ,r=1.)
    model=loop_affine(q,n,λ,r)
    calc(x)=loop_kernel(q,n,λ,x,r)
    function check(s)
        w=r+s
        h=5e-6
        for _ in 1:9
            K=calc(w)
            d=(calc(w+h)-calc(w-h))/(2h)
            change=det(K)/(K[2,2]*d[1,1]+K[1,1]*d[2,2]-K[2,1]*d[1,2]-K[1,2]*d[2,1])
            w-=change
            abs(change)<8e-10 && break
        end
        K=calc(w)
        d=(calc(w+h)-calc(w-h))/(2h)
        slope=K[2,2]*d[1,1]+K[1,1]*d[2,2]-K[2,1]*d[1,2]-K[1,2]*d[2,1]
        res=[K[2,2] -K[1,2];-K[2,1] K[1,1]]/slope
        return (;w,res,defect=minimum(svdvals(K)),affine=s)
    end
    roots=check.(model.poles)
    @assert abs(roots[1].w-roots[2].w)>1e-7
    @assert all(x->imag(x.w)<0 && x.defect<2e-6,roots)
    return (;model,roots)
end

function loop_pole_audit(q,tree)
    n=normalize([0.83,0.30,0.46])
    J=loop_vertex(tree,n)
    R=0.30
    for λ in (0.035,0.0175)
        a=loop_exact_poles(q,n,λ)
        b=loop_exact_poles(q,-n,λ)
        direct=zeros(ComplexF64,4,4)
        for x in a.roots,y in b.roots
            t=x.w+y.w-2
            direct.+=(log(2R-t)-log(-2R-t))/2 .* kron(x.res,y.res)
        end
        value=-imag(dot(J,direct*J))
        simple=-imag(dot(J,loop_radial(a.model,b.model,R)*J))
        target=pi*norm(J)^2/8
        a_res=norm(sum(x.res for x in a.roots)-I/2)
        b_res=norm(sum(y.res for y in b.roots)-I/2)
        computed=map((n,-n)) do dir
            vals=[loop_kernel(q,dir,λ,1+0.10cis(2pi*i/24),1.;audit=true) for i in 0:23]
            function winding(symbol)
                args=[angle(det(getproperty(v,symbol))) for v in vals]
                slopes=[rem(args[mod1(i+1,24)]-args[i],2pi,RoundNearest) for i in 1:24]
                (;net=sum(slopes)/(2pi),maxincrement=maximum(abs,slopes))
            end
            (;tt=winding(:result),aux=winding(:aux),edge=winding(:edge),
               min_aux=minimum(minimum(svdvals(v.aux)) for v in vals),
               min_edge=minimum(minimum(svdvals(v.edge)) for v in vals))
        end
        dress=[maximum(loop_kernel(q,dir,λ,x.w,1.;audit=true).dressing for x in a0.roots)
               for (dir,a0) in ((n,a),(-n,b))]
        println((;loop_pole_audit=true,λ,count=computed,exact=value/target,affine=simple/target,
                  left_residue_error=a_res,right_residue_error=b_res,
                  exact_shifts=([x.w-1 for x in a.roots],[x.w-1 for x in b.roots]),
                  max_null=max(maximum(x->x.defect,a.roots),maximum(x->x.defect,b.roots)),
                  non_tt_residue_dressing=dress))
        widths=-imag.(vec([x+y for x in a.model.poles,y in b.model.poles]))
        deltas=(minimum(widths)/100,2maximum(widths))
        jump=map(deltas) do δ
            upper=dot(J,loop_radial(a.model,b.model,R;energy_offset=im*δ)*J)
            lower=dot(J,loop_radial(a.model,b.model,R;energy_offset=-im*δ)*J)
            abs(upper-lower)/(2target)
        end
        println((;loop_order_of_limits=true,λ,deltas,relative_to_limit_jump=jump))
        flush(stdout)
    end
end

function loop_real_patch(q,tree)
    n=normalize([0.83,0.30,0.46])
    J=loop_vertex(tree,n)
    for λ in (0.035,0.0175)
        a=loop_affine(q,n,λ)
        b=loop_affine(q,-n,λ)
        function rectangle(N,exact)
            val=0im
            xs,ws=loop_gauss(N,-22.,22.)
            zs,vs=loop_gauss(N,-16.,16.)
            d=λ^2
            # Both energy and radial windows shrink around the pinch;
            # the Jacobian d^2 cancels the two pole factors.
            for (z,v) in zip(zs,vs),(x,w) in zip(xs,ws)
                r=1+d*z
                if exact
                    M1=d*inv(loop_kernel(q,n,λ,1+d*x,r))
                    M2=d*inv(loop_kernel(q,-n,λ,1-d*x,r))
                else
                    M1=((x-z)*I-r^3*a.P/d)\(a.Z/r)
                    M2=((-x-z)*I-r^3*b.P/d)\(b.Z/r)
                end
                val+=im*w*v*r*r*dot(J,kron(M1,M2)*J)/(2pi)
            end
            return val
        end
        control=rectangle(10,false)
        exact=rectangle(10,true)
        refined=rectangle(24,false)
        target=pi*norm(J)^2/8
        println((;loop_real_rectangle=true,λ,angular_z=n[3],nodes=100,
                  microscopic=-imag(exact)/target,affine=-imag(control)/target,
                  affine_refined=-imag(refined)/target,
                  rel_comp=abs(exact-control)/abs(control),
                  rel_quadrature=abs(control-refined)/abs(refined)))
        flush(stdout)
    end
end

function loop_radial_scan(q,tree)
    n=normalize([0.83,0.30,0.46])
    J=loop_vertex(tree,n)
    target=pi*norm(J)^2/8
    for λ in (0.035,0.0175)
        a=loop_affine(q,n,λ)
        b=loop_affine(q,-n,λ)
        d=λ^2
        scan=0im; fixed=0im; adaptive=0im
        panels=(-90.,-55.,-35.,-24.,-16.,-8.,-3.,0.,10.,30.,90.)
        for p in 1:length(panels)-1
            zs,ws=loop_gauss(4,panels[p],panels[p+1])
            dz,dw=loop_gauss(18,panels[p],panels[p+1])
            for (z,w) in zip(zs,ws)
                r=1+d*z
                a1=loop_affine(q,n,λ,r)
                b1=loop_affine(q,-n,λ,r)
                f=loop_residue(a1,b1,2(1-r))
                scan+=d*w*r*r*dot(J,f*J)
                # Different radial lines have different soft frequency
                # scales. This continuation uses the lowest analytic
                # powers measured on the uniform branch.
                g=loop_residue((;P=r^3*a.P,Z=a.Z/r),(;P=r^3*b.P,Z=b.Z/r),2(1-r))
                fixed+=d*w*r*r*dot(J,g*J)
            end
            for (z,w) in zip(dz,dw)
                r=1+d*z
                g=loop_residue((;P=r^3*a.P,Z=a.Z/r),(;P=r^3*b.P,Z=b.Z/r),2(1-r))
                adaptive+=d*w*r*r*dot(J,g*J)
            end
        end
        println((;loop_radial_scan=true,λ,radial_half_window=90d,
                  local_pencils=-imag(scan)/target,frozen_scaling=-imag(fixed)/target,
                  refined_frozen_scaling=-imag(adaptive)/target,
                  rel_model=abs(scan-fixed)/abs(fixed),rel_quadrature=abs(fixed-adaptive)/abs(adaptive)))
        flush(stdout)
    end
end

function loop_small_pole_benchmark(q)
    n=normalize([0.30,0.08,-0.17])
    for p in (0.04,0.02,0.01,0.005)
        C=loop_kernel(q,n,p,1.,1.)/p^2
        peak=-eigvals(C)/2
        println((;oblique_soft_pole_coefficients=true,p,
                  shift_coefficient=sort(peak;by=real),damping=eigvals(Hermitian((C-C')/(2im)))))
    end
end

if abspath(PROGRAM_FILE)==@__FILE__
    setprecision(BigFloat,256) do
        q=loop_setup()
        if "--small-poles" in ARGS
            loop_small_pole_benchmark(q)
            return
        end
        tree=loop_vertex_setup(q)
        if "--direct-energy" in ARGS
            loop_real_energy(q,tree)
        elseif "--real-patch" in ARGS
            loop_real_patch(q,tree)
        elseif "--radial-scan" in ARGS
            loop_radial_scan(q,tree)
        elseif "--poles" in ARGS
            loop_pole_audit(q,tree)
        else
            loop_analytic_angular(q,tree;holonomy="--holonomy" in ARGS)
        end
    end
end
