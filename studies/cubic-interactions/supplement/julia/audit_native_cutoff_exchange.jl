include("audit_native_spectral_fourth_ward.jl")
isdefined(@__MODULE__, :cubic_microscopic_symbols) || include("audit_spinfoam_cubic_microscopic_poles.jl")

function cutoff_exchange_kernel(M,bare;gauge_weights=nothing)
    n=M.G.n
    S=M.C.S
    phi(z)=cis(z/n)
    if bare
        r=tree_bare_stencil(M)
        function border(A)
            isnothing(gauge_weights) && return A
            q=1:r.nq; g=r.nq+1:size(A,1)
            B=copy(A)
            B[q,g].*=gauge_weights
            B[g,q].*=transpose(gauge_weights)
            B
        end
        H0,Am,Ap=map(border,(r.H0,r.Am,r.Ap))
        bare_symbol(z)=H0+Am/phi(z)+Ap*phi(z)
        function bare_residue(z,a,b)
            slope=dot(a,(im/n)*(Ap*phi(z)-Am/phi(z))*b)
            (;slope,source=f->dot(a,r.D*f[r.ix]),left=f->sum(f[r.ix].*(r.D*b)))
        end
        response(z,f,g)=sum(g[r.ix].*(r.D*(bare_symbol(z)\(r.D*f[r.ix]))))
        function ward(z,f)
            B=r.H+r.m/phi(z)+r.p*phi(z)
            rows=B[r.nq+1:end,1:r.nq]
            q=f[r.ix[1:r.nq]]
            norm(rows*q)/(norm(rows)*norm(q))
        end
        return (;symbol=bare_symbol,residue=bare_residue,response,ward)
    end
    j=vcat(open_tree_slots(M).q,M.C.V)
    p=setdiff(eachindex(S.a),j)
    D=spdiagm(M.C.f.d)
    H0=D*S.nh*D; Am=D*S.nm*D; Ap=D*S.np*D
    function schur(z)
        H=H0+Am/phi(z)+Ap*phi(z)
        factor=spinfoam_sparse_lu(H[p,p])
        lift=factor\Matrix(H[p,j])
        @assert norm(H[p,p]*lift-H[p,j])<1e-8norm(H[p,j])
        (;K=H[j,j]-H[j,p]*lift,H,factor,lift)
    end
    symbol(z)=schur(z).K
    function residue(z,a,b)
        (;H,factor,lift)=schur(z)
        right=zeros(ComplexF64,size(H,1)); left=similar(right)
        right[j]=b; right[p]=-lift*b
        left[j]=a; left[p]=-(factor'\(H[j,p]'*a))
        raw_residual=max(norm(H*right)/norm(right),norm(H'*left)/norm(left))/norm(H)
        @assert raw_residual<1e-9 raw_residual
        slope=dot(left,(im/n)*(Ap*phi(z)-Am/phi(z))*right)
        (;slope,source=f->dot(D*left,f),left=f->sum(f.*(D*right)))
    end
    (;symbol,residue)
end

function cutoff_exchange_residue(M,kernel,setup,bare)
    (;n,l,T)=M.G
    cutoff_exchange_residue(T,n,l,kernel,setup,bare)
end

function cutoff_exchange_residue(T,n,l,kernel,setup,bare;seed=nothing)
    p=isnothing(seed) || !bare ? cubic_periodic_symbol(T,n,l,.225n) : nothing
    if isnothing(seed)
        seeds=filter(z->.15n<real(z)<.25n && abs(imag(z))<1e-4,p.roots)
        @assert length(seeds)==1 seeds
        reference=only(seeds)
    else
        reference=seed
    end
    if !bare
        symbols=cubic_microscopic_symbols(setup,p,n,l,.225n)
        path=cubic_continue_pole(p,symbols,reference,.25:.25:1.)
        @assert last(path.details).weight==1 && path.pole.converged
        reference=path.pole.z
    end
    K=kernel.symbol
    pole=cubic_refine_pole(K,reference)
    z=pole.z
    @assert pole.converged && abs(z-reference)<(isnothing(seed) ? 1e-3 : .1) (;pole.z,reference,pole.relative)
    F=svd(K(z)); a=F.U[:,end]; b=F.V[:,end]
    contraction=kernel.residue(z,a,b)
    slope=contraction.slope
    @assert F.S[end-1]>1e-9F.S[1] && abs(slope)>1e-12 (;z,slope,gap=F.S[end-1]/F.S[1])
    # The analytic derivative uses omega. A change to the Bloch multiplier
    # would insert a Jacobian at the pole and change the individual term.
    trial=z+.01+.005im
    test=abs((trial-z)*dot(b,K(trial)\a)*slope-1)
    @assert test<.03 (;z,slope,test)
    (;z,contraction,test,residual=pole.relative,reference)
end

function cutoff_exchange_geometry()
    origin=continuum_fem_setup()
    T=continuum_fem_setup(;L=origin.L*Diagonal([1,-1,1,-1]))
    transfer=bloch_reembed_wave(cap_cubic_wave(origin,cap_shape_triad(2)[2],1,1),T).l
    (;T,transfer)
end

function cutoff_exchange_setup(gamma;geometry=cutoff_exchange_geometry())
    BLAS.set_num_threads(2)
    setprecision(BigFloat,256)
    merge(geometry,(;setup=cubic_microscopic_periodic_setup(geometry.T,gamma)))
end

function cutoff_ward_momenta(shared,separation)
    (;T,transfer)=shared
    delta=separation*[.11,-.16,.13]
    tree_balanced_momenta(T,transfer/2+delta,transfer/2-delta,.7)[[3,4,1,2]]
end

function native_cutoff_exchange(n,shared;bare=false,separation=1.,gauge_control=false)
    (;transfer,setup)=shared
    gamma=setup.data.gamma
    delta=separation*[.11,-.16,.13]
    L=[transfer/2+delta,transfer/2-delta]
    allmomenta=vcat(L,-L,[transfer,-transfer])
    mediums=[open_tree_medium(n,7,l,shared) for l in allmomenta]
    @assert all(M->open_tree_slots(M)==open_tree_slots(first(mediums)),mediums)
    rec=open_tree_records(first(mediums),shared)
    bare && (rec=merge(rec,(;wedge=[],area=[])))
    M,P=mediums[5:6]
    S=M.C.S; R=P.C.S
    j=bare ? tree_bare_stencil(M).ix : eachindex(S.a)
    reciprocal=maximum(norm(a[j,j]-transpose(b[j,j]))/norm(a[j,j])
                       for (a,b) in zip((S.nm,S.nh,S.np),(R.np,R.nh,R.nm)))
    @assert reciprocal<1e-9 reciprocal
    kernel=cutoff_exchange_kernel(M,bare)
    root=cutoff_exchange_residue(M,kernel,setup,bare)
    alternate=gauge_control ? cutoff_exchange_kernel(M,bare;gauge_weights=range(.5,1.5;length=15)) : nothing
    other=isnothing(alternate) ? nothing : cutoff_exchange_residue(M,alternate,setup,bare)
    reverse_kernel=gauge_control ? cutoff_exchange_kernel(P,bare) : nothing
    println("NATIVE CUTOFF EXCHANGE ROOT ",(;n,bare,separation,root.z,root.reference,root.residual,root.test,reciprocal))
    flush(stdout)
    incident=[spectral_poles(mediums[j],:right;bare) for j in 1:2]
    reflected=[spectral_poles(mediums[j],:left;bare) for j in 3:4]
    for i in 1:2, j in 1:2
        p,q=incident[1][i],incident[2][j]
        backward=(reflected[1][argmin(abs.(getproperty.(reflected[1],:z).-inv(p.z)))],
                  reflected[2][argmin(abs.(getproperty.(reflected[2],:z).-inv(q.z)))])
        z=p.z*q.z
        reverse_multiplier=backward[1].z*backward[2].z
        mismatch=n*abs(z*reverse_multiplier-1)
        @assert mismatch<1e-5 mismatch
        F=spectral_force(rec,(p.u,q.u),L;bare)
        G=spectral_force(rec,getproperty.(backward,:u),-L;bare)
        f,g=F[:,SPECTRAL_SLICE],G[:,SPECTRAL_SLICE]
        phase=max(norm(F[:,3:5]-spectral_wave(f,z)[:,3:5])/norm(F[:,3:5]),
                  norm(G[:,3:5]-spectral_wave(g,reverse_multiplier)[:,3:5])/norm(G[:,3:5]))
        # The summed cubic force can be small compared with its local terms.
        @assert phase<1e-7 phase
        x=spectral_solve(M,z,f;bare)
        y=spectral_solve(P,inv(z),g;bare)
        scale=n^4/gamma
        exchange=-scale*sum(g.*x.u[:,SPECTRAL_SLICE])
        reverse=-scale*sum(f.*y.u[:,SPECTRAL_SLICE])
        symmetry=abs(exchange-reverse)/max(abs(exchange),abs(reverse))
        @assert symmetry<1e-4 (;symmetry,exchange,reverse)
        omega=-im*n*log(z)
        c=root.contraction
        numerator=-scale*c.left(g)*c.source(f)/c.slope
        part=numerator/(omega-root.z)
        multiplier=cis(root.z/n)
        multiplier_part=numerator*(im/n)*multiplier/(z-multiplier)
        contact=native_quartic_contact(rec,[p.u,q.u,backward[1].u,backward[2].u],allmomenta[1:4],SPECTRAL_CONTACT)
        println("NATIVE CUTOFF EXCHANGE ",(;n,bare,separation,pol=(i,j),omega,exchange,part,
            fraction=abs(part/exchange),multiplier_fraction=abs(multiplier_part/exchange),
            contact=scale*(bare ? contact[1] : sum(contact)),
            mismatch,phase,symmetry,residual=max(x.residual,y.residual)))
        if !isnothing(other)
            alt=other.contraction
            other_part=-scale*alt.left(g)*alt.source(f)/(alt.slope*(omega-other.z))
            change_full=abs(-scale*alternate.response(omega,f,g)-exchange)/abs(exchange)
            change_part=abs(other_part-part)/abs(part)
            println("NATIVE CUTOFF GAUGE CONTROL ",(;n,separation,pol=(i,j),change_full,change_part,
                ward=max(kernel.ward(omega,f),reverse_kernel.ward(-omega,g))))
        end
        flush(stdout)
    end
end

if abspath(PROGRAM_FILE)==@__FILE__
    separation=let i=findfirst(s->startswith(s,"--separation="),ARGS)
        isnothing(i) ? 1. : parse(Float64,split(ARGS[i],'=')[2])
    end
    shared=cutoff_exchange_setup(.01)
    bare="--bare" in ARGS
    gauge_control="--gauge-control" in ARGS
    @assert !gauge_control || bare
    for n in parse.(Int,filter(s->!startswith(s,"--"),ARGS))
        if "--ward" in ARGS
            native_spectral_fourth_ward(n;bare,shared,momenta=cutoff_ward_momenta(shared,separation))
        else
            native_cutoff_exchange(n,shared;bare,separation,gauge_control)
        end
    end
end
