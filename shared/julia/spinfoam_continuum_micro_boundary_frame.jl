include("spinfoam_continuum_nonlinear_boundary.jl")

function cap_micro_realpair(A)
    kron(real(A),Matrix{Float64}(I,2,2))+kron(imag(A),[0. 1.;-1. 0.])
end

function cap_micro_coherent_pairs(A)
    # Real shape area axes are ordered (x_cos,x_sin,y_cos,y_sin).
    # The antiholomorphic coefficient is read with the Z map below.
    x=[i for i in axes(A,1) if mod(i-1,4)<2]
    (;z=A[x,:]+im*A[x.+2,:],x)
end

function cap_micro_span(A;tol=2e-9)
    s=svd(A;full=false)
    r=count(>(tol*maximum(s.S)),s.S)
    (;Q=s.U[:,1:r],rank=r,S=s.S)
end

function cap_micro_frame_test(config,momentum;spins=min(24,size(config,1)))
    # A flat real plane of area/shape coherent states has a Gaussian
    # frame integral. After calibrating its diagonal, the ratio for
    # endpoints +/-d/2 is exp(||(I-P)Jd||²/4), where d is the real
    # Fock displacement and P projects onto the supplied state plane.
    r(A)=vcat(real(A),imag(A))
    j(A)=vcat(-A[size(A,1)÷2+1:end,:],A[1:size(A,1)÷2,:])
    C=cap_micro_span(r(config)); M=cap_micro_span(r(momentum))
    F=cap_micro_span(hcat(C.Q,M.Q))
    Jc=j(C.Q); Ju=j(F.Q)
    miss=Jc-F.Q*(F.Q'*Jc)
    singular=svdvals(F.Q'*Ju)
    worst=expm1(opnorm(miss)^2/4)
    probe=normalize([sin(i) for i in 1:C.rank])
    held=expm1(norm(miss*probe)^2/4)
    (;config_rank=C.rank,phase_rank=M.rank,rank=F.rank,
      min_symplectic=minimum(singular),
      worst,held,full=expm1(opnorm(Ju-F.Q*(F.Q'*Ju))^2/4),
      missing_spin=norm(miss[vcat(1:spins,size(config,1).+(1:spins)),:])/max(norm(miss),eps()))
end

function cap_micro_decode(config,momentum)
    Y=cap_micro_span(vcat(real(config),imag(config))).Q
    n=size(config,1)
    C=Y[1:n,:]+im*Y[n+1:end,:]
    B=imag(C'*momentum)
    quotient=cap_micro_span(C).Q
    geometry=opnorm(imag(C'*C))
    s=svdvals(B)
    minimum(s)>1e-9maximum(s) || return (;valid=false,geometry,rank=size(quotient,2))
    P=momentum/B
    decoded=quotient*(quotient'*P)
    environment=opnorm(P-decoded)
    # Tracing an orthogonal vacuum oscillator cannot erase where the
    # coherent state has moved. For a unit canonical displacement the
    # overlap of its two environment components is this small.
    (;valid=true,geometry,rank=size(quotient,2),canonical_condition=maximum(s)/minimum(s),
      environment,log_worst_coherence=-environment^2/2,
      reduced_frame=cap_micro_frame_test(C,decoded).worst)
end

function cap_micro_shape_room(config,momentum,shape_source)
    # Grant every cap shape coherent displacement as an independent
    # knob. This is a best-possible span test, not a proposed measure.
    r(A)=vcat(real(A),imag(A))
    C=cap_micro_span(r(config))
    extra=[r(shape_source) r(im*shape_source)]
    U=cap_micro_span(hcat(C.Q,cap_micro_span(r(momentum)).Q,cap_micro_span(extra).Q))
    n=size(config,1)
    Jc=vcat(-C.Q[n+1:end,:],C.Q[1:n,:])
    (;rank=U.rank,worst=expm1(opnorm(Jc-U.Q*(U.Q'*Jc))^2/4))
end

function cap_micro_squeezed_seed(config,momentum;return_map=false)
    r(A)=vcat(real(A),imag(A))
    n=size(config,1); eye=Matrix{Float64}(I,n,n)
    J=[zeros(n,n) -eye;eye zeros(n,n)]
    U=cap_micro_span(hcat(r(config),r(momentum))).Q
    w=U'*J*U
    v=minimum(svdvals(w))
    v>1e-9 || return (;valid=false,min_symplectic=v)
    V=nullspace(U'*J)
    S=hcat(U,V)
    function positive_form(A)
        F=A'*J*A
        sqrt(Symmetric(F'*F))
    end
    W=positive_form(U); H=positive_form(V)
    # This is a constructive comparison seed, not a dynamical one.
    # Give W and its symplectic complement their polar metrics.
    # If G is a pure Gaussian metric then G J G = J.
    G=Symmetric(S'\cat(W,H;dims=(1,2))/S)
    L=sqrt(G)
    rr(A)=A[1:n,:]+im*A[n+1:end,:]
    f=cap_micro_frame_test(rr(L*r(config)),rr(L*r(momentum)))
    result=(;valid=true,min_symplectic=v,
      purity=norm(G*J*G-J)/norm(J),
      squeeze_floor=-.5log(v),
      max_squeeze=.5log(eigmax(G)),
      log_reference_fidelity=-.5logdet(cholesky(Symmetric((G+I)/2))),
      log_frame_density=.5logdet(cholesky(Symmetric(W))),
      repaired=f.worst)
    return_map ? merge(result,(;map=L)) : result
end

function cap_micro_apply_seed(seed,config,P)
    n=size(config,1)
    function lift(A)
        a=seed.map*vcat(real(A),imag(A))
        a[1:n,:]+im*a[n+1:end,:]
    end
    cap_micro_frame_test(lift(config),lift(P))
end

function cap_micro_common_seed_test(a,p,b,q)
    # If a common compatible complex structure preserves both planes,
    # their symplectic projections become orthogonal in its positive
    # metric. The product restricted to the first plane must then be a
    # positive contraction, regardless of the original metric.
    r(A)=vcat(real(A),imag(A))
    A=cap_micro_span(hcat(r(a),r(p))).Q
    B=cap_micro_span(hcat(r(b),r(q))).Q
    n=size(a,1); eye=Matrix{Float64}(I,n,n)
    J=[zeros(n,n) -eye;eye zeros(n,n)]
    a1=A'*J*A; b1=B'*J*B
    minsv=min(minimum(svdvals(a1)),minimum(svdvals(b1)))
    minsv>1e-9 || return (;valid=false,minsv)
    cross=(a1\(A'*J*B))*(b1\(B'*J*A))
    values=eigvals(cross)
    spectrum=(;minimum=minimum(real(values)),maximum=maximum(real(values)),imaginary=maximum(abs,imag(values)))
    violation=max(-spectrum.minimum,spectrum.maximum-1,spectrum.imaginary,0.)
    (;valid=true,minsv,spectrum,violation)
end

function cap_micro_conditional_frame(A,position,momentum;spins=24)
    R=Symmetric(-2real(A)); lambda=eigmin(R)
    lambda>0 || return (;valid=false,lambda)
    root=cholesky(R).U
    # The (real) coordinate shifts include Weyl transport for the
    # coherent shape variables and literal translation for real spin.
    phase=zeros(size(position))
    for j in (spins+1):4:size(position,1),a in 0:1
        phase[j+a,:]=position[j+a+2,:]
        phase[j+a+2,:]=-position[j+a,:]
    end
    L=-A*position+im*phase
    config=root'\L; P=root'\momentum
    shape=zeros(ComplexF64,size(position,1),(size(position,1)-spins)÷2)
    for (i,j) in pairs([j for j in spins+1:size(position,1) if mod(j-spins-1,4)<2])
        shape[j,i]=1;shape[j+2,i]=-im
    end
    (;valid=true,lambda,condition=opnorm(R)/lambda,frame=cap_micro_frame_test(config,P;spins),
      decoding=cap_micro_decode(config,P),shape_room=cap_micro_shape_room(config,P,root'\shape),
      seed=cap_micro_squeezed_seed(config,P))
end

function cap_micro_phase_blocks(T,reg,data,cal,n,axis,cells,steps;J=1048576.)
    gamma=data.gamma
    l=zeros(3); l[axis]=2pi*n/cells
    waves=[bloch_matched_wave(T,l,j) for j in 1:2]
    M=bloch_matched_mesh(T,n,l,waves[1].N;steps)
    Q=capped_spin_blocks(T,reg,data,M,l)
    B=microscopic_cap_wedges(Q,data,M,l)
    C=cap_channel_tangent(B,data)
    cap=bloch_cap_area(T,l,n); c=capped_tt_lift(M,l,waves)
    horizont=merge(C,(;S=C.Sh))
    V=cap_length_channels(B,horizont,Q,M,l,M.X*c.B)
    con=cap_regge_contact(T,reg,Q,B,M,l)
    P=con.valid*con.valid'; W=cap_shape_axes(C)
    S=cap_boost_completed_exchange(Q,B,horizont,M,c,con,cal,gamma,cap_endpoint_section(B,data,n))
    b=[cap.keys[Tuple(Q.face_types[f][i] for i in (2,3,4,6,7,8))] for (_,f) in B.spins[1:12]]
    area=repeat(cap.areas[b];inner=2)
    scale=J*n^2*cells/4
    nu=sqrt(scale*2/n^2)
    spinmu=sqrt(J*cells/2)./sqrt.(area)
    qspin=.5spinmu.*cap_micro_realpair(V.map[25:36,1:2])
    shape_config=cap_micro_coherent_pairs(nu*cap_micro_realpair(W[1:12,1:12]\V.map[1:12,1:2])).z
    config=vcat(qspin,shape_config)
    position=vcat(2qspin,nu*cap_micro_realpair(W[1:12,1:12]\V.map[1:12,1:2]))
    F=cat(Diagonal(sqrt.(area)/sqrt(J*cells/2)),kron(W[1:12,1:12],Matrix{Float64}(I,2,2))/nu;dims=(1,2))
    # Source at the lower cap from the upper metric probes. Keep the
    # opposite Bloch fiber through the two-sided matrix before pairing.
    # The lower shape Bargmann component is a bra, so its coefficient
    # of bar(z) produces a ket displacement, not its complex conjugate.
    function packed(E)
        R=copy(E.ports)
        h=cap_conditioned_section(B,merge(C,(;A=C.A*P)),data,n)
        R[25:48,1:24]+=h; R[1:24,25:48]-=h'
        H=real_bloch_interleave([E.metric E.mix_back;E.mix R])
        shape=scale/nu * kron(W[1:12,1:12]',Matrix{Float64}(I,2,2))*H[9:32,5:8]
        paired=cap_micro_coherent_pairs(shape)
        z=paired.z/2
        polar=norm(shape[paired.x.+2,:]+im*shape[paired.x,:])/norm(shape)
        spin=(scale/sqrt(J*cells/2))*sqrt.(area).*H[57:80,5:8]
        ix=vcat(57:80,9:32)
        A=scale*transpose(F)*H[ix,ix]*F
        # Declare the same spin packet as before, but keep the actual
        # same-cap quadratic shape squeeze and spin/shape correlations.
        A[1:24,1:24]-=.5I
        (;z,spin,polar,A,source=scale*transpose(F)*H[ix,5:8])
    end
    raw=packed(S.bare); full=packed(S.full)
    boost=full.spin-raw.spin
    (;config,position,raw,full,boost,V.closure_gap,lift_spill=norm((M.X*c.B)[1:7,3:4])/norm((M.X*c.B)[8:14,3:4]))
end

function cap_micro_frame_run(n,axes;gamma=.01,cells_list=(4,32,128),steps_list=(4,8))
    T=continuum_fem_setup(); reg=CappedSpin.grav_mesh_data(BigFloat.(T.L))
    data=CappedSpin.bloch_terms(CappedSpin.bloch_geometry(gamma))
    cal=cap_boost_convention(data,reg)
    prepared=Dict{Tuple{Int,Int},Any}()
    for axis in axes,cells in cells_list,steps in steps_list
        b=cap_micro_phase_blocks(T,reg,data,cal,n,axis,cells,steps)
        if length(steps_list)>1
            joint=vcat(im*imag(b.full.spin),b.full.z)
            key=(axis,cells)
            seed=cap_micro_squeezed_seed(b.config,joint;return_map=true)
            if haskey(prepared,key)
                ref,from,old_config,old_joint=prepared[key]
                if ref.valid && seed.valid
                    f=cap_micro_apply_seed(ref,b.config,joint)
                    common=cap_micro_common_seed_test(old_config,old_joint,b.config,joint)
                    println("CAP_MICRO_HELD_SEED ",(;n,axis,cells,from,steps,gamma,f,train_squeeze=ref.max_squeeze,
                        held_tune=seed.repaired,common));flush(stdout)
                end
            else
                prepared[key]=(seed,steps,b.config,joint)
            end
        end
        for (label,p) in ((:boost,vcat(im*imag(b.boost),zero(b.full.z))),
                          (:shape,vcat(zero(b.full.spin),b.full.z)),
                          (:spin_phase,vcat(im*imag(b.full.spin),zero(b.full.z))),
                          (:joint_phase,vcat(im*imag(b.full.spin),b.full.z)),
                          (:joint_with_tilt,vcat(b.full.spin,b.full.z)))
            f=cap_micro_frame_test(b.config,p)
            println("CAP_MICRO_FRAME ",(;n,axis,cells,steps,gamma,label,f,b.closure_gap,b.lift_spill,polar=b.full.polar,
                spin_tilt=norm(real(b.full.spin))/norm(b.full.spin),shape_source=norm(b.full.z),spin_source=norm(b.full.spin)));flush(stdout)
            if label==:joint_phase || label==:boost
                decoding=cap_micro_decode(b.config,p)
                shapes=vcat(zeros(ComplexF64,24,12),Matrix{ComplexF64}(I,12,12))
                shape_room=cap_micro_shape_room(b.config,p,shapes)
                println("CAP_MICRO_DECODE ",(;n,axis,cells,steps,gamma,label,decoding,shape_room));flush(stdout)
            end
        end
        for (label,source) in ((:joint_phase,vcat(im*imag(b.full.source[1:24,:]),b.full.source[25:end,:])),
                               (:joint_with_tilt,b.full.source))
            f=cap_micro_conditional_frame(b.full.A,b.position,source)
            println("CAP_MICRO_CONDITIONAL_FRAME ",(;n,axis,cells,steps,gamma,label,f));flush(stdout)
        end
        if cells==128
            noise=Diagonal(vcat(fill(.5,24),zeros(24)))
            for width in (.5,2.)
                D=Diagonal(vcat(fill(width,24),ones(24)))
                A=D*(b.full.A+noise)*D-noise
                f=cap_micro_conditional_frame(A,D\b.position,D*b.full.source)
                println("CAP_MICRO_WIDTH ",(;n,axis,cells,steps,gamma,width,f));flush(stdout)
            end
        end
    end
end

if abspath(PROGRAM_FILE)==@__FILE__
    setprecision(BigFloat,256); BLAS.set_num_threads(2)
    x=parse.(Int,ARGS)
    cap_micro_frame_run(x[1],x[2:end])
end
