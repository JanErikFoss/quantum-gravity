include("audit_spinfoam_full_interface_shape_cubic.jl")

function cubic_swap_fields(reg,data,M,W,field,external,sample)
    gamma=data.gamma
    q=capped_spin_blocks(M.T,reg,data,M,W[1].l)
    p=cap_metric_factor(q,M,gamma,gamma;local_area_chart=true,determinant_safe=true)
    raw=-cap_metric_outer_sources(p,external.both).R
    aux=1:size(p.JD,1)
    metric=length(aux).+(1:length(M.free))
    gauge=last(metric).+(1:p.g)
    K=p.A[aux,aux]
    D=p.D[aux,aux]
    factor=spinfoam_sparse_lu(D*K*D)
    solve_aux(b)=D*(factor\(D*b))
    response=solve_aux(raw[aux,:])
    response+=solve_aux(raw[aux,:]-K*response)
    @assert norm(K*response-raw[aux,:])<1e-8norm(raw[aux,:])
    dressed_force=vcat((raw[metric,:]-p.A[metric,aux]*response)/(im*gamma),raw[gauge,:])
    bare_force=vcat(raw[metric,:]/(im*gamma),raw[gauge,:])
    @assert norm(bare_force[1:length(metric),:]+M.H[M.free,M.boundary]*external.both)<1e-12norm(bare_force)

    reference=sample[M.free,:]
    reference-=M.Q*((M.Q'*M.Q)\(M.Q'*reference))
    load=p.A[aux,metric]*reference
    induced=solve_aux(load)
    induced+=solve_aux(load-K*induced)
    @assert norm(K*induced-load)<1e-8norm(load)
    delta_operator=vcat(-(p.A[metric,aux]*induced)/(im*gamma),zero(bare_force[length(metric)+1:end,:]))
    delta_force=dressed_force-bare_force
    ref_state=vcat(reference,zero(bare_force[length(metric)+1:end,:]))
    bare_residual=bare_force-M.M*ref_state
    paired=delta_force-delta_operator
    matching=(;force=norm(M.R*delta_force),operator=norm(M.R*delta_operator),
        paired=norm(M.R*paired),bare_residual=norm(M.R*bare_residual),
        dressed_residual=norm(M.R*(bare_residual+paired)))

    function dress(b)
        x=p.D*(p.f\(p.D*b))
        for _ in 1:2
            x+=p.D*(p.f\(p.D*(b-p.A*x)))
        end
        @assert norm(p.A*x-b)<1e-8norm(b)
        x
    end
    function bare(b)
        x=M.R*(M.fac\(M.R*b))
        x+=M.R*(M.fac\(M.R*(b-M.M*x)))
        @assert norm(M.M*x-b)<1e-8norm(b)
        x
    end
    function pack(solution)
        result=copy(field)
        result[M.free,:]=solution
        result[M.boundary,:]=external.both
        cap_cubic_normal_clock(M,W,result).field
    end
    function physical_rhs(force)
        vcat(zeros(ComplexF64,length(aux),size(force,2)),
             im*gamma*force[1:length(metric),:],force[length(metric)+1:end,:])
    end
    function rescale(solution)
        vcat(solution[metric,:],solution[gauge,:]/(im*gamma))
    end
    X=dress(raw)
    Y=dress(physical_rhs(dressed_force))
    replay=norm(rescale(X)-rescale(Y))/norm(rescale(X))
    @assert replay<1e-7 replay
    bare_bare=bare(bare_force)
    bare_dressed=bare(dressed_force)
    dressed_bare=dress(physical_rhs(bare_force))
    anchored_operator=ref_state+rescale(dress(physical_rhs(bare_residual)))
    anchored_force=ref_state+bare(bare_residual+paired)
    boundary_field=copy(field)
    boundary_field[M.boundary,:]=external.both
    microscopic=cap_microscopic_decode(q,M,W,boundary_field,p,X)
    (;pack,physical_rhs,rescale,dress,bare_force,dressed_force,replay,bare_bare,
      bare_dressed,dressed_bare,anchored_operator,anchored_force,X,metric,microscopic,matching)
end

function cubic_swap_project(M,out,index)
    H=eigen(Hermitian(Matrix(M.R*M.M*M.R)))
    u=H.vectors[:,index:index]
    loaded=out.dress(out.physical_rhs(M.R\u))
    susceptibility=only(u'*(M.R\out.rescale(loaded)))
    amplitude(x)=vec(u'*(M.R\x))
    (;index,eigenvalue=H.values[index],inverse_susceptibility=inv(susceptibility),
      bare_force=vec(u'*(M.R*out.bare_force)),dressed_force=vec(u'*(M.R*out.dressed_force)),
      bare=amplitude(out.bare_bare),source_only=amplitude(out.bare_dressed),
      operator_only=amplitude(out.rescale(out.dressed_bare)),microscopic=amplitude(out.rescale(out.X)))
end

function cubic_source_swap(T,prep,reg,data,n,steps,case;waves=nothing,expected=nothing,probe_modes=true)
    model=isnothing(waves) ? cap_cubic_inputs(T,prep,n,cap_shape_triad(case),(1,1,-1);steps) :
                            cap_cubic_inputs_waves(T,prep,n,waves;steps)
    ext=cap_stationary_external.(model.meshes,model.waves)
    continuum=cap_stationary_continuum(T,prep,model.meshes,model.waves,ext;transported=!isnothing(waves))
    exact=ComplexF64.(continuum.response)
    reference_error=isnothing(expected) ? missing : norm(exact-expected)/norm(expected)
    @assert ismissing(reference_error) || reference_error<1e-8 reference_error
    out=cubic_swap_fields.(Ref(reg),Ref(data),model.meshes,model.waves,model.fields,ext,continuum.samples)
    function check(fields)
        value=cap_cubic_contract(model.layout,fields,n)
        (;error=norm(value-exact)/norm(exact),value)
    end
    bare=check([x.pack(x.bare_bare[1:length(x.metric),:]) for x in out])
    source_only=check([x.pack(x.bare_dressed[1:length(x.metric),:]) for x in out])
    operator_only=check([x.pack(x.dressed_bare[x.metric,:]) for x in out])
    anchored_operator=check([x.pack(x.anchored_operator[1:length(x.metric),:]) for x in out])
    anchored_force=check([x.pack(x.anchored_force[1:length(x.metric),:]) for x in out])
    microscopic=check([x.pack(x.X[x.metric,:]) for x in out])
    cubic=cap_microscopic_insertion(data,prep,model,getproperty.(out,:microscopic))
    combined=(cubic.metric+cubic.d+cubic.plane+cubic.variance+cubic.ray+cubic.spin)/(im*data.gamma)
    @assert norm(cubic.metric/(im*data.gamma)-microscopic.value)<1e-8norm(exact)
    hybrid=norm(combined-exact)/norm(exact)
    auxiliary=norm(combined-microscopic.value)/norm(exact)
    println("CUBIC SOURCE SWAP ",(;n,steps,case,reference_error,replay=getproperty.(out,:replay),
        bare=bare.error,source_only=source_only.error,operator_only=operator_only.error,
        anchored_force=anchored_force.error,anchored_operator=anchored_operator.error,
        microscopic=microscopic.error,hybrid,auxiliary,matching=getproperty.(out,:matching)))
    if probe_modes && case==2 && n==steps==48
        for (leg,index) in ((1,327),(2,326))
            println("CUBIC SOURCE SWAP MODE ",(;leg,cubic_swap_project(model.meshes[leg],out[leg],index)...))
        end
    end
    flush(stdout)
end

if abspath(PROGRAM_FILE)==@__FILE__
    BLAS.set_num_threads(2)
    setprecision(BigFloat,256)
    T=continuum_fem_setup()
    prep=cap_cubic_cells(T)
    reg=CappedSpin.grav_mesh_data(BigFloat.(T.L))
    data=CappedSpin.bloch_terms(CappedSpin.bloch_geometry(.01))
    case,n=parse.(Int,ARGS[1:2])
    steps=length(ARGS)>2 ? parse.(Int,ARGS[3:end]) : [n]
    foreach(s->cubic_source_swap(T,prep,reg,data,n,s,case),steps)
end
