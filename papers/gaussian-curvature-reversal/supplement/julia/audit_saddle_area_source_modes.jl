using LinearAlgebra, Serialization

function endpoint_area_source_modes(fixed,profiled;angles=256)
    @assert size(fixed)==size(profiled) && size(fixed,1)==size(fixed,2)
    @assert angles>=4
    metric=Symmetric(real.(fixed))
    lower=cholesky(metric).L
    whitened=(lower\profiled)/transpose(lower)
    real_part=Symmetric(Float64.(real.(whitened)))
    imag_part=Symmetric(Float64.(imag.(whitened)))
    sampled=-Inf
    witness=zeros(Float64,size(fixed,1))
    for k in 0:angles-1
        theta=2pi*k/angles
        eig=eigen(Symmetric(cos(theta)*real_part+sin(theta)*imag_part))
        if last(eig.values)>sampled
            sampled=last(eig.values)
            witness=eig.vectors[:,end]
        end
    end
    direction=normalize(transpose(lower)\BigFloat.(witness))
    if direction[argmax(abs.(direction))]<0
        direction=-direction
    end
    fixed_response=sum(direction.*(fixed*direction))
    profiled_response=sum(direction.*(profiled*direction))
    lower_ratio=abs(profiled_response)/real(fixed_response)
    # A phase within pi/angles of the optimal phase retains at least this cosine factor.
    upper_ratio=(sampled+64eps(Float64)*norm(ComplexF64.(whitened)))/cos(pi/angles)
    return (;direction,fixed_response,profiled_response,lower_ratio,upper_ratio,
        fixed_eigenvalues=eigvals(Symmetric(Float64.(metric))),
        whitened_singular_values=svdvals(ComplexF64.(whitened)))
end

function endpoint_audit_area_source_modes(paths)
    @assert !isempty(paths)
    results=NamedTuple[]
    faces=nothing
    for path in paths
        data=deserialize(path)
        faces=isnothing(faces) ? data.faces : faces
        @assert data.faces==faces
        modes=endpoint_area_source_modes(data.spin_covariance,data.response.area_covariance)
        contrast=BigFloat[1,-1,1,-1]/2
        contrast_ratio=abs(sum(contrast.*(data.response.area_covariance*contrast)))/
            real(sum(contrast.*(data.spin_covariance*contrast)))
        push!(results,modes)
        println("ENDPOINT COMPLETE FOUR SPIN AREA SOURCE MODE ", (;data.v,faces,
            direction=Float64.(modes.direction),fixed=ComplexF64(modes.fixed_response),
            profiled=ComplexF64(modes.profiled_response),ratio_lower=Float64(modes.lower_ratio),
            ratio_upper=modes.upper_ratio,contrast_ratio=Float64(contrast_ratio),
            modes.fixed_eigenvalues,modes.whitened_singular_values))
    end
    if length(results)==2
        alignment=abs(dot(results[1].direction,results[2].direction))
        println("ENDPOINT COMPLETE FOUR SPIN AREA SOURCE MODE COMPARISON ", (;alignment=Float64(alignment)))
    end
end

function endpoint_read_area_source_checks(path)
    prefix="ENDPOINT COMPLETE FOUR SPIN SADDLE AREA SOURCE CHECK "
    bytes=read(path)
    text=if length(bytes)>=2 && bytes[1]==0xff && bytes[2]==0xfe
        transcode(String,ltoh.(reinterpret(UInt16,view(bytes,3:length(bytes)))))
    else
        String(bytes)
    end
    lines=filter(line->startswith(line,prefix),split(text,'\n'))
    isempty(lines) && throw(ArgumentError("no completed area-source check in $path"))
    return map(endpoint_parse_area_source_check,lines)
end

endpoint_read_area_source_check(path)=last(endpoint_read_area_source_checks(path))

function endpoint_parse_area_source_check(line)
    field(key)=strip(match(Regex("\\b"*key*" = ([^,)]*)"),line).captures[1])
    vector(key,T)=begin
        entry=match(Regex("\\b"*key*" = \\[([^\\]]*)\\]"),line)
        isnothing(entry) ? nothing : parse.(T,strip.(split(entry.captures[1],',')))
    end
    scalar(key)=parse(Complex{BigFloat},replace(field(key),r"\s"=>""))
    return (;v=parse(Float64,field("v")),step=parse(BigFloat,field("step")),faces=vector("faces",Int),
        direction=vector("direction",BigFloat),on_shell=scalar("on_shell"),prefactor=scalar("prefactor"),
        prefactor_step_change=field("prefactor_step_change")=="missing" ? missing : parse(BigFloat,field("prefactor_step_change")))
end

function endpoint_audit_area_source_plane(response_path,standard_path,dominant_path,orthogonal_path,validation_path=nothing)
    archived=deserialize(response_path)
    standard,dominant,orthogonal=endpoint_read_area_source_check.((standard_path,dominant_path,orthogonal_path))
    sources=(standard,dominant,orthogonal)
    @assert all(source->source.v==archived.v && source.step==standard.step,sources)
    @assert all(source->isnothing(source.faces) || source.faces==archived.faces,sources)
    # The original standard-source audit predates the direction and face-order fields.
    baseline=isnothing(standard.direction) ? BigFloat[1,-1,1,-1]/2 : normalize(standard.direction)
    transverse=normalize(orthogonal.direction)
    mixed=normalize(dominant.direction)
    basis=hcat(baseline,transverse)
    coordinates=basis\mixed
    @assert abs(dot(baseline,transverse))<big"1e-14"
    @assert norm(basis*coordinates-mixed)<big"1e-14"
    a,b=coordinates
    @assert abs(a*b)>big"0.01"
    function restrict(key)
        x,y,z=getproperty.(sources,key)
        cross=(y-a^2*x-b^2*z)/(2a*b)
        return [x cross;cross z]
    end
    fixed=transpose(basis)*archived.spin_covariance*basis
    leading=transpose(basis)*archived.response.area_covariance*basis
    reconstructed_action=restrict(:on_shell)
    action_error=norm(reconstructed_action-leading)/norm(leading)
    @assert action_error<big"1e-12"
    prefactor=restrict(:prefactor)
    corrected=leading+prefactor
    for (name,matrix) in ((:action,leading),(:prefactor,prefactor),(:combined,corrected))
        modes=endpoint_area_source_modes(fixed,matrix)
        println("ENDPOINT COMPLETE FOUR SPIN AREA SOURCE PLANE ", (;archived.v,name,archived.faces,
            ratio_lower=Float64(modes.lower_ratio),ratio_upper=modes.upper_ratio,
            direction=Float64.(basis*modes.direction),profiled=ComplexF64(modes.profiled_response),
            real_eigenvalues=eigvals(Symmetric(Float64.(real.(matrix))))))
    end
    println("ENDPOINT COMPLETE FOUR SPIN AREA SOURCE PLANE REPLAY ", (;archived.v,
        relative_action_difference=Float64(action_error),
        prefactor=ComplexF64.(prefactor),combined=ComplexF64.(corrected),
        maximum_prefactor_step_change=Float64(maximum(source->source.prefactor_step_change,sources))))
    if !isnothing(validation_path)
        validation=endpoint_read_area_source_check(validation_path)
        @assert validation.v==archived.v && validation.faces==archived.faces && validation.step==standard.step
        direction=normalize(validation.direction)
        coordinates=basis\direction
        out_of_plane=norm(direction-basis*coordinates)
        @assert out_of_plane<big"1e-14"
        predicted=sum(coordinates.*(corrected*coordinates))
        measured=validation.on_shell+validation.prefactor
        absolute_difference=abs(predicted-measured)
        fixed_response=sum(direction.*(archived.spin_covariance*direction))
        println("ENDPOINT COMPLETE FOUR SPIN AREA SOURCE PLANE VALIDATION ", (;archived.v,
            out_of_plane=Float64(out_of_plane),predicted=ComplexF64(predicted),measured=ComplexF64(measured),
            absolute_difference=Float64(absolute_difference),
            relative_difference=Float64(absolute_difference/abs(measured)),
            fixed_ratio=Float64(abs(measured)/real(fixed_response)),
            prefactor_step_change=Float64(validation.prefactor_step_change)))
    end
end

function endpoint_area_source_design(directions)
    n=size(directions,1)
    n>0 && all(isfinite,directions) || throw(ArgumentError("area-source directions must be finite vectors"))
    entries=[(i,j) for i in 1:n for j in i:n]
    size(directions,2)>=length(entries) ||
        throw(ArgumentError("too few area-source directions to determine a symmetric form"))
    factor=sqrt(eltype(directions)(2))
    design=[(i==j ? one(factor) : factor)*directions[i,k]*directions[j,k]
        for k in axes(directions,2),(i,j) in entries]
    singular=svdvals(Float64.(design))
    minimum_singular=last(singular)
    minimum_singular>64eps(Float64)*first(singular) ||
        throw(ArgumentError("area-source directions do not determine a symmetric form"))
    return (;design,entries,factor,minimum_singular,condition=first(singular)/minimum_singular)
end

function endpoint_fit_area_source_form(directions,values;sample_errors=nothing)
    frame=endpoint_area_source_design(directions)
    length(values)==size(frame.design,1) || throw(DimensionMismatch("one response per source direction"))
    coefficients=qr(frame.design)\values
    matrix=zeros(eltype(coefficients),size(directions,1),size(directions,1))
    for ((i,j),coefficient) in zip(frame.entries,coefficients)
        matrix[i,j]=matrix[j,i]=i==j ? coefficient : coefficient/frame.factor
    end
    if !isnothing(sample_errors)
        length(sample_errors)==length(values) && all(>=(0),sample_errors) ||
            throw(ArgumentError("source error bounds must be nonnegative and match the measurements"))
    end
    error_scale=isnothing(sample_errors) ? nothing : norm(sample_errors)/frame.minimum_singular
    return (;matrix,residual=norm(frame.design*coefficients-values),error_scale,frame.minimum_singular,frame.condition)
end

function endpoint_balanced_four_area_directions(number=BigFloat)
    axes=Matrix{number}(I,4,4)
    return hcat([(axes[:,i]+sign*axes[:,j])/sqrt(number(2))
        for i in 1:4 for j in i+1:4 for sign in (-1,1)]...)
end

function endpoint_audit_full_area_source(response_path,full_path,validation_path=nothing)
    reference=deserialize(response_path)
    if endswith(full_path,".jls")
        data=deserialize(full_path)
        directions=hcat(getproperty.(data.reports,:direction)...)
        actions=[report.action.value for report in data.reports]
        prefactors=[report.prefactor.value for report in data.reports]
        changes=[report.prefactor.step_change for report in data.reports]
    else
        reports=endpoint_read_area_source_checks(full_path)
        @assert all(report->report.v==reference.v && report.faces==reference.faces,reports)
        directions=hcat(normalize.(getproperty.(reports,:direction))...)
        actions=getproperty.(reports,:on_shell)
        prefactors=getproperty.(reports,:prefactor)
        changes=getproperty.(reports,:prefactor_step_change)
    end
    action=endpoint_fit_area_source_form(directions,actions)
    step_errors=any(ismissing,changes) ? nothing : changes
    prefactor=endpoint_fit_area_source_form(directions,prefactors;sample_errors=step_errors)
    leading=reference.response.area_covariance
    combined=leading+prefactor.matrix
    action_error=norm(action.matrix-leading)/norm(leading)
    @assert action_error<big"1e-12"
    if endswith(full_path,".jls")
        @assert norm(prefactor.matrix-data.basis*data.prefactor*transpose(data.basis))/norm(prefactor.matrix)<big"1e-12"
    end
    for (name,matrix) in ((:action,leading),(:prefactor,prefactor.matrix),(:combined,combined))
        modes=endpoint_area_source_modes(reference.spin_covariance,matrix)
        signs=eigvals(Symmetric(Float64.(real.(matrix))))
        println("FULL AREA SOURCE MODE ", (;name,reference.faces,ratio_lower=Float64(modes.lower_ratio),
            ratio_upper=modes.upper_ratio,direction=Float64.(modes.direction),real_eigenvalues=signs))
    end
    println("FULL AREA SOURCE FIT ", (;action_error=Float64(action_error),prefactor.condition,
        fit_residual=Float64(prefactor.residual),prefactor_step_sensitivity=isnothing(prefactor.error_scale) ? missing : Float64(prefactor.error_scale)))
    if !isnothing(validation_path)
        validation=endpoint_read_area_source_check(validation_path)
        @assert validation.v==reference.v && validation.faces==reference.faces
        direction=normalize(validation.direction)
        predicted=transpose(direction)*combined*direction
        measured=validation.on_shell+validation.prefactor
        println("FULL AREA SOURCE INDEPENDENT DIRECTION ", (;absolute_error=Float64(abs(predicted-measured)),
            relative_error=Float64(abs(predicted-measured)/abs(measured)),predicted=ComplexF64(predicted),
            measured=ComplexF64(measured)))
    end
end

if abspath(PROGRAM_FILE)==@__FILE__
    if !isempty(ARGS) && first(ARGS)=="plane"
        endpoint_audit_area_source_plane(ARGS[2:end]...)
    elseif !isempty(ARGS) && first(ARGS)=="full"
        endpoint_audit_full_area_source(ARGS[2:end]...)
    else
        endpoint_audit_area_source_modes(ARGS)
    end
end
