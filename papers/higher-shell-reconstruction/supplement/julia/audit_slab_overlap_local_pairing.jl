include("audit_slab_overlap_tensor_packet.jl")

function pc_shell_poly_contract(cells,series,boundary,order)
    keys=pc24_facets.(cells)
    tensors=[Array{ComplexF64}[x...] for x in series]
    bound=zeros(order+1)
    bound[1]=norm(tensors[1][2])
    while length(tensors)>1
        j=findfirst(k->!isempty(intersect(keys[1],keys[k])),2:length(tensors))
        b=isnothing(j) ? 2 : j+1
        L=tensors[1]
        R=tensors[b]
        shared=intersect(keys[1],keys[b])
        outgoing=[setdiff(keys[1],shared);setdiff(keys[b],shared)]
        @assert length(R)==2
        contract(A,B)=pcop_contract(A,B,keys[1],keys[b],outgoing)
        base=[contract(T,R[1]) for T in L]
        upgrade=[contract(T,R[2]) for T in L]
        high=min(order,length(L))
        tensors[1]=[begin
            if d==0
                base[1]
            elseif d==length(L)
                upgrade[d]
            else
                base[d+1]+upgrade[d]
            end
        end for d in 0:high]
        bound .*=norm(R[1]+R[2])
        for d in 0:min(order,length(L)-1)
            bound[d+1]+=norm(upgrade[d+1])
        end
        keys[1]=outgoing
        deleteat!(tensors,b)
        deleteat!(keys,b)
    end
    perm=[something(findfirst(==(t),only(keys))) for t in boundary]
    (;coefficients=[permutedims(A,perm) for A in only(tensors)],bound)
end

function pc_local_shell_models(cells,boundary,frames,low,high,order)
    dims=Tuple(size(frames[t],2) for t in boundary)
    sums=[zeros(ComplexF64,dims) for _ in 0:order]
    plain=zero(first(sums))
    forecast_sum=high>=2 ? zero(first(sums)) : nothing
    remainder=zeros(order+1)
    cache=[IdDict() for _ in cells]
    checked=Ref(false)
    maximum_residual=Ref(0.)
    local_count=Ref(0)
    function visit(data,channels,weight,high_vertices)
        local_data=map(eachindex(cells)) do i
            get!(cache[i],data.data[i]) do
                old=pc_projected_vertex(data.data[i][low+1],cells[i],data.orient[i],frames)
                target=high_vertices[i]
                a=iszero(norm(old)) ? one(ComplexF64) : dot(old,target)/sum(abs2,old)
                base=a*old
                change=target-base
                local_count[]+=1
                maximum_residual[]=max(maximum_residual[],
                    norm(change)/max(norm(target),eps()))
                forecast=if high>=2
                    previous=pc_projected_vertex(data.data[i][low],cells[i],data.orient[i],frames)
                    previous_step=low>=2 ?
                        previous-pc_projected_vertex(data.data[i][low-1],cells[i],data.orient[i],frames) :
                        previous
                    latest_step=old-previous
                    ratio=norm(previous_step)>0 ? dot(previous_step,latest_step)/sum(abs2,previous_step) : 0.
                    old+ratio*latest_step
                else
                    nothing
                end
                (;old,series=[base,change],forecast)
            end
        end
        old=getproperty.(local_data,:old)
        series=getproperty.(local_data,:series)
        jet=pc_shell_poly_contract(cells,series,boundary,order)
        remainder.+=weight.*jet.bound
        orientation=zeros(Int,length(cells))
        plain.+=weight*pc24_patch_history(cells,old,orientation,boundary,channels)
        if !isnothing(forecast_sum)
            prediction=getproperty.(local_data,:forecast)
            forecast_sum.+=weight*pc24_patch_history(cells,prediction,orientation,boundary,channels)
        end
        for (u,v) in zip(sums,jet.coefficients)
            u.+=weight*v
        end
        if !checked[]
            complete=pc_shell_poly_contract(cells,series,boundary,length(cells))
            expected=pc24_patch_history(cells,high_vertices,zeros(Int,length(cells)),boundary,channels)
            @assert norm(sum(complete.coefficients)-expected)<1e-10*max(norm(expected),eps())
            checked[]=true
        end
    end
    function finish()
        @assert checked[]
        println("LOCAL SHELL ASSEMBLY ",(;low,high,local_count=local_count[],maximum_residual=maximum_residual[]))
        tensors=[plain,accumulate(+,sums)...]
        bound=[NaN;remainder]
        if !isnothing(forecast_sum)
            push!(tensors,forecast_sum)
            push!(bound,NaN)
        end
        (;tensors,bound)
    end
    (;visit,finish)
end

function pc_local_pairing_model(s,B,bound)
    C,M,F=s.stages
    U=s.V
    L=B*U
    R=F*U
    E=eigen(Hermitian(L'*L))
    support=findall(>(1e-12*last(E.values)),E.values)
    W=Diagonal(inv.(sqrt.(E.values[support])))*E.vectors[:,support]'
    estimate=W*(L')
    actual=W*(R')
    gram=Hermitian(actual*actual')
    vac=s.packet[:,1]
    predicted_norm=norm(estimate*(B*vac))
    actual_norm=norm(actual*(F*vac))
    @assert min(predicted_norm,actual_norm)>0
    if isfinite(bound)
        @assert norm(F-B)<=bound+1e-9*norm(F)
    end
    delta_bound=bound*opnorm(W)
    (;W,estimate,actual,eigen=eigvals(gram),predicted_norm,actual_norm,
        metric_bound=2delta_bound+delta_bound^2,
        vacuum_factor=norm(C'*(C*vac))/predicted_norm,
        operator_error=norm(B-F)/norm(F),
        frame_error=norm(L-R)/norm(R),relative_operator_defect=opnorm((R-L)*W'))
end

function pc_local_pairing_packet(T,input,models,bank,depth_max)
    paths=[map(B->m.vacuum_factor*(m.actual*(B*V)),pc_tensor_packet_edge_blocks(s,3))
        for (s,V,m) in zip(T,input.banks,models)]
    layers=[m.actual*m.actual' for m in models]
    for depth in 1:depth_max
        Y=[a+b for (a,b) in paths]
        y=vcat(Y...)
        mass=[sum(abs2,A[:,1]) for A in Y]
        weights=mass/sum(mass)
        if depth in (1,4,8,16)
            shape=map(Y) do A
                if min(norm(A[:,2]),norm(A[:,3]))<1e-100
                    return 0.
                end
                pc_tensor_packet_distance(A[:,2:2],A[:,3:3])
            end
            a=vcat(first.(paths)...)
            b=vcat(last.(paths)...)
            measured=pc_tensor_packet_moment([[r] for r in Y],bank.coordinates,input)
            println("LOCAL PAIRING REPEAT ",(;depth,weights,participation=inv(sum(abs2,weights)),
                combined=pc_tensor_packet_distance(y[:,2:2],y[:,3:3]),within=dot(weights,shape),
                parity_record=pc_tensor_packet_distance(hcat(a[:,2],b[:,2]),hcat(a[:,3],b[:,3])),
                moment_error=measured.error))
        end
        scale=norm(y)
        paths=[map(A->G*A/scale,ab) for (G,ab) in zip(layers,paths)]
    end
end

using DelimitedFiles

"""Export a sector's coherent frame, restricted transfers and full tensor norms."""
function export_sector(directory, index, sector, names)
    path = joinpath(directory, string(index))
    mkpath(path)
    V = sector.V
    F = sector.stages[3]
    save(label, A) = writedlm(joinpath(path, string(label) * ".tsv"), [real(A) imag(A)])
    println("Sector ", index, " dimensions ", size(F), " frame ", size(V))
    save("frame", V)
    save("exact", F)
    open(joinpath(path, "norms.tsv"), "w") do io
        println(io, "name\tfull_norm\tresidual_norm\tremainder")
        for (k, label) in enumerate(names)
            B = sector.local_model[k]
            save(label, B)
            println(io, join((label,norm(F),norm(B-F),sector.bound[k]),'\t'))
        end
    end
end

function audit_local_pairing(scale,J,S,width;slots=5,order=2,thin=false,output=nothing)
    if output !== nothing
        ispath(output) && error("Choose a fresh output directory")
        mkpath(output)
    end
    BLAS.set_num_threads(2)
    setprecision(BigFloat,320)
    D=pc_packet_reference(thin ? pc24_rational_embedding() : pc_packet_geometry())
    G=pc_tensor_area_directions(D,scale,.5)
    metric=(;G...,metric=real.(G.metric),area=real.(G.area))
    bank=pc_tensor_packet_bank(D,scale,width,G.area;slots)
    hook(cells,boundary,frames)=pc_local_shell_models(cells,boundary,frames,S-1,S,order)
    T=map(n->pc_projected_sector(D,scale,J,S;matched=true,
        colours=Dict(zip(D.faces,n)),fine_observer=hook,keep_parities=true),bank.data)
    input=pc_tensor_packet_input(D,bank,T,metric,pc_tensor_phase_jacobian(D),width;calibrated=true,mode=:moment)
    names=(:low,:gain,ntuple(i->Symbol("order",i),order)...)
    S>=2 && (names=(names...,:forecast))
    if output !== nothing
        writedlm(joinpath(output, "labels.tsv"), transpose(hcat(bank.data...)))
        for (index, sector) in enumerate(T)
            export_sector(output, index, sector, names)
        end
    end
    for (index,name) in enumerate((names...,:exact))
        models=map(T) do s
            B=name==:exact ? s.stages[3] : s.local_model[index]
            pc_local_pairing_model(s,B,name==:exact ? 0. : s.bound[index])
        end
        println("LOCAL PAIRING MODEL ",(;name,operator_errors=getproperty.(models,:operator_error),
            frame_errors=getproperty.(models,:frame_error),relative_defect=getproperty.(models,:relative_operator_defect),
            relative_vacuum=[m.actual_norm/m.predicted_norm for m in models],
            eigen_ranges=[extrema(m.eigen) for m in models],metric_bound=getproperty.(models,:metric_bound)))
        pc_local_pairing_packet(T,input,models,bank,16)
        flush(stdout)
    end
end

if abspath(PROGRAM_FILE)==@__FILE__
    audit_local_pairing(parse.(Int,ARGS[1:3])...,parse(Float64,ARGS[4]);
        slots=length(ARGS)>4 ? parse(Int,ARGS[5]) : 5,
        order=length(ARGS)>5 ? parse(Int,ARGS[6]) : 2,
        thin="thin-geometry" in ARGS, output=get(ENV,"EPRL_PAIRING_OUTPUT",nothing))
end