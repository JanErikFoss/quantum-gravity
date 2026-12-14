include("audit_native_reduced_sector_transfer.jl")

# If A is the propagated vacuum, h^T z times that vacuum has Gram
# (I-A*A')^{-1} after division by the vacuum norm.
function memory_tangent_frame(A,tensor)
    factor=cholesky(Hermitian(I-A*A'))
    metric=factor.L\Matrix{ComplexF64}(I,size(A)...)
    q=qr(metric*tensor).Q*Matrix{ComplexF64}(I,size(A)...)
    (;metric,tensor=q[:,axes(tensor,2)],spectator=q[:,size(tensor,2)+1:end])
end

function memory_response(blocks,kept;start=1)
    B=blocks[start].B
    V=kept[start]
    tail=V*(V'*B)
    returns=Matrix{ComplexF64}[]
    discarded=Float64[opnorm(B-tail)]
    for j in start+1:length(blocks)
        block=blocks[j]
        push!(returns,block.L*tail)
        if j<length(blocks)
            transported=block.D*tail
            V=kept[j]
            tail=V*(V'*transported)
            push!(discarded,opnorm(transported-tail))
        end
    end
    (;returns,discarded)
end

function memory_transfer(transforms,frames,kept)
    transfer=first(transforms)
    for j in eachindex(kept)
        frame=frames[j]
        V=hcat(frame.tensor,frame.spectator*kept[j])
        transfer=transforms[j+1]*(V*(V'*transfer))
    end
    last(frames).tensor'*transfer
end

function memory_reach(blocks,cut,first_cut)
    reached=blocks[cut].B
    carrying=blocks[cut].D
    for j in cut-1:-1:first_cut
        reached=hcat(reached,carrying*blocks[j].B)
        carrying=carrying*blocks[j].D
    end
    reached
end

# Keep a square root of the approximate reachability Gram at the preceding cut.
function memory_recursive_bases(blocks,modes)
    reach=first(blocks).B
    bases=Matrix{ComplexF64}[]
    for j in 1:length(blocks)-1
        F=svd(reach)
        retained=1:min(modes,length(F.S))
        V=F.U[:,retained]
        push!(bases,V)
        if j+1<length(blocks)
            next=blocks[j+1]
            reach=hcat(next.B,(next.D*V)*Diagonal(F.S[retained]))
        end
    end
    bases
end

# Products crossing this cut factor through its spectator space.
function memory_hankel(blocks,cut)
    reached=memory_reach(blocks,cut,1)
    observed=blocks[cut+1].L
    carrying=blocks[cut+1].D
    for j in cut+2:length(blocks)
        observed=vcat(observed,blocks[j].L*carrying)
        carrying=blocks[j].D*carrying
    end
    (;reached=svdvals(reached),observed=svdvals(observed),singular=svdvals(observed*reached))
end

function memory_direct_check(context,archive,covariance,source)
    ix=context.cap_indices
    P=context.cap_chart
    raw=rewindow_compact_kernel(archive,context.window)
    kernel=transpose(P)*raw[ix,ix]*P
    A=context.input_covariance
    input=collect(axes(A,1))
    output=length(input).+(1:size(covariance,1))
    exact=compact_contract(kernel,input,output,A,context.input_source)
    composed=tangent_gram(covariance,source)
    direct=tangent_gram(exact.A,exact.source)
    (;covariance=norm(covariance-exact.A)/norm(exact.A),
      source=norm(source-exact.source)/norm(exact.source),
      gram=norm(composed.gram-direct.gram)/norm(direct.gram))
end

function audit_spectator_memory(context,reference,scan;slabs=8,sequence=:constant,direct=nothing)
    @assert slabs>=2
    A=context.input_covariance
    h=context.input_source
    k=size(A,1)
    m=size(context.cut_axes,1)
    tensor=context.cut_axes[:,context.t]
    frame=memory_tangent_frame(A,Matrix{ComplexF64}(I,k,k))
    blocks=NamedTuple[]
    transforms=Matrix{ComplexF64}[]
    frames=typeof(frame)[]
    composed=frame.metric*h
    margins=Float64[]
    for j in 1:slabs
        from_left=sequence===:alternating && iseven(j) ||
                  sequence===:reverse && isodd(j)
        bulk=from_left ? context.bulk_left_kernel : context.bulk_kernel
        kernel=j==1 ? context.incoming_kernel : j==slabs ? context.right_kernel : bulk
        input=collect(axes(A,1))
        output=length(input).+(1:m)
        next=compact_contract(kernel,input,output,A,Matrix{ComplexF64}(I,size(A)...))
        margin=1-opnorm(next.A)
        push!(margins,margin)
        if margin<=0
            println("SPECTATOR MEMORY VACUUM FAILURE ",(;slabs,sequence,j,margins))
            return
        end
        newframe=memory_tangent_frame(next.A,tensor)
        M=(newframe.metric*next.source)/frame.metric
        push!(transforms,M)
        push!(frames,newframe)
        push!(blocks,(;B=newframe.spectator'*M*frame.tensor,
                       D=newframe.spectator'*M*frame.spectator,
                       L=newframe.tensor'*M*frame.spectator))
        composed=M*composed
        A=next.A
        frame=newframe
    end
    if slabs==2
        defect=norm(composed'*composed-reference.gram)/norm(reference.gram)
        @assert defect<1e-7 defect
        println("SPECTATOR MEMORY GRAM CHECK ",defect)
    end
    if !isnothing(direct)
        comparison=memory_direct_check(context,direct,A,frame.metric\composed)
        println("SPECTATOR MEMORY DIRECT ",(;slabs,sequence,total_steps=direct.tag.steps,comparison))
        @assert comparison.gram<1e-6 comparison
    end
    n=size(first(blocks).B,1)
    identity_basis=Matrix{ComplexF64}(I,n,n)
    all_kept=fill(identity_basis,slabs-1)
    baselines=[memory_response(blocks,all_kept;start=j) for j in 1:slabs-1]
    baseline_transfer=memory_transfer(transforms,frames,all_kept)
    # Build the candidate from only the sources and readouts adjacent to a cut.
    local_bases=[svd(hcat(blocks[j].B,blocks[j+1].L')).U for j in 1:slabs-1]
    # Build an alternative using only the present and the three earlier cuts.
    # The basis at cut j never accesses the next slab or the final readout.
    causal_bases=[svd(memory_reach(blocks,j,max(1,j-3));full=true).U for j in 1:slabs-1]
    scale=opnorm(reduce((earlier,later)->later*earlier,transforms))
    for scheme in (:adjacent,:causal,:recursive), modes in (4,6,8)
        kept=if scheme===:recursive
            memory_recursive_bases(blocks,modes)
        else
            bases=scheme===:adjacent ? local_bases : causal_bases
            [V[:,1:modes] for V in bases]
        end
        trials=[memory_response(blocks,kept;start=j) for j in 1:slabs-1]
        errors=[[opnorm(a-b) for (a,b) in zip(base.returns,trial.returns)]
                 for (base,trial) in zip(baselines,trials)]
        returned=opnorm.(first(baselines).returns)
        tensor_error=opnorm(memory_transfer(transforms,frames,kept)-baseline_transfer)
        println("SPECTATOR MEMORY ",(;slabs,sequence,scheme,modes,margins,scale,returned,
            error=first(errors),worst_error=maximum(maximum,errors),tensor_error,
            discarded=first(trials).discarded))
    end
    if slabs>=6
        cut=div(slabs,2)
        println("SPECTATOR MEMORY HANKEL ",(;slabs,sequence,cut,memory_hankel(blocks,cut)...))
    end
    flush(stdout)
    nothing
end

if abspath(PROGRAM_FILE)==@__FILE__
    BLAS.set_num_threads(2)
    @assert 2<=length(ARGS)<=4 "Expected LEFT [RIGHT] FULL [DIRECT_MIXED]"
    left=deserialize(first(ARGS))
    right=length(ARGS)>=3 ? deserialize(ARGS[2]) : left
    full=deserialize(ARGS[min(length(ARGS),3)])
    direct=length(ARGS)==4 ? deserialize(ARGS[4]) : nothing
    if !isnothing(direct)
        @assert all(getproperty(direct.tag,key)==getproperty(full.tag,key) for key in (:n,:cells,:J,:probe))
        @assert direct.tag.steps==2*(left.tag.steps+right.tag.steps)
    end
    horizons=parse.(Int,split(get(ENV,"SPINFOAM_MEMORY_SLABS","2,4,8,12"),','))
    function check(context,reference,scan)
        for slabs in horizons
            audit_spectator_memory(context,reference,scan;slabs)
            if slabs>2 && left.tag.steps!=right.tag.steps
                comparison=slabs==4 ? direct : nothing
                for sequence in (:alternating,:reverse)
                    audit_spectator_memory(context,reference,scan;slabs,sequence,direct=comparison)
                end
            end
        end
    end
    audit_reduced_sectors(left,right,full;windows=(1/16,),occupation_audit=check)
end
