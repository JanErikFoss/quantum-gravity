isdefined(@__MODULE__, :pc24_inventory) || include("spinfoam_slab_pachner24.jl")
isdefined(@__MODULE__, :pc33_path) || include("spinfoam_slab_overlap_moves.jl")
isdefined(@__MODULE__, :pc_packet_parity_table) || include("spinfoam_overlap_spin_stencil.jl")

function pc_parity_boundary(D)
    table=pc_packet_parity_table(D)
    pivots=Dict{Int,Tuple{Int,Int}}()
    basis=Int[]
    for (j,syndrome) in enumerate(table.mask)
        label=1<<(j-1)
        while syndrome != 0
            row=trailing_zeros(syndrome)
            if !haskey(pivots,row)
                pivots[row]=(syndrome,label)
                break
            end
            y,x=pivots[row]
            syndrome=xor(syndrome,y)
            label=xor(label,x)
        end
        syndrome==0 && push!(basis,label)
    end
    boundary=[0]
    for b in basis
        append!(boundary,xor.(boundary,b))
    end
    (;table.faces,basis,boundary)
end

function pc_parity_census(cells,faces)
    I=pc24_inventory(cells)
    bulk=sort!(collect(I.bulk))
    interior=sort!([t for (t,count) in I.tets if count==2])
    columns(triangles)=[sum(1<<(i-1) for (i,t) in enumerate(interior) if f in pc24_facets(t);init=0)
        for f in triangles]
    external=columns(faces)
    inner=columns(bulk)
    syndrome(bits,columns)=foldl(xor,(x for (j,x) in enumerate(columns)
        if !iszero(bits & (1<<(j-1))));init=0)
    counts=Dict{Int,Vector{Int}}()
    for k in 0:((1<<length(bulk))-1)
        p=get!(() -> zeros(Int,length(bulk)+1),counts,syndrome(k,inner))
        p[count_ones(k)+1]+=1
    end
    x->counts[syndrome(x,external)]
end

function pc_parity_walsh(x)
    y=copy(x)
    stride=1
    while stride<length(y)
        for i in 1:2stride:length(y),j in i:i+stride-1
            a,b=y[j],y[j+stride]
            y[j],y[j+stride]=a+b,a-b
        end
        stride*=2
    end
    y/length(y)
end

function pc_parity_character_orders(face_character,n)
    order=fill(-1,n)
    word=[Int[] for _ in 1:n]
    order[1]=0
    queue=[0]
    cursor=1
    while cursor<=length(queue)
        mask=queue[cursor]
        for (face,c) in enumerate(face_character)
            next=xor(mask,c)
            order[next+1]>=0 && continue
            order[next+1]=order[mask+1]+1
            word[next+1]=[word[mask+1];face]
            push!(queue,next)
        end
        cursor+=1
    end
    (;order,word)
end

function pc_parity_exact_character(ratios,mask)
    frequency=Dict{Rational{BigInt},Int}()
    for (i,r) in enumerate(ratios)
        sign=isodd(count_ones((i-1)&mask)) ? -1 : 1
        frequency[r]=get(frequency,r,0)+sign
    end
    prod(r^n for (r,n) in frequency if !iszero(n);init=big(1)//big(1))
end

function pc_parity_project(P;label)
    B=pc_parity_boundary((;P,faces=sort!(collect(P.S.new.ext))))
    p=[pc_parity_census(c,B.faces) for c in (P.base,P.F.cells,P.S.cells)]
    face_character=[sum(1<<(i-1) for (i,b) in enumerate(B.basis)
        if !iszero(b & (1<<(j-1)));init=0) for j in eachindex(B.faces)]
    admissible=Set([0;face_character])
    characters=pc_parity_character_orders(face_character,length(B.boundary))
    response=[map(f,B.boundary) for f in p]
    @assert length(B.boundary)==(1<<length(B.basis))
    println("PARITY ACTION SETUP ",(;label,states=length(B.boundary),
        ext_rank=length(admissible),polynomials=map(x->length(unique(x)),response)))
    routes=((:CM,1,2),(:MF,2,3),(:CF,1,3))
    moment(p,k)=sum(c*(n-1)^k for (n,c) in enumerate(p))//sum(p)
    mean(p)=moment(p,1)
    variance(p)=moment(p,2)-mean(p)^2
    coarse_spin=pc_parity_walsh(mean.(first(response)))
    coarse_index=only(findall(!iszero,coarse_spin[2:end]))+1
    coarse_mask=coarse_index-1
    # A shift flipping the coarse parity while preserving the fine counts
    # kills the fine logarithmic coefficient at that character for every z.
    shifts=[1<<(j-1) for j in eachindex(B.basis) if isodd(count_ones(coarse_mask & (1<<(j-1))))]
    shift=findfirst(k->all(i->response[3][i]==response[3][xor(i-1,k)+1],
        eachindex(B.boundary)),shifts)
    println("PARITY ACTION LINEAR CHARACTER ",(;label,faces=B.faces[characters.word[coarse_index]],
        exact_coefficient=shift===nothing ? nothing : -coarse_spin[coarse_index],
        fine_preserving_shift=shift===nothing ? nothing : shifts[shift]))
    for (stage,i,j) in routes
        M=pc_parity_walsh(mean.(response[j])-mean.(response[i]))
        V=pc_parity_walsh(variance.(response[j])-variance.(response[i]))
        absent=[k for k in eachindex(M) if k-1 ∉ admissible]
        println("PARITY ACTION CUMULANT ",(;label,stage,
            nonlocal_first=count(!iszero,M[absent]),
            nonlocal_second=count(!iszero,V[absent]),
            strongest_second=maximum(abs,V[absent])))
    end
    for z in (1,2,4),(stage,i,j) in routes
        value(p)=sum(c*big(z)^(n-1) for (n,c) in enumerate(p))
        ratios=[value(b)//value(a) for (a,b) in zip(response[i],response[j])]
        w=pc_parity_walsh(log.(Float64.(ratios)))
        absent=[i for i in eachindex(w) if i-1 ∉ admissible]
        k=argmax(i->abs(w[i]),absent)
        mask=k-1
        witness=pc_parity_exact_character(ratios,mask)
        @assert isone(witness)==(abs(w[k])<1e-13)
        one_face_null=all(m->isone(pc_parity_exact_character(ratios,m)),face_character)
        used=findall(>(1e-12),abs.(w[2:end])).+1
        order_count=[count(i->characters.order[i]==d,used) for d in 1:maximum(characters.order)]
        faces=B.faces[characters.word[k]]
        centered=norm(w[2:end])
        println("PARITY ACTION RESULT ",(;label,z,stage,relative_residual=iszero(centered) ? 0. :
            norm(w[absent])/centered,strongest=w[k],mask,faces,order_count,
            one_face_null,exact_nontrivial=!isone(witness)))
    end
end

function pc_parity_native_dressing(P,encoded)
    faces=sort!(collect(P.S.new.ext))
    census=map(c->pc_parity_census(c,faces),(P.base,P.F.cells,P.S.cells))
    function read_packet(x)
        low,high,m,f=split(x,":")
        code(text)=sum(1<<(k-1) for (k,n) in enumerate(parse.(Int,split(text,","))) if isodd(n);init=0)
        counts=[map(c->c(bits),census) for bits in (code(low),code(high))]
        (;counts,baseline=[parse(Float64,m),parse(Float64,f)])
    end
    packets=map(read_packet,encoded)
    function odds(packet,theta)
        log_count(h)=log(sum(c*exp(theta*(n-1)) for (n,c) in enumerate(h)))
        l,r=map(x->log_count.(x),packet.counts)
        difference=collect(r).-collect(l)
        packet.baseline-2 .* (difference[2:3].-first(difference))
    end
    candidates=-4.:.001:4.
    theta=argmin(x->norm(odds(first(packets),x)),candidates)
    println("PARITY DRESSING CALIBRATION ",(;theta))
    for (case,packet) in enumerate(packets)
        println("PARITY DRESSING RESULT ",(;case,packet.baseline,dressed=odds(packet,theta),
            counts=packet.counts))
    end
end

if abspath(PROGRAM_FILE)==@__FILE__
    if isempty(ARGS)
        for which in (:v2,:v7)
            pc_parity_project(pc33_path(which);label=which)
        end
    else
        pc_parity_native_dressing(pc33_path(),ARGS)
    end
end