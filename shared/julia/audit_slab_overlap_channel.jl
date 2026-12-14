include("audit_slab_overlap_boundary_witness.jl")

function pc_channel_rank(A;rtol=1e-10)
    isempty(A) && return 0
    s=svdvals(A)
    count(>(rtol*first(s)),s)
end

function pc_channel_coarse_seam(P,n,J,S,lib,left,right)
    a,b=([c for c in P.base if apex in c] for apex in (9,10))
    @assert length(a)+length(b)==length(P.base)
    seam=sort!(collect(intersect(Set(Iterators.flatten(pc24_facets.(a))),
        Set(Iterators.flatten(pc24_facets.(b))))))
    bulk=sort!(collect(pc24_inventory(P.base).bulk))
    aout,bout=P.boundary[left],P.boundary[right]
    A=Array{ComplexF64,2}[]
    B=Array{ComplexF64,2}[]
    capacity=0
    for labels in Iterators.product(fill(0:J,length(bulk))...)
        spins=merge(n,Dict(zip(bulk,labels)))
        d=prod(t->pcop_channel_dim(t,spins),seam;init=1)
        capacity+=d
        d==0 && continue
        x=pcop_hist(a,spins,[aout;seam],lib,(S,))
        y=pcop_hist(b,spins,[seam;bout],lib,(S,))
        x===nothing && continue
        y===nothing && continue
        weight=prod(i->i+1,labels)
        push!(A,weight*reshape(only(x),:,d))
        push!(B,reshape(only(y),d,:))
    end
    L=hcat(A...)
    R=vcat(B...)
    (;L,R,capacity,seam)
end


function pc_channel_geometric_span(D,ids,n)
    t=D.P.boundary[ids]
    local_rays=pc_witness_shape(t,D.q,n)
    perpendicular(u)=ComplexF64[-conj(u[2]),conj(u[1])]
    assemble(rays)=conj(reduce(kron,reverse(rays)))
    columns=[assemble(local_rays)]
    for i in eachindex(t)
        varied=copy(local_rays)
        varied[i]=perpendicular(varied[i])
        push!(columns,assemble(varied))
    end
    V=hcat(columns...)
    @assert norm(V'*V-I)<1e-12
    V
end

function pc_channel_factor(C,F;rtol=1e-10)
    E=svd(C;full=true)
    r=count(>(rtol*first(E.S)),E.S)
    Q=E.V[:,1:r]
    Z=E.V[:,r+1:end]
    W=F*Z
    spectrum=svdvals(W)
    target_singular=svdvals(F)
    target_norm=first(target_singular)
    target_rank=count(>(rtol*target_norm),target_singular)
    residual_rank=count(>(rtol*target_norm),spectrum)
    K=(F*Q)*Diagonal(inv.(E.S[1:r]))*E.U[:,1:r]'
    supported=svdvals(K)[1:r]
    @assert abs(norm(K*C-F)-norm(W))<1e-8*norm(F)
    probability_floor=(last(supported)/first(supported))^2
    invisible_norm=isempty(spectrum) ? 0. : first(spectrum)/target_norm
    stable=all(count(>(tol*first(E.S)),E.S)==r for tol in (1e-8,1e-12))
    (;r,stable,target_rank,residual_rank,invisible_norm,target_floor=last(target_singular)/first(target_singular),
        invisible_frobenius=norm(W)/norm(F),probability_floor,peak=first(supported),
        coarse_extreme=Q[:,1],dark=isempty(Z) ? nothing : Z*svd(W).V[:,1])
end

function pc_channel_collision(C,F,result)
    result.dark===nothing && return nothing
    bright=result.coarse_extreme
    dark=result.dark
    V=hcat(bright+dark,bright-dark)/sqrt(2)
    a,b=pc_witness_effect(C,V),pc_witness_effect(F,V)
    coarse_equal=norm(a.X[:,1]*a.X[:,1]'-a.X[:,2]*a.X[:,2]')/sqrt(2)
    (;coarse_equal,refined_trace=b.trace,coarse_strength=a.p,refined_strength=b.p)
end

function pc_channel_shape_jacobian(D,ids,n,V)
    t=D.P.boundary[ids]
    reference=pc_witness_shape(t,D.q,n)
    function wave(q)
        rays=pc_phase_ref.(reference,pc_witness_shape(t,q,n))
        conj(reduce(kron,reverse(rays)))
    end
    h=big"0.00001"
    J=map(D.Ee) do edge
        plus,minus=copy(D.q),copy(D.q)
        plus[edge]*=1+h
        minus[edge]*=1-h
        (wave(plus)-wave(minus))/Float64(2h)
    end |> stack
    full=V[:,2:end]'*J
    residual=norm(J-V*(V'*J))/norm(J)
    rank=pc_channel_rank(full;rtol=1e-6)
    @assert residual<1e-6
    (;rank,residual,relative_floor=minimum(svdvals(full))/opnorm(full))
end

function pc_channel_dephased_register(C,F,auxiliary)
    retained=[C;auxiliary]
    b=retained\vcat(svd(C).U[:,1],zeros(ComplexF64,size(auxiliary,1)))
    d=retained\vcat(zeros(ComplexF64,size(C,1)),svd(auxiliary).U[:,1])
    b=pc_unit(b)
    d=pc_unit(d)
    overlap=dot(b,d)
    d*=iszero(overlap) ? 1 : im*conj(overlap)/abs(overlap)
    @assert max(norm(C*d),norm(auxiliary*b))<1e-11
    V=hcat(b+d,b-d)/sqrt(2)
    @assert maximum(abs.(vec(sum(abs2,V;dims=1)).-1))<1e-11
    Y=retained*V
    a,h=Y[1:size(C,1),:],Y[size(C,1)+1:end,:]
    dephased=norm(a[:,1]*a[:,1]'-a[:,2]*a[:,2]')+norm(h[:,1]*h[:,1]'-h[:,2]*h[:,2]')
    result=pc_witness_effect(F,V)
    @assert dephased<1e-11
    (;dephased,refined_trace=result.trace)
end

function pc_channel_retain(C,M,F)
    cut=svd(C;full=true)
    r=count(>(1e-10*first(cut.S)),cut.S)
    invisible=cut.V[:,r+1:end]
    record=M*invisible
    E=svd(record)
    useful=count(>(1e-10*opnorm(M)),E.S)
    for k in unique([0,min(1,useful),min(2,useful),min(4,useful),useful])
        # Keep amplitudes chosen exclusively by the intermediate tensor.
        auxiliary=E.U[:,1:k]'*M
        retained=[C;auxiliary]
        result=pc_channel_factor(retained,F)
        println("CHANNEL LEARNED REGISTER ",(;k,useful,result.r,result.residual_rank,
            result.invisible_norm,result.invisible_frobenius,result.probability_floor))
        if k>0 && r+k==size(C,2) && result.r==size(C,2)
            println("CHANNEL DEPHASED REGISTER ",pc_channel_dephased_register(C,F,auxiliary))
        end
    end
end

function pc_channel_cross_geometry(C,M,F,D,n,right,source_span,sibling)
    other=pc_packet_reference(sibling ? pc24_rational_embedding() : pc_packet_geometry())
    cells=unique(vcat(D.P.base,D.P.F.cells,D.P.S.cells))
    orientation(q,c)=sign(det(q.X[:,collect(c[2:5])].-q.X[:,c[1]]))
    @assert all(c->orientation(D.K,c)==orientation(other.K,c),cells)
    held_span=pc_channel_geometric_span(other,right,n)
    source=svd(C*source_span;full=true)
    cap=pc_channel_rank(C*source_span)
    missing=source_span*source.V[:,cap+1:end]
    record=svd(M*missing).U
    train=record'*M
    retained=[C;train]
    target=F*held_span
    held=pc_channel_factor(retained*held_span,target)
    decoder=(F*source_span)*pinv(retained*source_span)
    prediction=decoder*retained*held_span
    gain=dot(prediction,target)/sum(abs2,prediction)
    frozen=norm(prediction-target)/norm(target)
    projective=norm(gain*prediction-target)/norm(target)
    println("CHANNEL HELD GEOMETRY ",(;register=size(train,1),held.r,held.residual_rank,
        held.probability_floor,frozen,projective))
    joint=svd(hcat(source_span,held_span))
    dimension=count(>(1e-10*first(joint.S)),joint.S)
    together=joint.U[:,1:dimension]
    shared=pc_channel_factor([C;train]*together,F*together)
    println("CHANNEL JOINT GEOMETRY ",(;dimension,shared.r,shared.residual_rank))
    pc_channel_retain(C*together,M*together,F*together)
end

function pc_channel_audit(J,S;sibling=false,wide=false,variant=:uniform,cross=false)
    BLAS.set_num_threads(2)
    setprecision(BigFloat,320)
    D=pc_packet_reference(sibling ? pc_packet_geometry() : pc24_rational_embedding())
    (;P)=D
    n=pcop_uniform(P,variant)
    left=findall(t->9 in t,P.boundary)
    right=setdiff(1:length(P.boundary),left)
    nodes,radius=wide ? (100,16.) : (76,13.)
    lib=pcop_library(S;N=nodes,R=radius,X=Float64.(D.K.X))
    matrices=map((P.base,P.F.cells,P.S.cells)) do cells
        pc_witness_operator(pcop_exact(cells,P.boundary,n,lib,J,S).M,left,right)
    end
    C,M,F=map(A->A/norm(A),matrices)
    orientation=[map(c->sign(det(D.K.X[:,collect(c[2:5])].-D.K.X[:,c[1]])),cells)
        for cells in (P.base,P.F.cells,P.S.cells)]
    (;L,R,capacity,seam)=pc_channel_coarse_seam(P,n,J,S,lib,left,right)
    closure=norm(L*R-first(matrices))/norm(first(matrices))
    @assert closure<1e-12
    @assert pc_channel_rank(C)<=pc_channel_rank(R)<=capacity
    println("CHANNEL SETUP ",(;J,S,sibling,variant,nodes,radius,orientation,capacity,closure,seam,
        seam_rank=pc_channel_rank(R)))
    flush(stdout)
    pair=pc_witness_bank(D,right,n).V
    tangent=pc_channel_geometric_span(D,right,n)
    @assert norm(pair-tangent*(tangent'*pair))<1e-6
    println("CHANNEL GEOMETRIC JACOBIAN ",pc_channel_shape_jacobian(D,right,n,tangent))
    ambient=Matrix{ComplexF64}(I,size(C,2),size(C,2))
    for (space,V) in ((:pair,pair),(:shape_tangent,tangent),(:all,ambient))
        c,m,f=C*V,M*V,F*V
        cm=pc_channel_factor(c,m)
        mf=pc_channel_factor(m,f)
        cf=pc_channel_factor(c,f)
        retained=vcat(c,m)
        register=pc_channel_factor(retained,f)
        if all(x->x.residual_rank==0,(cm,mf,cf))
            relative_best=(cf.peak/(cm.peak*mf.peak))^2
            @assert relative_best<=1+1e-9
            println("CHANNEL SERIAL SUCCESS ",(;space,relative_best))
        end
        for (route,a,b,result) in ((:CM,c,m,cm),(:MF,m,f,mf),(:CF,c,f,cf),
                (:CM_register,retained,f,register))
            collision=pc_channel_collision(a,b,result)
            println("CHANNEL FACTORIZATION ",(;space,route,result.stable,result.r,result.target_rank,
                result.residual_rank,result.invisible_norm,result.invisible_frobenius,result.probability_floor,result.target_floor,
                collision))
        end
        if space!=:pair
            println("CHANNEL REGISTER SPACE ",space)
            pc_channel_retain(c,m,f)
            complete_seam=pc_channel_factor(R*V,f)
            println("CHANNEL EXACT COARSE SEAM ",(;space,complete_seam.r,
                complete_seam.residual_rank,complete_seam.invisible_frobenius))
        end
        flush(stdout)
    end
    cross && pc_channel_cross_geometry(C,M,F,D,n,right,tangent,sibling)
end

if abspath(PROGRAM_FILE)==@__FILE__
    pc_channel_audit(parse.(Int,ARGS[1:2])...;sibling="sibling-geometry" in ARGS,
        wide="wide-radial" in ARGS,variant="asymmetric" in ARGS ? :asymmetric : :uniform,
        cross="cross-geometry" in ARGS)
end