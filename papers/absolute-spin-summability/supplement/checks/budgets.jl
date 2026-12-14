# Exact rate budgets for the fixed-patch companion.

# spinfoam_anisotropic_slack_catalog.jl

const CORNER_SLACK_EDGES=[(a,b) for a in 1:5 for b in a+1:5]

const CORNER_SLACK_TRIPLES=[(a,b,c) for a in 1:5 for b in a+1:5 for c in b+1:5]

"""Integer row for the signed slack (two lights minus the specified heavy side)."""
function corner_slack_row(t,heavy)
    h=minmax(heavy...)
    all(in(t),h) && h[1]!=h[2] || throw(DomainError((t,heavy)))
    [e==h ? -1 : all(in(t),e) ? 1 : 0 for e in CORNER_SLACK_EDGES]
end

"""Greedy maximum-weight independent set in the rational row matroid."""
function corner_slack_weighted_basis(rows,rates)
    length(rows)==length(rates) || throw(DimensionMismatch())
    all(x->0<=x<=1,rates) || throw(DomainError(rates))
    pivots=Dict{Int,Vector{Rational{Int}}}()
    selected=Int[]
    for i in sortperm(rates)
        v=Rational{Int}.(rows[i])
        for p in sort!(collect(keys(pivots)))
            v .-= v[p].*pivots[p]
        end
        p=findfirst(!iszero,v)
        if p!==nothing
            v./=v[p]
            pivots[p]=v
            push!(selected,i)
        end
    end
    saving=sum(i->1-rates[i],selected;init=0)
    (;selected,saving,rank=length(selected))
end

# spinfoam_cut_32_slow_geometry.jl

function cut_32_full_width_audit()
    u,v,s=9//50,6//25,1//2
    cut_32_hybrid_audit((0//1,u,v,s,1//1);lower_pair=u,lower_triangle=v,switch=s)
end

function cut_32_geometry_plan()
    A=[1,2]; B=[3,4,5]; F=[(i,j) for i in A for j in B]
    S=[cut_edges(A);cut_edges(B)]; T=cut_fast_triples(A,B)
    owner=[only(i for i in eachindex(S) if all(in(t),S[i])) for t in T]
    edges=[(i,j,only(k for k in eachindex(T) if all(in(T[k]),union(F[i],F[j]))))
           for i in 1:6 for j in i+1:6 if length(intersect(F[i],F[j]))==1]
    rows=[[only(i for i in eachindex(T) if owner[i]==e && a in T[i]) for e in 2:4] for a in A]
    squares=[begin
        inds=findall(t->!(b in t),T)
        rp=[i for i in inds if owner[i]==1]
        rq=[i for i in inds if owner[i]!=1]
        (l=owner[first(rq)],rp,rq)
    end for b in B]
    (;owner,edges,rows,squares,flip=cut_32_pair_flip(T))
end

"""Direct mixed triangles and marking-wise convex blends for the squares."""
function cut_32_hybrid_audit(levels; lower=first(levels), lower_pair=lower, lower_triangle=lower,
                             balanced=false,switch=nothing)
    !isnothing(switch) && !(switch in levels) && throw(ArgumentError("include the switch in the grid"))
    plan=cut_32_geometry_plan()
    Ugrid=filter(>=(lower_triangle),levels)
    pairgrid=filter(>=(lower_pair),levels)
    trees=Dict(); sp=Dict(); tr=Dict()
    worst=nothing; witness=nothing; checked=0
    for U in Iterators.product(pairgrid,Ugrid,Ugrid,Ugrid)
        u,v,h,e=U
        v<=h==e || continue
        balanced && u!=v && continue
        balanced && v!=h && continue
        local_levels=sort(unique([0//1;U...]))
        for p in Iterators.product((filter(<=(U[i]),local_levels) for i in plan.owner)...)
            cut_flip_representative(p,plan.flip) || continue
            r=[Tuple(p[i] for i in row) for row in plan.rows]
            lattice=get!(trees,p) do
                cut_rate_tree(6,[(a,b,p[j]) for (a,b,j) in plan.edges])
            end
            # Fix the largest and smallest old triangle labels. The
            # remaining high copy has width k^L, not its box k^h.
            numerator=16+5sum(U)+lattice+sum(p)/2-sum(U[j] for j in plan.owner)-2h-v
            sq=sum(begin
                a,b=sort([p[i] for i in s.rp]); c,d=sort([p[i] for i in s.rq]); z=(a,b,c,d)
                get!(sp,(u,U[s.l],z)) do
                    cut_32_hybrid_square(u,U[s.l],z;switch)
                end
            end for s in plan.squares)
            for L in filter(<=(min(v,maximum(r[1]),maximum(r[2]))),local_levels)
                tri=sum(get!(tr,(h,v,L,z)) do
                    minimum(corner_three_slow_spoke_powers(h,v,L,z))
                end for z in r)
                value=numerator+3L/2-sq-tri
                checked+=1
                if isnothing(worst) || value>worst
                    worst=value
                    witness=(;U,p,L,sq,tri)
                end
            end
        end
    end
    (;worst,witness,checked)
end

function cut_32_hybrid_square(u,v,r; switch=nothing)
    q=corner_two_slow_square_powers(u,v,r)
    rates=(u,u,v,v)
    b=(1 .+ min.(1,2 .- rates .- r))./2
    p1=min(r[1],r[2]); p2=min(r[3],r[4])
    f1=(u+p1-1)/2; f2=(v+p2-1)/2
    long_base=4+3//10*sum(b)+(max(r[1],r[2])+max(r[3],r[4]))/2
    # A signed fast spare on the smaller endpoint is a valid (possibly
    # weaker) lower bound. Keeping it signed avoids an extra rate cut.
    short_both=long_base+f1+f2
    short_one=long_base+min(p1/2+f2,p2/2+f1)
    both=(q.split_slow+short_both)/2
    one=(q.diamond_slow+short_one)/2
    if !isnothing(switch)
        if min(u,v)<switch
            both=short_both; one=short_one
        elseif min(u,v)==switch
            both=min(both,short_both); one=min(one,short_one)
        end
    end
    min(q.compact,(q.triple+6+minimum(r)/2)/2,q.split_fast,both,one,
        q.diamond_fast,q.complete)
end

"""Compare conditional daughter bounds with exact compensation for the internal triangle slack."""
function cut_32_slow_geometry(U,P,L; mix=nothing, hybrid=false,switch=nothing)
    A=[1,2]; B=[3,4,5]; S=[cut_edges(A);cut_edges(B)]
    T=cut_fast_triples(A,B)
    tedge(t)=only(e for e in S if all(in(t),e))
    p(t)=P[t]
    row(a)=sort([(U[tedge(t)],p(t),tedge(t)) for t in T if a in t && count(in(B),t)==2])
    v,h,_=sort([U[e] for e in cut_edges(B)])
    old=cut_tube_budget(A,B,U;boost_cycles=true,polar=P,triangle_spares=true,refined_annuli=true,
                        tight_slow_rays=true)
    gains=Rational{Int}[]
    margins=NamedTuple[]
    for a in A
        data=row(a); rates=first.(data); r=getindex.(data,2)
        b=(1 .+ min.(1,2 .- rates .- r))./2
        compact=1+(sum(r)-maximum(r))/2
        base=6//25*sum(b)+(sum(r)-min(maximum(r),1-h))/2
        ordinary=3+h+min(compact,base)
        detail=minimum(corner_three_slow_spoke_powers(h,v,L,r))
        push!(margins,(;kind=:triangle,ordinary,detail))
        push!(gains,isnothing(mix) ? max(0,detail-ordinary) : mix[1]*(detail-ordinary))
    end
    u=U[(1,2)]
    for j in B
        T4=[t for t in T if !(j in t)]
        rp=[p(t) for t in T4 if tedge(t)==(1,2)]
        rq=[p(t) for t in T4 if tedge(t)!=(1,2)]
        l=U[Tuple(setdiff(B,[j]))]
        rates=(u,u,l,l); r=vcat(rp,rq)
        b=(1 .+ min.(1,2 .- rates .- r))./2
        f=max.(0,(rates .+ r .- 1)./2)
        disj=((1,2),(3,4))
        s=sum(min(f[i],f[j]) for (i,j) in disj)
        d=minimum(9//20*min(b[i],b[j])+min(f[i],f[j]) for (i,j) in disj if rates[i]==max(u,l))
        base=min(2+minimum(r)/2,3//10*sum(b)+(maximum(rp)+maximum(rq))/2+s,
                 1+d+(minimum(rp)+minimum(rq))/2)
        ordinary=4+base
        q=corner_two_slow_square_powers(u,l,r)
        detail=minimum(q)
        hybrid && (detail=cut_32_hybrid_square(u,l,r;switch))
        push!(margins,(;kind=:square,ordinary,detail))
        push!(gains,isnothing(mix) ? max(0,detail-ordinary) : mix[2]*(detail-ordinary))
    end
    (;power=old.power-(h-L)-(v-L)/2-sum(gains;init=0//1),old,margins)
end

# spinfoam_cut_41_slow_geometry.jl

function cut_41_balanced_audit(levels; trace=true)
    plan=cut_41_geometry_plan(); worst=nothing; witness=nothing; checked=0
    memo=Dict()
    for h in levels
        h>0 || continue
        for p in Iterators.product(fill((0//1,h),6)...)
            lattice=cut_rate_tree(4,[(a,b,p[i]) for (i,(a,b)) in enumerate(plan.edges)])
            rows=[Tuple(sort([p[i] for i in row])) for row in plan.f]
            maxL=maximum.(rows)
            for L in Iterators.product((unique((0//1,u)) for u in maxL)...)
                outer=sum(get!(memo,(h,L[i],rows[i])) do
                    cut_41_equal_outer(h,L[i],rows[i])
                end for i in 1:4)
                inner=6h+(trace ? minimum(L) : 0)
                value=11+13h+lattice+sum(p)/2+3sum(L)/2-maximum(L)-inner-outer
                checked+=1
                if isnothing(worst) || value>worst
                    worst=value
                    witness=(;h,p,L,inner,outer)
                end
            end
        end
    end
    (;worst,witness,checked)
end

function cut_41_equal_outer(h,L,p)
    # At the common rate the ordering of the two heavy endpoints is
    # immaterial. Keep the weakest choice of the actual light endpoint.
    minimum(minimum(corner_three_slow_spoke_powers(h,h,L,(p[i],p[mod1(i+1,3)],p[mod1(i+2,3)])))
            for i in 1:3)
end

cut_41_full_width_audit()=cut_41_sector_audit(9//100)

function cut_41_geometry_plan()
    B=[2,3,4,5]; E=cut_edges(B)
    faces=[Tuple(filter(!=(i),B)) for i in B]
    f=[[findfirst(==(e),E) for e in cut_edges(t)] for t in faces]
    edges=[(a-1,b-1) for (a,b) in E]
    (;E,faces,f,edges)
end

function cut_41_lattice_plan(faces)
    matrices=Matrix{Int}[]
    for signs in Iterators.product(fill(1:3,4)...)
        M=zeros(Int,10,6)
        for i in 1:6; M[i,i]=1; end
        for i in 1:4, j in 1:3
            M[6+i,faces[i][j]]=j==signs[i] ? 4 : 1
        end
        push!(matrices,M)
    end
    rankcache=fill(Int8(-1),1024,length(matrices))
    (;matrices,rankcache,bases=Dict{NTuple{10,Int},Vector{NTuple{6,Int}}}(),
      costs=Dict())
end

function cut_41_outer(v,h,L,p)
    minimum(corner_three_slow_spoke_powers(h,v,L,p))
end

function cut_41_permutations(E)
    [[findfirst(==(minmax(a[i-1],a[j-1])),E) for (i,j) in E]
     for a in Iterators.product(fill(2:5,4)...) if allunique(a)]
end

function cut_41_rank5(M,mask)
    pivots=zeros(Int,6,6)
    r=0
    for i in 1:10
        isodd(mask>>(i-1)) || continue
        a=collect(@view M[i,:])
        for j in 1:6
            iszero(a[j]) && continue
            if iszero(pivots[j,j])
                mul=(1,3,2,4)[a[j]]
                for k in j:6; pivots[j,k]=mod(mul*a[k],5); end
                r+=1
                break
            end
            b=a[j]
            for k in j:6; a[k]=mod(a[k]-b*pivots[j,k],5); end
        end
    end
    r
end

function cut_41_sector_audit(floor; anchor=1//1)
    0<=floor<=anchor<=1 || throw(DomainError((floor,anchor)))
    plan=cut_41_geometry_plan(); perms=cut_41_permutations(plan.E)
    levels=unique((floor,anchor)); tr=Dict(); trees=Dict()
    lplan=cut_41_lattice_plan(plan.f)
    worst=nothing; witness=nothing; checked=0
    profiles=unique([(U,shape) for m in levels for g in levels for h in levels if m<=g<=h
                     for (U,shape) in (((h,h,h,m,g,g),:star),((m,h,h,h,h,g),:square),
                                       ((m,h,h,h,h,h),:diamond))])
    for (U,shape) in profiles
        rows=[sort(row;by=i->U[i]) for row in plan.f]
        all(U[r[2]]==U[r[3]] for r in rows) || continue
        # Break ties of local light labels by the actual local label order.
        # The helper handles all tied-minimum choices conservatively.
        v=[U[r[1]] for r in rows]; h=[U[r[2]] for r in rows]
        m=minimum(U)
        hs=maximum(U)
        g=shape==:star ? U[5] : shape==:square ? U[6] : hs
        core=shape==:star ? min((15hs+7g+2m)/4,4hs+(3m+g)/2) :
            shape==:square ? min(3hs+3(m+g)/2,4hs+2m) : 4hs+2m
        axis=sort(unique([0//1;U...]))
        stable=[s for s in perms if U==Tuple(U[i] for i in s)]
        for p in Iterators.product((filter(<=(u),axis) for u in U)...)
            all(s->cut_flip_representative(p,s),stable) || continue
            lattice=get!(trees,p) do
                cut_rate_tree(4,[(a,b,p[i]) for (i,(a,b)) in enumerate(plan.edges)])
            end
            maxL=[min(v[i],maximum(p[j] for j in rows[i])) for i in 1:4]
            for L in Iterators.product((filter(<=(z),axis) for z in maxL)...)
                small=sort(collect(L))
                inner=core+(small[1]+small[2])/2
                outer=sum(begin
                    R=Tuple(p[j] for j in rows[i])
                    get!(tr,(v[i],h[i],L[i],R)) do
                        v[i]==h[i] ? cut_41_equal_outer(h[i],L[i],R) : cut_41_outer(v[i],h[i],L[i],R)
                    end
                end for i in 1:4)
                slowcount=cut_41_slow_lattice(U,L,lplan)
                value=11+3sum(U)+slowcount+lattice+sum(p)/2-sum(h)-sum(v)+sum(L)/2-inner-outer
                checked+=1
                if isnothing(worst) || value>worst
                    worst=value
                    witness=(;shape,U,p,L,inner,outer,slowcount)
                end
            end
        end
    end
    (;worst,witness,checked)
end

function cut_41_slow_lattice(U,L,plan)
    get!(plan.costs,(U,L)) do
        w=(U...,L...); order=Tuple(sortperm(collect(w)))
        bases=get!(plan.bases,order) do
            b=NTuple{6,Int}[]
            for (j,M) in enumerate(plan.matrices)
                mask=0; prev=0; selected=Int[]
                for i in order
                    mask|=1<<(i-1)
                    c=plan.rankcache[mask+1,j]
                    if c<0
                        c=cut_41_rank5(M,mask)
                        plan.rankcache[mask+1,j]=c
                    end
                    c>prev && push!(selected,i)
                    prev=c
                    c==6 && break
                end
                push!(b,Tuple(selected))
            end
            unique(b)
        end
        maximum(sum(w[i] for i in b) for b in bases)
    end
end

# spinfoam_cut_tube_rates.jl

cut_32_pair_flip(T)=cut_triple_flip(T,1,2)

cut_axis_power(r)=min(1,2-2r)

# The apex labels are edges of K5. In a daughter omitting i, a wedge
# for edge ab joins the two complementary nodes of the remaining K4.
cut_edges(xs)=[(x,y) for x in xs for y in xs if x<y]

function cut_fast_triples(A,B)
    V=sort([A;B])
    [t for t in Iterators.product(V,V,V) if t[1]<t[2]<t[3] && 0<count(in(A),t)<3]
end

function cut_flip_representative(p,s)
    for i in eachindex(s)
        p[i]==p[s[i]] || return p[i]<p[s[i]]
    end
    true
end

function cut_nested_count(wide,r)
    E=sort!(collect(wide)); n=length(E)
    g=[(n+1,i,r[E[i]]) for i in 1:n]
    for i in 1:n, j in i+1:n
        e,f=E[i],E[j]
        length(intersect(e,f))==1 || continue
        d=Tuple(sort([setdiff(e,f);setdiff(f,e)]))
        d in wide || push!(g,(i,j,r[d]))
    end
    cut_rate_tree(n+1,g)
end

function cut_rate_tree(n,edges; largest=false)
    parent=collect(1:n)
    root(i)=parent[i]==i ? i : root(parent[i])
    cost=0//1
    used=0
    for (u,v,w) in sort(edges;by=last,rev=largest)
        a,b=root(u),root(v)
        a==b && continue
        parent[a]=b
        cost+=w
        used+=1
    end
    used==n-1 || error("expected a connected rate graph")
    cost
end

function cut_triple_flip(T,a,b)
    [findfirst(==(Tuple(sort([i==a ? b : i==b ? a : i for i in t]))),T) for t in T]
end

function cut_tube_budget(A,B,r; boost_cycles=false, polar=nothing, axis_floor=nothing,
                         triangle_spares=false, legwise_axis=false, radial_band_only=false,
                         refined_annuli=false, nested_slow=nothing, nested_bridge=nothing,
                         tight_slow_rays=!isnothing(nested_slow), nested_count=nested_slow,
                         balanced_diamond=false, weighted_diamond=false)
    V=sort([A;B]); length(V)==5 && allunique(V) || throw(ArgumentError("expected a partition of five vertices"))
    F=sort([minmax(a,b) for a in A for b in B]); S=[cut_edges(A);cut_edges(B)]
    s=length(F); rate(e)=r[minmax(e...)]
    diff(e,f)=Tuple([setdiff(e,f);setdiff(f,e)])
    triple(e,f)=Tuple(sort(collect(union(e,f))))
    p(t,u)=isnothing(polar) ? u : polar[t]
    fast_rel=[(i,j,p(triple(F[i],F[j]),rate(diff(F[i],F[j]))))
              for i in 1:s for j in i+1:s if length(intersect(F[i],F[j]))==1]
    labels=cut_rate_tree(s,fast_rel)
    rays=if isnothing(polar)
        sum(max(0,2last(rel)-1) for rel in fast_rel)
    else
        sum(p(t,0)/2-rate(only(e for e in S if all(in(t),e))) for t in cut_fast_triples(A,B))
    end
    slowtriples=[(a,b,c) for T in (A,B) for a in T for b in T for c in T if a<b<c]
    function closure(T)
        l,h=extrema(rate(e) for e in cut_edges(T))
        tight_slow_rays ? h+l/2 : radial_band_only ? h :
            isnothing(polar) ? max(h,h/2+l) : h/2+l
    end
    slowrays=sum(closure,slowtriples;init=0//1)
    wedges=0//1; boostgain=0//1; inner_wall_gain=0//1
    resolved_diamond=weighted_diamond || (balanced_diamond && !isnothing(nested_slow) && !isnothing(nested_bridge) &&
        minimum(rate(e) for e in nested_slow)>nested_bridge)
    dh=resolved_diamond ? minimum(rate(e) for e in nested_slow) : 0//1
    spread=weighted_diamond ? maximum(rate(e) for e in nested_slow)-dh : 0//1
    high_correction=weighted_diamond ? (rate((4,5))<=dh ? 4 : 3)*spread : 0//1
    for i in V
        D=filter(!=(i),V)
        links=[(Tuple(setdiff(D,e)),rate(e)) for e in cut_edges(D) if e in S]
        fastlinks=[Tuple(setdiff(D,e)) for e in F if all(in(D),e)]
        nf=length(fastlinks)
        if nf==0
            if isnothing(nested_slow)
                g=[(findfirst(==(u),D),findfirst(==(v),D),w) for ((u,v),w) in links]
                wedges+=cut_rate_tree(4,g;largest=true)
            else
                m=minimum(rate(e) for e in nested_slow)
                leaf=[rate(e) for e in S if !(e in nested_slow)]
                isstar=length(nested_slow)==3
                wedges+=isstar ? 93//25*m+maximum(leaf) : length(nested_slow)==4 ? 26//5*m : 5m
                if weighted_diamond
                    wedges+=m+high_correction+only(leaf)/2
                elseif !isnothing(nested_bridge) && m>nested_bridge
                    if length(nested_slow)<5
                        wedges+=(sum(leaf)-(isstar ? maximum(leaf) : 0))/2
                    elseif resolved_diamond
                        # Joint all-slow diamond power and quotient slack rank.
                        wedges+=m+only(leaf)/2
                    end
                end
            end
        elseif nf==3
            # The three slow wedges join the unused fourth group to the fast cycle.
            @assert length(links)==3 && length(reduce(intersect,first.(links)))==1
            wedges+=maximum(last,links)
        else
            @assert nf==4
        end
        if boost_cycles && nf>0
            centers=[j for j in D if count(e->j in e,fastlinks)==2]
            @assert length(centers)==nf
            U=[last(only(e for e in links if j in first(e))) for j in centers]
            if isnothing(polar)
                axis=sum(cut_axis_power,U)
                boostgain+=(nf==3 ? 6//25 : 3//10)*axis
            else
                P=[p(Tuple(filter(!=(j),D)),0) for j in centers]
                b=!isnothing(axis_floor) ? fill(axis_floor,nf) :
                    legwise_axis ? cut_axis_power.(U) : min.(1,2 .- U .- P)
                if refined_annuli
                    b=(1 .+ min.(1,2 .- U .- P))./2
                end
                f=refined_annuli ? max.(0,(U .+ P .- 1)./2) : zeros(Int,nf)
                if nf==3
                    boostgain+=if refined_annuli
                        bounded=1+(sum(P)-maximum(P))/2
                        long=6//25*sum(b)+(sum(P)-min(maximum(P),1-maximum(U)))/2
                        if resolved_diamond && all(e->e in nested_slow,(e for e in S if all(in(D),e)))
                            inner_wall_gain+=min(bounded,long+(dh-spread)/2)-min(bounded,long)
                        end
                        min(bounded,long)
                    elseif triangle_spares
                        min(1,6//25*sum(b))+(sum(P)-maximum(P))/2
                    else
                        min(1,6//25*sum(b)+sort(P)[2]/2)
                    end
                else
                    inds=[[findfirst(==(j),centers) for j in e] for (e,_) in links]
                    pairs=[P[ii] for ii in inds]
                    # A slow spare uses the larger polar rate on each pair.
                    # With the same edge rate at both ends, the other end
                    # has the smaller fast-fast spare.
                    spare=sum(minimum(f[ii]) for ii in inds)
                    diamond=if refined_annuli
                        # Either end of the short fast pair can be the root.
                        # Use the mate in the stronger slow pair. The two
                        # possible choices at a tie are both valid. Audit
                        # the weaker trace so the closed cells agree.
                        minimum(9//20*minimum(b[ii])+minimum(f[ii]) for ii in inds
                                if U[first(ii)]==maximum(U))
                    else
                        9//20*minimum(b)
                    end
                    boostgain+=min(2+(refined_annuli ? minimum(P)/2 : 0),
                                   3//10*sum(b)+sum(maximum,pairs)/2+spare,
                                   1+diamond+sum(minimum,pairs)/2)
                end
            end
        end
    end
    slowcount=isnothing(nested_count) ? sum(rate(e) for e in S) :
        sum(rate(e) for e in S if !(e in nested_count))+cut_nested_count(nested_count,r)
    # When h exceeds m, the spectator spare turns on only above the
    # spread d=h-m. Include that interior kink, using its signed affine
    # lower bound (which is harmless even when the kink is beyond m).
    boostgain+=min((dh-spread)/2,inner_wall_gain)
    power=1-s//2+4sum(rate(e) for e in S)+slowcount+labels+rays-slowrays-wedges-boostgain
    (;power,labels,rays,slowrays,wedges,boostgain)
end

# spinfoam_line_rate_atlas.jl

function corner_line_atlas_vertex_scan(H;cut=1//5,decay=corner_line_local_decay)
    0<cut<=H<=1 || throw(DomainError((H,cut)))
    T=CORNER_SLACK_TRIPLES
    R=[corner_slack_row(t,(first(t),last(t))) for t in T]
    N=length(T)
    ids(m)=[i for i in 1:N if !iszero(m&(1<<(i-1)))]
    rank=[corner_slack_weighted_basis(R[ids(m)],zeros(Int,count_ones(m))).rank for m in 0:((1<<N)-1)]
    locs=[findall(t->!(v in t),T) for v in 1:5]
    states=(0//1,cut,H)
    # Cache the 3^4 local budgets, since the daughter bound is symmetric.
    local_decay=Dict(t=>decay([states[i] for i in t];cut)
                    for t in Iterators.product(ntuple(_->1:3,4)...))
    worst=-100//1
    runnerup=worst
    signature=Int[]
    maximizing=0
    for a in Iterators.product(ntuple(_->1:3,N)...)
        m0=sum(a[i]==1 ? (1<<(i-1)) : 0 for i in 1:N)
        m1=sum(a[i]<=2 ? (1<<(i-1)) : 0 for i in 1:N)
        weight=6(1-H)+(H-cut)*rank[m1+1]+cut*rank[m0+1]
        p=30-weight+(1//2)*sum(states[i] for i in a)-
          sum(local_decay[ntuple(j->a[I[j]],4)] for I in locs)
        if p>worst
            runnerup=worst
            worst=p
            signature=collect(a)
            maximizing=1
        elseif p==worst
            maximizing+=1
        else
            runnerup=max(runnerup,p)
        end
    end
    (;worst,runnerup,signature,maximizing,vertices=3^N)
end

function corner_line_local_decay(a;cut=1//5)
    s=sort(collect(a)); h=s[4]; q=sum(s)*(1//4)
    low=59//10-2h
    high=min(6,4+24//25+2h,4+sum(s)*(1//2)+
              min(2-s[3]-s[4],
                  (7//10)*(2-(1//8)*(s[1]+s[2])-(3//8)*(s[3]+s[4])),
                  (19//20)*(2-q)))
    h<cut ? low : h>cut ? high : min(low,high)
end

# spinfoam_line_strong_atlas.jl

function corner_line_fixed_margin()
    m=999//1000
    endpoint=corner_line_atlas_vertex_scan(1//1;decay=corner_line_strong_local_decay)
    endpoint.worst==0 && endpoint.maximizing==1 && endpoint.signature==fill(3,10) ||
        error("expected just the equal-rate endpoint")
    # On any ordered cell outside the upper cube, the weight on the all-one
    # vertex is at most m, since each coordinate of each vertex is nonnegative.
    outside=(1-m)*endpoint.runnerup
    # The lattice weight is <=10, face/gluing and ray weight <=25.
    # Each near-corner local bound is >= its value at the lower corner,
    # allowing h=1 for the decreasing terms in the diamond alternatives.
    inside=35-5min(6+2m,4+24//25+(5//2)*m,
        4+2m+min(3//2,3//2-(99//100)*(1-m)),
        6+m+(m/2-1//4)/4)
    (;outside,inside,worst=max(outside,inside),endpoint)
end

"""Loss-free envelope; moment and tree-packing losses are arbitrarily small."""
function corner_line_strong_local_decay(a;cut=1//5)
    s=sort(collect(a)); h=s[4]; q=sum(s)
    low=59//10-2h
    high=min(6+h,4+24//25+2h+(1//2)*s[1],
             4+(1//2)*q+min(2-(1//2)*h,1+(93//50)*(1-h)),6+(1//4)*q)
    h<cut ? low : h>cut ? high : min(low,high)
end

# spinfoam_positive_fixed_atlas.jl

"""Mask and order-cell endpoints without assuming feasible heavy-side signs."""
function corner_positive_fixed_audit()
    rows=corner_positive_wall_masks()
    tris=rows[end].T
    N=length(tris)
    r=getproperty.(rows,:r)
    locs=NTuple{4,Int}[Tuple(i for i in 1:N if !(v in tris[i])) for v in 1:5]
    # Base-four digit 0 is strict; 1:3 are selected at rates 0, 1/5, 1.
    rates=(0//1,0//1,1//5,1//1)
    localdec=[corner_positive_fixed_daughter([rates[d+1] for d in t if d>0])
                for t in Iterators.product(ntuple(_->0:3,4)...)]
    # Compile the powers into exact integer units once for the million states.
    unit=lcm(10,foldl(lcm,denominator.(localdec)))
    cost=Int.(unit .* localdec)
    ratecost=map(r->Int(unit*r/2),rates)
    state=zeros(Int,N)
    worst=fill(-100unit,N+1)
    runnerup=-100unit
    endpoint_count=0
    for code in 0:4^N-1
        m=0; z=0; b=0; q=0
        for i in 1:N
            d=(code>>(2(i-1)))&3
            state[i]=d
            bit=1<<(i-1)
            m+=Int(d>0)
            d==1 && (z|=bit)
            0<d<=2 && (b|=bit)
            q+=ratecost[d+1]
        end
        g=sum(cost[state[a]+1,state[b]+1,state[c]+1,state[d]+1] for (a,b,c,d) in locs)
        power=35unit-m*(unit÷2)+q-(unit÷5)*(r[z+1]+4r[b+1])-g
        worst[m+1]=max(worst[m+1],power)
        if power==0
            endpoint_count+=1
        else
            runnerup=max(runnerup,power)
        end
    end
    (;worst=worst.//unit,runnerup=runnerup//unit,endpoint_count,endpoints=4^N)
end

"""Daughter lower power conditional on its fixed retained coherent rays."""
function corner_positive_fixed_daughter(s)
    q=sum(s;init=0//1)
    w=length(s)
    w==0 && return 8//1
    w==1 && return 6+24//25+q/2
    w==2 && return min(13//2+q/2,13//2+q/4+1//32)
    w==3 && return 6+(72//25)*(1-maximum(s))+q/2
    w==4 && return corner_line_strong_local_decay(s)
    throw(DomainError(w))
end

# spinfoam_positive_wall_catalog.jl

function corner_positive_wall_masks()
    ed=[(a,b) for a in 1:5 for b in a+1:5]
    tris=[(a,b,c) for a in 1:5 for b in a+1:5 for c in b+1:5]
    # Edge support of each signed slack row, independent of which side is heavy.
    es=[[j for (j,e) in enumerate(ed) if all(in(t),e)] for t in tris]
    N=(1<<length(tris))-1
    # rank[m+1] is the maximum size of a peelable subset of rows in mask m.
    pick=zeros(Int,N+1)
    for m in 1:N
        idx=[j for j in eachindex(tris) if !iszero(m&(1<<(j-1)))]
        for j in idx
            old=pick[(m ⊻ (1<<(j-1)))+1]
            private=any(e->all(i->i==j || !(e in es[i]),idx),es[j])
            pick[m+1]=max(pick[m+1],old+Int(private))
        end
    end
    [begin
        T=[t for (j,t) in enumerate(tris) if !iszero(m&(1<<(j-1)))]
        walls=[count(t->!(v in t),T) for v in 1:5]
        (;mask=m,T,walls,r=pick[m+1])
    end for m in 0:N]
end

# spinfoam_saturated_pair_grid.jl

function corner_saturated_pair_grid_audit(H=39//50;
        mixed_decay=corner_wall_square_mixed,square_floor=r->23//5)
    K=2//5
    K<H<=1 || throw(DomainError(H))
    cuts=unique((0//1,K,H,1//1))
    ranks=corner_wall_square_mask_ranks()
    worst=-100//1; witness=nothing; n=0
    for u in (0//1,K,H),v in (0//1,K,H)
        U=filter(x->x<=u,cuts)
        V=filter(x->x<=v,cuts)
        for (a,b,c,d) in Iterators.product(cuts,cuts,cuts,cuts)
            corner_saturated_square_copies_ok(a,c,u) &&
            corner_saturated_square_copies_ok(b,d,u) &&
            corner_saturated_square_copies_ok(a,b,v) &&
            corner_saturated_square_copies_ok(c,d,v) || continue
            for (p,q,r,s,z,w) in Iterators.product(U,U,V,V,U,V)
                rankcost=corner_wall_square_savings(ranks,(a,b,c,d,p,q,r,s,z,w))
                square=minimum(corner_two_slow_square_powers(u,v,(p,q,r,s)))
                m=min(u,v)
                floor=square_floor((p,q,r,s))
                square=m<K ? floor : m>K ? square : min(floor,square)
                mixed=mixed_decay(u,a,c,p,z)+mixed_decay(u,b,d,q,z)+
                    mixed_decay(v,a,b,r,w)+mixed_decay(v,c,d,s,w)
                power=26+(7//2)*(u+v)+(a+b+c+d)/2-rankcost-mixed-square
                n+=1
                if power>worst
                    worst=power
                    witness=(;u,v,wall=(a,b,c,d),rates=(p,q,r,s,z,w),rankcost,mixed,square)
                end
            end
        end
    end
    (;worst,witness,n)
end

corner_saturated_square_copies_ok(a,b,t)=a==b || max(a,b)<=t

function corner_wall_square_mask_ranks(R=corner_wall_square_rows())
    out=zeros(Int,1<<size(R,1))
    for mask in 1:length(out)-1
        I=[j for j in axes(R,1) if !iszero(mask&(1<<(j-1)))]
        A=Rational{Int}.(R[I,:])
        d=0
        for l in axes(A,2)
            z=findfirst(i->!iszero(A[i,l]),d+1:size(A,1))
            isnothing(z) && continue
            j=d+z
            d+=1
            A[d,:],A[j,:]=A[j,:],A[d,:]
            for i in d+1:size(A,1)
                q=A[i,l]/A[d,l]
                for c in l:size(A,2)
                    A[i,c]-=q*A[d,c]
                end
            end
        end
        out[mask+1]=d
    end
    out
end

"""Mixed daughter at fixed endpoint rates, with no pre-charged lattice gains."""
function corner_wall_square_mixed(t,s1,s2,r1,r2)
    a=99//100; c=93//100
    m,h=minmax(s1,s2)
    q=r1+r2; rr=max(r1,r2); rl=min(r1,r2)
    f=((t+r1-1)/2,(t+r2-1)/2)
    w=(min(1//2,1-(t+r1)/2),min(1//2,1-(t+r2)/2))
    g=((t-r1)/2,(t-r2)/2)
    compact=6+h+rr
    trio=min(6+h/2+q/2,6+(s1+s2)/2+rr)
    split_slow=(9//2+(3//2)*t+(q+h)/2+6+rr/2)/2
    # In the original split bound the mate's slow azimuth and the
    # representative's fast spare angle combine without a preferred r endpoint.
    split=min(split_slow,6+(h+q)/2)
    ds=100//1
    for (i,rB) in ((1,r2),(2,r1))
        at_root=5+t+(rB+s1+s2)/2
        root_visual=5+(rB+s1+s2)/2+(9//10)*(1-m/2)
        at_single=5+t+f[i]+(rB+m)/2
        single_visual=5+(m+rB)/2+(9//10)*(1-h/2)
        ds=min(ds,(at_root+root_visual)/2,
            at_root-a*(2-t-(i==1 ? r1 : r2))+c*(2w[i]+1-(s1+s2)/2),
            (at_single+single_visual)/2)
    end
    df=6+(m+q)/2
    df=min(df,df-a*(1-m)+c*(1-h+min(g[1]+g[2],min(g...)+(1-h)/2)),
        5+t+(s1+s2+rl)/2)
    complete=4+(q+s1+s2)/2+
        (6+2t-q/2-sum(max(0,z) for z in f)-s1-s2)/4+
        (4t+q-4+s1+s2)/16
    min(compact,trio,split,ds,df,complete)
end

"""Four quotient walls and six polar endpoint differences on eight fast labels."""
function corner_wall_square_rows()
    R=zeros(Int,10,8)
    for i in 1:2,j in 1:2
        k=2(i-1)+j
        R[k,k]=R[k,4+i]=R[k,6+j]=1
    end
    for (k,(i,j)) in enumerate(((1,3),(2,4),(1,2),(3,4),(5,6),(7,8)))
        R[4+k,i]=1
        R[4+k,j]=-1
    end
    R
end

function corner_wall_square_savings(ranks,rate)
    ids=sortperm(collect(rate))
    m=0; gain=0//1
    for i in ids
        k=m|(1<<(i-1))
        if ranks[k+1]>ranks[m+1]
            gain+=1-rate[i]
            m=k
        end
    end
    gain
end

# spinfoam_saturated_quotient_endpoint.jl

function corner_endpoint_mixed(s,t,eta)
    m,h=minmax(s,t)
    # Use the previous valid power as a whole, and replace only the
    # relevant markings in the new alternative.
    cluster=min(6+h,6+h/2+eta/2)
    short=corner_one_short_endpoint_power(s,t,eta)
    tree=11//2-(3//16)*(s+t)-max(0,eta-1//2)/2+eta/2
    pair=corner_pair_straight_powers(s,t,eta)
    center=6+m/2-(99//100)*(1-h)+eta/2
    direct=min(center,pair.long,pair.short)
    lower=1//100; upper=3//5
    uses_direct=m>=lower || h>=upper
    inside_direct=m>lower || h>upper
    long=inside_direct ? direct : uses_direct ? min(tree,direct) : tree
    allows_scale=m<=3//20 && h<=13//20 || h<=7//20
    inside_scale=m<3//20 && h<13//20 || h<7//20
    if eta>=9//10 && allows_scale
        alt=corner_slow_link_envelope(s,t,eta)
        long=eta>9//10 && inside_scale ? alt : min(alt,long)
    end
    min(cluster,short,long)
end

"""Short-pair lattice gain induced by the transported fast axial plane."""
function corner_one_short_endpoint_power(s,t,eta)
    m,h=minmax(s,t)
    base=6-(99//100)*(1-m)+h/2+eta/2
    narrowed=451//100+(3//2)*eta+m/2+(49//100)*h
    cut=3//4
    eta<cut ? base : eta>cut ? narrowed : min(base,narrowed)
end

"""All-long fast marking, separated by short/long status of the slow link."""
function corner_slow_link_envelope(s,t,eta)
    q=s+t
    e=max(0,eta-1//2)
    long=11//2-(3//16)*q+(5//4)*eta-e/2
    short=101//50+(399//100)*eta+q/2
    min(long,short)
end

# spinfoam_saturated_quotient_pair_straight.jl

"""Inverse powers for a straight angle at a pair node, with lattice compensation."""
function corner_pair_straight_powers(s,t,eta,a=99//100)
    q=s+t
    # Long slow link: spectral cap at the gauge root, and one cosine pole
    # charged against half the root label's endpoint saving.
    long=5+(2-a)*eta+q/2
    # Short slow link: at a subpolynomial polar slack use no fast azimuth
    # gain, and instead keep half the corresponding lattice saving.
    short=4+(5//2)*eta+q/2
    (;long,short)
end

corner_strict_quotient_slow_power(eta)=13//2+eta/2

# spinfoam_saturated_quotient_short_gain.jl

"""Saturated four-wall daughter with the short-pair equality and narrow radial cap."""
function corner_short_gain_fast(s;complete_third=1//64,strict_third=1//32)
    if length(s)==2
        q=sum(s)
        return min(13//2+q/2,13//2+q/4+strict_third)
    end
    length(s)==4 || return corner_positive_fixed_daughter(s)
    a=sort(s); m=a[1]; h=a[4]; q=sum(a)
    cut=1//20
    low=min(6-2h,59//10-(19//20)*h)
    h<cut && return low
    singleton=6+(24//25)*h+(79//100)*m
    # Two short partners have comparable angle scales. The two long radial
    # lower limits in the all-small triangle sum to 2-q/2.
    diamond=4+q/2+min(2-h/2,3//2+(93//100)*(2-q/2)-(49//100)*(1-a[2]))
    high=min(6+h+a[3],singleton,diamond,6+(1//4+complete_third)*q)
    h==cut ? min(low,high) : high
end

# spinfoam_saturated_quotient_star_gain.jl

corner_star_gain_fast(s)=corner_short_gain_fast(s;complete_third=1//16,strict_third=1//8)

# spinfoam_saturated_quotient_width.jl

function corner_quotient_fast_width(s)
    length(s)==4 && minimum(s)>1//2 || return corner_positive_fixed_daughter(s)
    a=sort(s); m=a[1]; h=a[4]; q=sum(a)
    min(6+h+a[3],4+24//25+2h+m/2,
        4+q/2+min(2-h/2,1+(93//50)*(1-h)+1//2-(99//100)*(1-m)),
        6+q/4+(m/2-1//4)/4)
end

function corner_saturated_mixed_width(s,t)
    m=min(s,t)
    low=min(5,43//8-(s+t)/4)
    m<=3//4 && return low
    min(6,6-(99//100)*(1-m),6+m/2-(491//100)*(1-m))
end

"""Vertex audit for all duplicate-mask types and ordered slack-rate chambers."""
function corner_saturated_quotient_width_audit(H;fast_decay=corner_quotient_fast_width,
        mixed_decay=(x,y,eta)->corner_saturated_mixed_width(x,y),strict_decay=eta->13//2,interior_cuts=(1//5,1//2,3//4),eta_cuts=(),slow_limit=1//2)
    0<=H<=slow_limit || throw(DomainError(H))
    eta_vertices=sort!(unique([0//1,H,(a for a in eta_cuts if 0<a<H)...]))
    cuts=sort!(unique([eta_vertices...,interior_cuts...,1//1]))
    worst=fill(-100//1,8)
    witnesses=Vector{Any}(undef,8)
    for eta in eta_vertices
        pairs=[(x,y) for x in cuts for y in cuts if x==y || max(x,y)<=eta]
        for B in 0:3,T in 0:1
            k=2B+T+1
            # The budget is symmetric under simultaneous permutations of
            # the duplicate faces. Enumerate multisets, not ordered tuples.
            for ids in Iterators.product(ntuple(_->eachindex(pairs),B)...)
                issorted(ids) || continue
                X=map(i->pairs[i],ids)
                for Y in (T==0 ? (nothing,) : cuts)
                    p=corner_saturated_quotient_width_budget(eta,X,Y;fast_decay,mixed_decay,strict_decay,slow_limit).shell
                    if p>worst[k]
                        worst[k]=p
                        witnesses[k]=(;eta,duplicates=X,extra=Y)
                    end
                end
            end
        end
    end
    (;worst,witnesses)
end

function corner_saturated_quotient_width_budget(eta,duplicates,extra;
        fast_decay=corner_quotient_fast_width,mixed_decay=(x,y,eta)->corner_saturated_mixed_width(x,y),strict_decay=eta->13//2,slow_limit=1//2)
    0<=eta<=slow_limit || throw(DomainError(eta))
    B=length(duplicates)
    T=Int(!isnothing(extra))
    left=[x[1] for x in duplicates]
    right=[x[2] for x in duplicates]
    reps=min.(left,right)
    if T==1
        left=[left; extra]; right=[right; extra]; reps=[reps; extra]
    end
    sort!(reps)
    ray=27//2+3eta/2+sum((1-(x+y)/2 for (x,y) in duplicates);init=0//1)+
        (T==1 ? (1-extra)/2 : 0//1)
    lattice=6+4eta-sum((1-s for s in Iterators.take(reps,3));init=0//1)
    face=36+4eta
    daughter=fast_decay(left)+fast_decay(right)+
        (3-B)*strict_decay(eta)+sum((mixed_decay(x,y,eta) for (x,y) in duplicates);init=0//1)
    (;shell=face+lattice-ray-daughter,ray,lattice,face,daughter)
end

# spinfoam_saturated_three_point_full_width.jl

"""Mixed daughter, retaining only short components consistent with axial transport."""
function corner_saturated_mixed_compatible(eta,s,t,r1,r2)
    R=(r1,r2); S=(s,t)
    q=r1+r2; m,h=minmax(s,t); rr=max(r1,r2); rl=min(r1,r2)
    a=99//100; c=93//100
    f=((eta+r1-1)/2,(eta+r2-1)/2)
    w=(1//2-max(0,f[1]),1//2-max(0,f[2]))
    g=((eta-r1)/2,(eta-r2)/2)
    compact=6+h+rr
    # Near-rate equalities below are the closed-cell versions of scale
    # comparability up to bounded factors and arbitrarily small losses.
    trio=100//1; split=100//1; df=100//1
    if s==t
        trio=min(trio,6+s/2+q/2)
        if r1==r2
            split=min(split,(9//2+(3//2)*eta+(q+s)/2+6+rr/2)/2)
        end
        root=6+(s+q)/2
        df=min(df,root,root-a*(1-s)+c*(1-s+sum(g)),5+eta+s+rl/2)
    end
    if m<=rl && r1==r2
        trio=min(trio,6+(s+t)/2+rr)
    end
    if (s<=r1 && t<=r2) || (s<=r2 && t<=r1)
        split=min(split,6+(h+q)/2)
    end
    for i in 1:2,j in 1:2
        S[i]<=R[j] || continue
        z,y=S[i],S[3-i]
        root=6+(y+q)/2
        df=min(df,root,root-a*(1-z)+c*(1-z+g[3-j]+(1-y)/2),
               6+(z+y+R[j])/2,6+(z+q)/2)
    end
    ds=100//1
    if r1==r2
        for (i,rB) in ((1,r2),(2,r1))
            root=5+eta+(rB+s+t)/2
            root_visual=5+(rB+s+t)/2+(9//10)*(1-m/2)
            single=5+eta+f[i]+(rB+m)/2
            single_visual=5+(m+rB)/2+(9//10)*(1-h/2)
            ds=min(ds,(root+root_visual)/2,
                root-a*(2-eta-R[i])+c*(2w[i]+1-(s+t)/2),
                (single+single_visual)/2)
        end
    end
    complete=4+(q+s+t)/2+
        (6+2eta-q/2-sum(max(0,z) for z in f)-s-t)/4+
        (4eta+q-4+s+t)/16
    min(compact,trio,split,df,ds,complete)
end

corner_saturated_pair_fixed_width_audit()=corner_saturated_pair_grid_audit(1//1;
    mixed_decay=corner_saturated_mixed_compatible,square_floor=corner_saturated_square_polar_floor)

function corner_saturated_square_polar_floor(r)
    23//5+(min(r[1],r[2])+min(r[3],r[4]))/2
end

corner_saturated_triple_fixed_width_audit()=corner_saturated_triple_grid_audit(1//1;
    mixed_decay=corner_saturated_mixed_compatible,K=3//20)

# spinfoam_saturated_triple_grid.jl

function corner_saturated_triple_grid_audit(H=47//50;mixed_decay=corner_wall_square_mixed,K=1//4)
    K<H<=1 || throw(DomainError(H))
    cuts=unique((0//1,K,H,1//1))
    internal=(0//1,K,H)
    ranks=corner_wall_square_mask_ranks(corner_wall_triple_rows())
    worst=-100//1; witness=nothing; n=0
    for h in internal,v in filter(x->x<=h,internal),L in filter(x->x<=v,internal)
        V=filter(x->x<=v,internal)
        U=filter(x->x<=h,internal)
        P=filter(r->maximum(r)>=L,collect(Iterators.product(V,U,U)))
        D=Dict(r=>corner_strict_triple_full_decay(h,v,L,r;cut=K) for r in P)
        for (a,b,c) in Iterators.product(cuts,cuts,cuts)
            corner_saturated_square_copies_ok(a,b,v) &&
            corner_saturated_square_copies_ok(a,c,h) &&
            corner_saturated_square_copies_ok(b,c,h) || continue
            for x in P,y in P
                rankcost=corner_wall_square_savings(ranks,(a,b,c,x...,y...))
                mixed=mixed_decay(v,a,b,x[1],y[1])+
                      mixed_decay(h,a,c,x[2],y[2])+
                      mixed_decay(h,b,c,x[3],y[3])
                power=23+3v+6h+3L/2+(a+b+c)/2-rankcost-mixed-D[x]-D[y]
                n+=1
                if power>worst
                    worst=power
                    witness=(;h,v,L,wall=(a,b,c),x,y,rankcost,mixed,triangle=D[x]+D[y])
                end
            end
        end
    end
    (;worst,witness,n)
end

"""Joint fast wall and endpoint rows for the three-copy quotient."""
function corner_wall_triple_rows()
    R=zeros(Int,9,7)
    for i in 1:3
        R[i,i]=R[i,i+3]=R[i,7]=1
    end
    k=3
    for p in 0:1,(i,j) in ((1,2),(1,3),(2,3))
        k+=1
        R[k,3p+i]=1
        R[k,3p+j]=-1
    end
    R
end

# spinfoam_strict_triple_full_width.jl

"""All-slow triangle's deficit rate is bounded by either outer spoke's largest endpoint rate."""
corner_strict_triple_feasible(v,L,x,y)=0<=L<=min(v,maximum(x),maximum(y))

"""Include each coordinate at every allowed breakpoint, not only at its own ceiling."""
function corner_strict_triple_full_audit()
    vertices=NamedTuple[]
    cuts=(0//1,1//4,1//1)
    for h in cuts,v in cuts,L in cuts
        0<=L<=v<=h || continue
        low=filter(z->z<=v,cuts)
        high=filter(z->z<=h,cuts)
        R=collect(Iterators.product(low,high,high))
        for x in R,y in R
            corner_strict_triple_feasible(v,L,x,y) || continue
            p=corner_strict_triple_full_shell(h,v,L,x,y).shell
            push!(vertices,(;h,v,L,x,y,p))
        end
    end
    worst=maximum(t.p for t in vertices)
    (;worst,limiting=filter(t->t.p==worst,vertices),vertices)
end

function corner_strict_triple_full_decay(h,v,L,r;cut=1//4)
    old=corner_strict_triple_triangle_decay(h,v,r).decay
    v<cut && return old
    new=minimum(corner_three_slow_spoke_powers(h,v,L,r))
    v==cut ? min(old,new) : new
end

function corner_strict_triple_full_shell(h,v,L,x,y)
    corner_strict_triple_feasible(v,L,x,y) || throw(DomainError((v,L,x,y)))
    a=corner_strict_triple_full_decay(h,v,L,x)
    b=corner_strict_triple_full_decay(h,v,L,y)
    numerator=1+(5//2)*v+(13//2)*h+(3//2)*L+
        sum(x)+sum(y)-maximum(x)-maximum(y)-sum(max(x[i],y[i]) for i in 1:3)/2
    (;shell=numerator-a-b,numerator,a,b)
end

"""Powers of the complete physical graph with a fast triangle and three slow spokes."""
function corner_three_slow_spoke_powers(h,v,L,r)
    U=(v,h,h)
    f=[(U[i]+r[i]-1)/2 for i in 1:3]
    w=[min(1//2,1-(U[i]+r[i])/2) for i in 1:3]
    g=[(U[i]-r[i])/2 for i in 1:3]
    fD=(v+L-h)/2
    wD=min(h/2,h-(v+L)/2)
    gD=(v-L)/2
    angleD(i,j)=(i==1 || j==1) ? gD : wD
    q=sum(r)
    annuli=3+2v+3h-(q+L)/2-sum(max(0,z) for z in f)-max(0,fD)
    thirds=(sum(2U[i]+r[i]-2 for i in 1:3)+2v+L-2h)/4
    complete=3+h+(q+L)/2+(annuli+thirds)/4

    compact=4+2h+r[1]+max(r[2],r[3])
    slow_singleton=4+2h+(r[1]+max(r[2],r[3])+L)/2
    fast_singleton=100//1; split=100//1; diamond_fast=100//1; diamond_slow=100//1
    for i in 1:3
        j,k=[z for z in 1:3 if z!=i]
        fast_singleton=min(fast_singleton,4+2h+r[i]/2+min(r[j],r[k])+fD)
        split=min(split,4+h+U[i]+min(r[j],r[k])/2+f[i]+L/2)
        for (b,c) in ((j,k),(k,j))
            root=4+U[i]+h+(r[b]+r[c]+L)/2
            diamond_fast=min(diamond_fast,root,
                root-(99//100)*(U[i]-r[i])+(93//100)*(2g[i]+g[c]+angleD(i,c)),
                4+U[c]+h+(r[i]+r[b]+L)/2,
                4+U[i]+U[c]+q/2)
        end
        root=4+h+U[i]+(L+r[j]+r[k])/2
        diamond_slow=min(diamond_slow,root,
            root-(99//100)*(2-U[i]-r[i])+(93//100)*(2w[i]+w[j]+w[k]),
            4+h+U[i]+f[i]+(L+min(r[j],r[k]))/2)
    end
    (;compact,slow_singleton,fast_singleton,split,diamond_fast,diamond_slow,complete)
end

# spinfoam_strict_triple_quotient.jl

"""Fast triangle, with its fourth node attached through three slow spokes."""
function corner_strict_triple_triangle_decay(h,v,r)
    U=(v,h,h)
    w=sum(min(1//2,1-(U[i]+r[i])/2) for i in 1:3)
    direct=4+h+min(r[2],r[3])/2
    small=3+h+(sum(r)-max(r[2],r[3]))/2+(4//3)*w
    (;direct,small,decay=min(direct,small))
end

# spinfoam_two_slow_square_endpoint.jl

corner_two_slow_square_endpoint_audit()=
    corner_two_slow_square_audit(1//1;budget=corner_two_slow_square_endpoint_budget)

"""Use the larger of the two endpoint rates in each mixed daughter."""
function corner_two_slow_square_endpoint_budget(u,v,r)
    decay=corner_two_slow_square_powers(u,v,r)
    numerator=-3+(7//2)*(u+v)+sum(r)-maximum(r)
    (;shell=numerator-minimum(decay),decay,numerator)
end

# spinfoam_two_slow_square_sector.jl

function corner_two_slow_square_audit(H=1//1;budget=corner_two_slow_square_budget)
    vertices=NamedTuple[]
    worst=-100//1; runnerup=-100//1
    for (u,v) in Iterators.product((0//1,H),(0//1,H))
        for r in Iterators.product(unique((0//1,u)),unique((0//1,u)),
                                   unique((0//1,v)),unique((0//1,v)))
            shell=budget(u,v,r).shell
            push!(vertices,(;u,v,r,shell))
            if shell>worst
                runnerup=worst
                worst=shell
            elseif shell<worst
                runnerup=max(runnerup,shell)
            end
        end
    end
    (;worst,runnerup,limiting=filter(t->t.shell==worst,vertices),vertices)
end

"""Shell power after charging each mixed daughter only its own endpoint gain."""
function corner_two_slow_square_budget(u,v,r)
    decay=corner_two_slow_square_powers(u,v,r)
    numerator=-3+(9//2)*(u+v)+sum(r)/2-maximum(r)
    (;shell=numerator-minimum(decay),decay,numerator)
end

"""Weighted geometric powers in the square with two slow links."""
function corner_two_slow_square_powers(u,v,r)
    length(r)==4 || throw(DimensionMismatch("square has four endpoint rates"))
    U=(u,u,v,v)
    all(0<=r[i]<=U[i]<=1 for i in 1:4) || throw(DomainError((u,v,r)))
    q=sum(r)
    f=[(U[i]+r[i]-1)/2 for i in 1:4]
    w=[min(1//2,1-(U[i]+r[i])/2) for i in 1:4]
    g=[(U[i]-r[i])/2 for i in 1:4]
    third=sum((2U[i]+r[i]-2)/4 for i in 1:4)/4
    complete=5+(u+v)/2+(3//8)*q-sum(max(0,z) for z in f)/4+third
    compact=6+max(r[1],r[2])+max(r[3],r[4])
    mate(i)=isodd(i) ? i+1 : i-1
    split_slow=100//1; split_fast=100//1; triple=100//1
    diamond_slow=100//1; diamond_fast=100//1
    for i in 1:4
        b=mate(i)
        others=[j for j in 1:4 if j!=i && j!=b]
        c,d=others
        split_slow=min(split_slow,
            minimum(2+2(u+v)+(r[b]+r[mate(j)])/2+f[j] for j in others))
        split_fast=min(split_fast,6+(q-r[i])/2)
        a=sort(f[[b,c,d]])
        triple=min(triple,4+2U[c]+a[1]+a[2]+r[i]/2)
        at_root=4+2U[i]+(q-r[i])/2
        diamond_slow=min(diamond_slow,at_root,
            at_root-(99//100)*(2-U[i]-r[i])+(93//100)*(2w[i]+g[c]+g[d]),
            minimum(3+U[j]+2U[i]+f[i]+(r[b]+r[mate(j)])/2 for j in others))
        at_root=5+U[i]+(q-r[i])/2
        diamond_fast=min(diamond_fast,at_root,5+U[i]+(q-r[b])/2,
            minimum(6+(q-r[j])/2 for j in others),
            minimum(at_root-(99//100)*(U[i]-r[i])+(93//100)*(2g[i]+g[b]+w[j])
                    for j in others))
    end
    (;compact,split_slow,split_fast,triple,diamond_slow,diamond_fast,complete)
end
