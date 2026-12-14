using Test

# Start with edge 01 joined to the suspension of the triangle cycle 234
# with poles 5,6. Grow by filling the star of a new internal edge.
simplex(xs...)=Tuple(sort(collect(xs)))
facets(s)=Tuple[Tuple(x for x in s if x!=v) for v in s]
function incidence(cells)
    counts=Dict{Tuple,Int}()
    for c in cells, t in facets(c)
        counts[t]=get(counts,t,0)+1
    end
    counts
end
function seed()
    [simplex(0,1,i,2+mod(i-1,3),p) for i=2:4 for p in (5,6)]
end
function grow!(cells,e,f,new)
    common=simplex(e...,f...)
    stars=filter(c->all(in(c),common),cells)
    @test length(stars)==2
    poles=[only(setdiff(c,common)) for c in stars]
    @test all(c->!in(new,c),cells)
    # The base is the entire boundary star of f, four tetrahedra.
    base=[simplex(f...,i,j) for i in e for j in poles]
    old=incidence(cells)
    @test Set(base)==Set(t for (t,n) in old if n==1 && all(in(t),f))
    append!(cells,[simplex(t...,new) for t in base])
    return (new,e[1])
end

function audit(cells,centers)
    m=length(centers)
    counts=incidence(cells)
    @test length(unique(cells))==length(cells)==4m+2
    @test all(n in (1,2) for n in values(counts))
    boundary=[t for (t,n) in counts if n==1]
    internal=[t for (t,n) in counts if n==2]
    @test all(==(2),values(incidence(boundary)))
    triangles=setdiff(keys(incidence(internal)),keys(incidence(boundary)))
    @test length(triangles)==5m
    @test length(internal)==8m+1
    # Dual K5 nodes are the omitted simplex vertices. Fast faces opposite
    # the root must form a matching on the four moving nodes.
    for cell in cells
        active=filter(e->all(in(cell),e),centers)
        @test length(active) in (1,2)
        @test length(unique(collect(Iterators.flatten(active))))==2length(active)
        root=first(setdiff(cell,collect(Iterators.flatten(active))))
        fast=[setdiff(cell,t) for t in triangles if all(in(cell),t)]
        @test length(fast)==3length(active)
        moving=filter(e->root ∉ e,fast)
        @test length(moving)==length(active)
        @test length(unique(collect(Iterators.flatten(moving))))==2length(active)
        for edge in moving, v in edge
            @test any(e->root in e && v in e,fast)
        end
    end
    group(t)=only(findall(e->all(in(t),e),centers))
    @test [count(t->group(t)==i,triangles) for i=1:m]==fill(5,m)
    # Reconstruct bounded-difference components using only two-active tetrahedra.
    groups=Dict(t=>Set([t]) for t in triangles)
    edges=Vector{Int}[]
    for tet in internal
        ts=intersect(facets(tet),triangles)
        ids=sort(group.(ts))
        if length(ts)==2
            @test ids[1]==ids[2]
            joined=union(groups[ts[1]],groups[ts[2]])
            for t in joined
                groups[t]=joined
            end
        else
            @test length(ts)==4 && ids==[ids[1],ids[1],ids[1]+1,ids[1]+1]
        end
        push!(edges,unique(ids))
    end
    @test all(length(g)==5 for g in values(groups))
    for bits=1:(1<<m)-1
        chosen=[i for i=1:m if !iszero(bits & (1<<(i-1)))]
        incident=count(e->!isdisjoint(e,chosen),edges)
        adjacent=count(i->i+1 in chosen,chosen)
        @test incident==9length(chosen)-adjacent
        @test 6incident-30length(chosen)>=18length(chosen)+6
    end
end

@testset "chains of coupled internal edges" begin
    cells=seed()
    centers=[(0,1)]
    nextedge=(2,3)
    for m in 1:8
        audit(cells,centers)
        if m<8
            push!(centers,nextedge)
            nextedge=grow!(cells,centers[end-1],centers[end],6+m)
        end
    end
end

# Exponents in units of one fifth. Count shared cells from their maxima
# directly, then compare with the independent level-set computation.
@testset "Dyadic cuts on coupled chains" begin
    for m in 1:5, k in Iterators.product(ntuple(_ -> 0:3, m)...)
        individual = sum((9 - (i>1) - (i<m))*k[i] for i in 1:m)
        shared = sum((max(k[i],k[i+1]) for i in 1:m-1); init=0)
        direct = 6*(individual + shared) - 30sum(k)
        levels = 0
        for h in 1:maximum(k)
            active = findall(>=(h),collect(k))
            adj = count(i -> i+1 in active, active)
            levels += 24length(active) - 6adj
        end
        @test direct == levels
        @test direct >= 24maximum(k)
        @test direct >= 18sum(k) + 6maximum(k)
    end
end

# Each K5 edge is indexed by the two tetrahedra it connects.
@testset "Bridge masks and forced propagation" begin
    links = [(i,j) for i in 1:4 for j in i+1:5 if (i,j)!=(1,2)]
    margins = Int[]
    for mask in 1:511
        active = links[findall(i->isodd(mask>>(i-1)),1:9)]
        deg = [count(e -> i in e,active) for i in 1:5]
        y = count(e -> e[1]>2, active)
        x = length(active)-y
        paid = 5length(active) + count(>(0),deg) - 2count(==(4),deg)
        margin = paid - 5x - 4y
        push!(margins,margin)
        @test margin >= 2
        if y==0 && deg[1]>=2 && deg[2]>=1 && any(==(2),deg[3:5])
            @test margin >= 4
        end
    end
    @test minimum(margins)==2
    # A six-seam, three-connector face would have negative margin
    # if every connecting label were charged at valence four.
    @test last(margins)-3 < 0
    # Enumerate link triangles on a bipyramid to test distinct neighbours.
    # Its poles have valence five. Only the seam-only argument uses this mesh.
    mesh = [(p,i,mod1(i+1,5)) for i in 1:5 for p in (6,7)]
    incident(e) = findall(t -> all(in(t),e),mesh)
    for i in 1:7, j in i+1:7
        pair = incident((i,j))
        isempty(pair) && continue
        @test length(pair)==2
        for f in pair
            k = only(setdiff(mesh[f],(i,j)))
            for other in ((i,k),(j,k))
                @test length(union(pair,incident(other))) == 3
            end
        end
    end
end
