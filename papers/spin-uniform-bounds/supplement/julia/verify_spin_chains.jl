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
    best = fill(typemax(Int),4)
    for mask in 1:511
        active = links[findall(i->isodd(mask>>(i-1)),1:9)]
        deg = [count(e -> i in e,active) for i in 1:5]
        y = count(e -> e[1]>2, active)
        x = length(active)-y
        paid = 5length(active) + count(>(0),deg) - 2count(==(4),deg)
        margin = paid - 5x - 4y
        push!(margins,margin)
        if 1 ∉ deg
            # A central node meets at least one seam exactly when some
            # active edge joins it to node 1 or 2.
            pairs = count(k -> deg[k]==2 && any(e -> e[1]<=2 && e[2]==k, active),3:5)
            best[y+1] = min(best[y+1],2margin + 5pairs)
        end
        @test margin >= 2
        if y==0 && deg[1]>=2 && deg[2]>=1 && any(==(2),deg[3:5])
            @test margin >= 4
        end
    end
    @test minimum(margins)==2

    @test best == [18,10,10,4]
    @test last(margins)-3 < 0  # uniform valence four loses the local margin
end

# Count allowed pairs by parity and the polygon inequality without
# constructing a basis or an intermediate angular momentum.
function paircount(u,v,i,j)
    hits = 0
    for x in (2^u-1):(2^(u+1)-2), z in (2^v-1):(2^(v+1)-2)
        total = x+z+i+j
        hits += iseven(total) && 2max(x,z,i,j)<=total
    end
    hits
end
@testset "Conditional pair savings" begin
    for i in 0:62, j in 0:i, u in 0:5, v in 0:u
        scales = sort([u,v,ndigits(i+1;base=2)-1,ndigits(j+1;base=2)-1],rev=true)
        a,b,c,d = scales
        b>c && u>=b || continue
        @test paircount(u,v,i,j)*2^(b-c) <= 9*2^(u+v)
    end
    @test paircount(0,0,31,31)==1 && 2^5>9
end

# Construct an icosahedron from two pentagonal caps and a zigzag strip.
function sphere_faces()
    faces = NTuple{3,Int}[]
    for i in 1:5
        j = mod1(i+1,5)
        append!(faces,[(11,i,j),(12,i+5,j+5),(i,j,i+5),(j,i+5,j+5)])
    end
    faces
end
@testset "Minimum mixed cut on the icosahedron" begin
    fs = sphere_faces()
    @test all(v -> count(f -> v in f,fs)==5,1:12)
    # A global bit flip leaves the mixed faces unchanged.
    counts = Int[]
    for bits in 1:(2^11-1)
        mixed = count(f -> 0<count(v -> isodd(bits>>(v-1)),f)<3,fs)
        push!(counts,mixed)
        @test mixed>=5
    end
    @test minimum(counts)==5
end
