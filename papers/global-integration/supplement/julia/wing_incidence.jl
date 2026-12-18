# Common incidence generator for R1391 and the longer wings in R1394.
module WingIncidence
export facets, facet, generate
facets(c)=[Tuple(setdiff(c,x)) for x in c]
facet(args...)=Tuple(sort(collect(args)))
function generate(t; layers=4)
    @assert t>=1 && layers>=3
    cores=[(k,k+1,k+2) for k=1:t]
    rims=[Tuple(t+2+3*(i-1).+(1:3)) for i=1:t]
    fresh=4t+2
    cells=NTuple{5,Int}[]
    central=NTuple{5,Int}[]
    stars=Dict{NTuple{2,Int},Vector{NTuple{3,Int}}}()
    for (c,r) in zip(cores,rims),ij in facets(r)
        push!(central,facet(c...,ij...))
    end
    append!(cells,central)
    for e in unique(reduce(vcat,facets.(cores)))
        cs=findall(c->issubset(e,c),cores)
        @assert 1<=length(cs)<=2
        source=rims[first(cs)]
        tris=NTuple{3,Int}[]
        for k=1:layers
            if k==layers && length(cs)==2
                dest=rims[last(cs)]
            else
                dest=Tuple(fresh.+(1:3))
                fresh+=3
            end
            for i=1:3
                a,b=minmax(i,mod1(i+1,3))
                push!(tris,facet(source[a],source[b],dest[b]),facet(source[a],dest[a],dest[b]))
            end
            source=dest
        end
        if length(cs)==1
            fresh+=1
            append!(tris,[facet(i,j,fresh) for (i,j) in facets(source)])
        end
        # Two local subdivisions in the second annular layer.
        for r in (7,length(tris)+1)
            w=tris[r]
            deleteat!(tris,r)
            fresh+=1
            append!(tris,[facet(i,j,fresh) for (i,j) in facets(w)])
        end
        stars[e]=tris
        append!(cells,[facet(e...,f...) for f in tris])
    end
    cores,rims,cells,central,stars,fresh
end
end