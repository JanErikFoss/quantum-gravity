# Exact enumeration for the two overlapping Pachner paths. Julia 1.12, standard library.
using Test
# A simplex is a bit mask of vertices. A colouring is a separate bit mask of faces.
bits(x) = (1 << k for k in 0:15 if !iszero(x & (1 << k)))
facets(s) = [s ⊻ v for v in bits(s)]
simp(vs...) = sum(1 << v for v in vs)
contained(s,t) = s & t == s

function incidence(cells)
    tets = reduce(vcat, facets.(cells))
    outer = sort([t for t in unique(tets) if count(==(t),tets)==1])
    inner = sort(setdiff(unique(tets),outer))
    triangles(ts) = sort(unique(reduce(vcat,facets.(ts))))
    boundary = triangles(outer)
    bulk = setdiff(triangles(tets),boundary)
    cols(fs,ts) = [sum((1<<(i-1)) for (i,t) in enumerate(ts) if contained(f,t);init=0) for f in fs]
    (;outer,boundary,bulk,ext=cols(boundary,outer),inside=cols(boundary,inner),unknown=cols(bulk,inner))
end

function syndrome(x,columns)
    out=0
    while x != 0
        out ⊻= columns[trailing_zeros(x)+1]
        x &= x-1
    end
    out
end

function nullspace(columns)
    pivots=Dict{Int,Tuple{Int,Int}}()
    span=[0]
    for (i,c) in enumerate(columns)
        row=1<<(i-1)
        while c != 0
            j=trailing_zeros(c)
            if !haskey(pivots,j)
                pivots[j]=(c,row)
                break
            end
            a,b=pivots[j]
            c ⊻= a
            row ⊻= b
        end
        c==0 && append!(span,xor.(span,row))
    end
    span
end

solutions(I,b) = [x for x in 0:((1<<length(I.bulk))-1)
    if syndrome(x,I.unknown)==syndrome(b,I.inside)]
function verify(a,b,T)
    p=1<<9; q=1<<10
    # Make the two stages by bistellar replacement, independent of the partition formula.
    base=[T|v|w for v in (a,b) for w in (p,q)]
    middle=vcat([T|b|w for w in (p,q)],[u|p|q for u in facets(T|a)])
    fine=vcat([t for t in middle if !contained(T,t)],[e|p|q|b for e in facets(T)])
    C,M,F=incidence.((base,middle,fine))
    @test C.outer==M.outer==F.outer
    @test C.boundary==F.boundary && length(C.boundary)==24
    @test C.bulk==[T] && length(F.bulk)==5
    B=nullspace(C.ext)
    @test length(B)==8192
    shift=sum(1<<(i-1) for (i,f) in enumerate(C.boundary) if contained(first(facets(T)),f))
    mask=sum(1<<(i-1) for (i,f) in enumerate(C.boundary) if contained(f,T|b))
    @test count_ones(mask)==3 && syndrome(shift,C.ext)==0
    # Characters are evaluated on a basis of the boundary kernel.
    basis=[B[(1<<k)+1] for k in 0:12]
    charmask(m)=sum(1<<(i-1) for (i,x) in enumerate(basis) if isodd(count_ones(x&m));init=0)
    chars=[charmask(1<<k) for k in 0:23]
    order=fill(99,8192);order[1]=0
    for h in chars
        order=min.(order,1 .+ order[xor.(0:8191,h).+1])
    end
    chi=charmask(mask)
    @test order[chi+1]==3
    # Columns count contributions of log(1+z^5), log(z+z^4), log(z^2+z^3), log z.
    A=zeros(Int,8192,4)
    freq=zeros(Int,2,3)
    for (i,x) in enumerate(B)
        c=only(solutions(C,x)); f=solutions(F,x)
        @assert length(f)==2 && xor(f...)==31
        @assert c==isodd(count_ones(x&mask))
        @assert only(solutions(C,x⊻shift))==1-c && f==solutions(F,x⊻shift)
        k=minimum(count_ones.(f))
        A[i,k+1]=1; A[i,4]=-c
        freq[c+1,k+1]+=1
    end
    @test freq==[256 1280 2560;256 1280 2560]
    for h in 0:12
        step=1<<h
        for x in 0:8191
            (x&step)!=0 && continue
            for j in 1:4
                u,v=A[x+1,j],A[x+step+1,j]
                A[x+1,j]=u+v; A[x+step+1,j]=u-v
            end
        end
    end
    @test A[chi+1,:]==[0,0,0,4096]
    @test count(!iszero,A[:,4])==2
    for (coeff,orders) in (([512,512,-1024,0], [2,2,2,2,2,2,2,2,2,4]),
                           ([512,-1536,1024,0],fill(4,5)))
        @test sort([order[i] for i in 2:8192 if A[i,:]==coeff])==orders
    end
    @test count(i->any(!iszero,A[i,:]),2:8192)==16
    println("Boundary states by coarse bit and fine minimum weight: ",freq)
end
@testset "Two labelled paths" begin
    verify(1<<5,1<<2,simp(1,6,8))
    verify(1<<6,1<<7,simp(1,5,8))
end
