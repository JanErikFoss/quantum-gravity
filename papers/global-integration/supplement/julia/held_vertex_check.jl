module HeldVertex
using LinearAlgebra, Test

const vertices = 1:4
const edges = [(i,j) for i in vertices for j in i+1:4]
const triples = [setdiff(vertices, t) for t in vertices]
const Q = Rational{BigInt}

@testset "Finite product and polar constraints on all four stars" begin
    # A coordinate stores the port dimension on both incident traces.
    products = 0
    for dims in Iterators.product(ntuple(_ -> 0:2,6)...)
        all(sort([dims[a] for (a,e) in enumerate(edges) if i in e]) == [0,1,2]
            for i in vertices) || continue
        products += 1
        pairs = [e for (a,e) in enumerate(edges) if dims[a] == 2]
        @test length(pairs) == 2
        for C in triples
            @test count(e -> all(in(C),e),pairs) == 1
            # A mutual polar pair forces the other two incidences central.
            noncentral = [e for e in edges if all(in(C),e) && e in pairs]
            @test all(count(e -> i in e,noncentral) < 2 for i in C)
        end
    end
    @test products == 6
end

@testset "Two trace rows, including exceptional and coincident stars" begin
    # In dimension 2 the rows form an invertible graph disjoint
    # from the other star. Otherwise their overlap is at most one port.
    for a in (2,3,6), b in (2,3,6)
        intersection = min(a,b) == 2 ? 0 : 2
        @test 12+a+b-intersection >= 16
    end
    for a in (2,3,6), b in (2,3,6), c in (2,3,6)
        @test max(a+b-(min(a,b)==2 ? 0 : 2),cld(a+b+c,2)) >= 4
        @test 6+a+b+c > 12 || (a,b,c) == (2,2,2)
    end
end

@testset "Ordered volumes and powers in the full exterior comparison" begin
    widths = [8,16,22,31]
    powers = 10 .- diff([0;widths])
    @test powers == [2,2,4,1]
    for a=0:10, b=0:a, c=0:b, d=0:c
        labels = big(2).^[a,b,c,d]
        upper = prod(labels.^powers)
        @test upper <= labels[1]^9
        @test upper <= prod(labels.^[2,4,2,1])
        @test upper == labels[1]^2 * labels[2]^2 * labels[3]^4 * labels[4]
    end
    high = 120-30+2*(50-12)+6+35-12
    P = (50-12)+6+6+35//2-high//2
    @test high == 195
    @test P == -30
    @test P+sum(powers)//4 == -55//2-1//4
    @test -813//2+12+P+422 == -5//2
end

@testset "Pin directions with all positive spokes at coincidence" begin
    # A Lorentzian four-ray Gram with every triple positive definite.
    for a in Q[-2//5,-3//8,-4//9]
        G = (1-a)*Matrix{Q}(I,4,4) + a*ones(Q,4,4)
        @test det(G) < 0
        for C in triples
            M = G[C,C]
            @test all(det(M[1:k,1:k]) > 0 for k=1:3)
            A = zeros(Q,3,3)
            for (r,(i,j)) in enumerate(((1,2),(1,3),(2,3)))
                A[r,i] = M[i,i]-M[i,j]
                A[r,j] = M[j,j]-M[i,j]
            end
            @test det(A) == -2*(1-a)^3
        end
    end
end
end
