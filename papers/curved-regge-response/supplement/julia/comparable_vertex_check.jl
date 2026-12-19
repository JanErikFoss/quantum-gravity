module ComparableVertexCheck
using Test

# D=F*a-G*b. Restrict monomials and their a derivatives to
# (F,G,a,b)=(t,t*q,q*v,v), an open part of the physical cone.
# Each group has a common restricted monomial. Its gradient row
# reads the exponent of a. No rank tolerance or sampled nodes.
function groups(d)
    g = Dict{Tuple{Int,Int},Vector{Int}}()
    for i in 0:d, j in 0:d-i, k in 0:d-i-j
        push!(get!(g,(i+j,j+k),Int[]),k)
    end
    g
end
dim(d) = d < 0 ? 0 : binomial(d+3,3)

@testset "Signed cone, value ideal and first-jet ideal" begin
    for d in 0:14
        g = groups(d)
        @test sum(length,values(g)) == dim(d)
        @test dim(d)-length(g) == dim(d-2)
        @test dim(d)-sum(k->min(length(k),2),values(g)) == dim(d-4)
        for ((m,n),k) in g
            # q degree n, t degree m. Only adjacent powers can be
            # connected by one multiplication by the determinant.
            sort!(k)
            @test k == collect(max(0,n-m):min(d-m,n))
            for j in 1:length(k)-1
                @test k[j+1]-k[j] == 1
            end
            for j in 1:length(k)-2
                @test k[j+2]-2*k[j+1]+k[j] == 0
                @test binomial(k[j+2],2)-2*binomial(k[j+1],2)+binomial(k[j],2) == 1
            end
        end
    end
end

@testset "Mismatch in a moving chart" begin
    # Exact rapidity derivatives with D held, F=sech u, G=sech v.
    # In particular F and G in D are actual radii, not box centers.
    for i in (1,2,8,32,128), j in (i,i+1,i+17), s in (-1,1), t in (-1,1)
        x,y = big(2)^i,big(2)^j
        F,G = 2*x//(x*x+1),2*y//(y*y+1)
        U,V = s*(x*x-1)//(x*x+1),t*(y*y-1)//(y*y+1)
        @test F^2+U^2 == G^2+V^2 == 1
        for a in (-1//3,0//1,2//5), b in (-1//4,0//1,1//6)
            D = F*a-G*b
            q = G/F
            @test q*b+D/F == a
            au,av = U*a,-V*q*b
            @test -U*F*a+F*au == F*av+V*G*b == 0
            @test abs(au-U*q*b) <= abs(D)/F
            @test abs(av) <= abs(b)
            # Quadratic and first-jet failures of treating D/F as O(D).
            if a != 0 && b == 0
                @test abs(a/D) == 1/F
                @test a^2/D^2 == 1/F^2
            end
        end
    end
end

@testset "Relative widths and sharper spin logarithm bound" begin
    for j in 5:14, i in 0:j-2
        # J=2^(4j), N=2^(2j+2i), W=1
        J,N = big(2)^(4j),big(2)^(2j+2i)
        B,delta = N//isqrt(J),N//J
        b,Y = 1//isqrt(N),1/B
        @test N*b^2 == B^2*Y^2 == 1
        @test N*Y*(b^2+delta*b) <= 2
        @test N*b*Y == isqrt(J)//isqrt(N) > 1
        @test B*(b+Y) <= 2
        @test N^4/B^3 == N*isqrt(J)^3
    end
end
end
