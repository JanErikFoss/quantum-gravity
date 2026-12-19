module HeldAngles
using LinearAlgebra, Test
const Q = Rational{BigInt}
const G = Diagonal(Q[1,1,-1])
inn(a,b) = dot(a,G*b)
function unitfuture(x,y)
    s = Q(x)^2+Q(y)^2
    @assert s<1
    Q[2*x,2*y,1+s]/(1-s)
end
# Parallel transport of a vector in the ambient space.
function boost(a,b,v)
    x = -inn(a,b)
    u = v+inn(a,v)*a
    u+inn(u,b)*(a+b)/(1+x)-inn(a,v)*b
end

@testset "The isolated trace if no step is taken on the held spin" begin
    A = unitfuture(0,0)
    B = unitfuture(1//5,0)
    for i in -3:3,j in (-3,-2,-1,1,2,3)
        C = unitfuture(i//6,j//6)
        move(x) = boost(C,A,boost(B,C,boost(A,B,x)))
        R = hcat([move(v) for v in eachcol(Matrix{Q}(I,3,3))]...)
        @test R'*G*R == G && det(R)==1 && R*A==A
        # A normal to the small triangle parallel to the old edge is
        # fixed. No vector in the complementary tangent plane is fixed.
        @test det(R[1:2,1:2]-I)>0
        for (a,b,c) in ((A,B,C),(B,C,A),(C,A,B))
            v,w = b+inn(b,a)*a,c+inn(c,a)*a
            @test inn(v,v)*inn(w,w)>inn(v,w)^2
        end
    end
end

@testset "The double discrepancy has a positive two-plane" begin
    # Variables r1,r2,A1,A2. D = r1*A1-r2*A2.
    H = Q[0 0 1 0; 0 0 0 -1; 1 0 0 0; 0 -1 0 0]
    V = Q[1 0;0 1;1 0;0 -1]
    @test V'*H*V == 2I
    for k in -12:12
        P = Q[mod(k*i*j,7)-3 for i=1:4,j=1:4]/20
        M = V'*(H+P)*V
        @test M[1,1]>1 && det(M-I)>0
        # The scalar strip between two disk areas is O(h), uniformly
        # even if both the center and the target level move.
        for h in Q[1//2,1//32,1//1024]
            t = Q(k)/13
            @test max(zero(Q),t+h)-max(zero(Q),t-h)<=2h
        end
    end
end

@testset "Nominal dimensions in every escaping pattern" begin
    for mask in 0:63
        k = count_ones(mask)
        d = count(x->(mask & x)==x,(3,12,48))
        @test 12-k-(3+d-k)==9-d
        for wall in 0:1
            active = 90+2*47+9+35-1-6-wall
            @test active+wall==221
            @test 47+9+9+35//2-(active+wall)//2 == -28
            @test 4-(9-d)//2-d//2 == -1//2
        end
    end
end
end
