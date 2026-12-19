module RealEdge
using Test, LinearAlgebra

# Check the two independent projections of the first variation of the
# opposite lift. Store exp(rapidity) so all hyperbolic entries are exact.
const Q = Rational{BigInt}
ch(x) = (x + inv(x))/2
sh(x) = (x - inv(x))/2

@testset "Signed angular coefficient from the two normal projections" begin
    for k in Q[2, 1//2, 49//50, 51//50], u in Q[1, 3//7, 10^8, 1//10^8],
        v in Q[1, 4//3, 1//10^8, 10^8, u*k]
        K, S = ch(k), sh(k)
        P, R = ch(u), ch(v)
        # T = P w(a) + t N(a) = R w(b) + z N(b).
        p, t = [K S; S K] \ [R, (K*R-P)/S]
        @test p == P
        @test t == (R-K*P)/S
        @test P^2-t^2 == R^2-((K*R-P)/S)^2
        d, M = u*k/v, u*v
        left = -P*(sh(u)-t) + R*(sh(v)-(K*R-P)/S)
        @test left == -sh(d)+(ch(d)-1)*(K-ch(M))/S
        @test P^2+R^2 == 1+ch(M)*ch(d/k)
        if d == 1
            @test t == sh(u)
            @test (K-ch(M))/(2S) == -sh(u)*sh(v)/S
        end
    end
end

@testset "Two Hessian entries at strict and limiting folds" begin
    setprecision(BigFloat, 768) do
        G = diagm(BigFloat[1,1,-1])
        C, c = BigFloat(3//5), BigFloat(4//5)
        Y = BigFloat[C,c,0]
        for t in BigFloat[1//20, -1//17], mode in (:finite, :ideal)
            e = mode == :ideal ? Y + t*BigFloat[-c,C,1] : BigFloat[1,-1,t]/sqrt(2-t^2)
            @test abs(dot(e,G*e)-1) < big"1e-210"
            a = e[2]
            i = mode == :ideal ? one(t) : dot(e,G*Y)
            @test abs(i-dot(e,G*Y)) < big"1e-210"
            B = sqrt(1-a^2)
            H(b) = acosh(abs(i-a*b)/(B*sqrt(1-b^2)))
            step = big"1e-42"
            # A fixed sign convention on the directed rapidities.
            function gh(h,x)
                b = sqrt(1+h^2-x^2)
                diff = H(b)-H(c)-asinh(h/sqrt(1-b^2))
                -diff*h/(2b)
            end
            p = step
            mixed = (gh(p,C+p)-gh(p,C-p)-gh(-p,C+p)+gh(-p,C-p))/(4p^2)
            xx = (gh(0,C+p)-2gh(0,C)+gh(0,C-p))/p^2
            depth = sqrt((i-a*c)^2-B^2*(1-c^2))
            target = abs(i*c-a)/(depth*(1-c^2))*C/(2c^2)
            @test target > 1
            @test abs(abs(mixed)-target) < big"1e-65"
            @test xx == 0
            @test abs((H(c+p)-H(c-p))/(2p)) > 1
        end
    end
end

@testset "Weights for the displaced crossing" begin
    for a in (1, 5, 40, 300), b in (1, 4, 39, 302)
        r, t = inv(big(2)^a//1), inv(big(2)^b//1)
        @test 2r*t <= r^2+t^2
        @test (r*t)^2/(r^2+t^2) <= r*t/2
        @test (r*t)^2 <= r^2+t^2
    end
end
end
