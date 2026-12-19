module IntermediateCutCheck

using Test, LinearAlgebra

pow2(k) = k >= 0 ? (big(2)^k)//1 : 1//big(2)^(-k)

@testset "Forced shift and old recovery at the two endpoint scales" begin
    # T=1, lambda=2^(20k), R=2^(2k). The cap has delta<=2^-6.
    # The largest retained annuli use A<=lambda^(1/40).
    for k in 2:2:14, p in (0,k,2k), q in (20k,30k,40k+p-6)
        rootJ=pow2(20k)
        rootR=pow2(p÷2)
        rootN=pow2(q÷2)
        A=pow2(k÷2)
        Lambda=(rootN^2)/rootJ
        eta=pow2(-5k)
        strip=(A+rootR)/rootN
        E=strip/eta
        @test Lambda*E <= 2*pow2(7k)
        @test (Lambda*E)^2 <= 4*pow2(14k)
        @test Lambda*E^2 <= 4*pow2(-8k)
        @test (A+rootR)/rootN <= 2*pow2(-9k)
        @test (A+rootR)/rootR <= A+1
        @test rootN/(rootJ*rootR) <= 1//8
        if q==40k+p-6 && p==2k
            # The discrepancy cannot be deleted from the exponent by size.
            @test Lambda*E >= pow2(7k-3)
            @test rootN^2/rootJ^2 >= pow2(2k-6)
        end
    end
end

@testset "Curvature rectangles and the old differentiation scale" begin
    # Model phase x^2*y^2 + E*(1+l)*(1+y+y^2), |l|<=1.
    # Displaced small coordinate need not have a stationary point at zero.
    for k in 2:2:12, j in 0:2:11k-4
        L=pow2(22k-6)
        rootlambda=pow2(10k)
        E=pow2(3-15k)
        rho=pow2(-j)
        rho^2 < 8E && continue
        width=min(rho,pow2(-6k+3+j))
        @test L*rho^2*width^2 <= rootlambda
        @test L*E <= rootlambda/8
        @test 2*rho^2-4E >= rho^2
        # For l=0 the exact derivative vanishes at a shifted center.
        ys=-E/(2*(rho^2+E))
        @test 2*rho^2*ys + E*(1+2ys) == 0
        @test ys != 0
        if width < rho
            @test L*rho^2*width^2 == rootlambda
            @test L*E*(width+2*width^2) <= rootlambda/2
            @test abs(ys) <= width/2
        end
    end
    # One area sum per annulus. Below the inverse fourth root of the angular frequency pay its area in full.
    for k in 0:2:80
        invroot=pow2(-k)
        total=sum(min(pow2(-2j),invroot) for j in 0:k÷2)
        total+=pow2(-k-2)/(1-1//4)
        @test total==(k÷2+1+1//3)*invroot
        @test total<=(k+2)*invroot
    end
end

@testset "Old Gaussian displacement and a vanishing angular Hessian" begin
    # S= +/- x^2/2 and G=(x+1)(t^2*s+t^3) + s at a cubic fold.
    # The mixed and the pure t Hessian entries of the cubic at the
    # origin have independent derivatives. Eliminate x exactly.
    for k in 1:12, sign in (-1,1), a in (-1,0,1), b in (-1,1)
        m=pow2(-k)
        t=a//big(8)
        s=b//big(8)
        F=t^2*s+t^3
        x=-sign*m*F
        @test sign*x+m*F == 0
        @test (sign*x^2/2+m*((1+x)*F+s))/m == F+s-sign*m*F^2/2
        @test det([6 2;2 0]) == -4
    end
end

@testset "Short interval and pair weights" begin
    for i in 0:15, j in 0:15
        a,b=pow2(-2i),pow2(-2j)
        scale=min(1//1,a/b)
        @test scale>=a
        @test (a*b^2)^2/scale <= a*b^4
        @test 2*a*b <= a^2+b^2
        @test (a*b)^2/(a^2+b^2) <= a*b/2
    end
end

end
