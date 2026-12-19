module CheckPositiveTail
using Test

# Exact integral over 0<p,xi<1 with p*xi<d, weight xi*(p*xi+h).
# Integrate p first up to min(1,d/xi). Then split at xi=d.
function strip(d,h)
    low=d^3/6+h*d^2/2
    high=(1-d)*(d^2/2+h*d)
    low+high
end
function strips()
    for k=1:30
        d=1//big(2)^(4k)      # λ=2^(12k)
        h=1//big(2)^(11k)     # includes room for displaced width
        @test strip(d,h)==d^2/2-d^3/3+h*d-h*d^2/2
        @test strip(d,h)<=2d^2
        @test strip(d,h)*big(2)^(6k)<=2//big(2)^(2k)
        # Opposite center only, narrower than the cut.
        @test strip(h,h)<=strip(d,h)
        u=1//big(2)^(3k)
        @test u^2*(u+h)*big(2)^(6k)<=2//big(2)^(3k)
    end
end

function widths()
    for folds=0:2, marks=0:4
        double=folds==2 && marks<=1
        loose=marks+Int(double)
        power=80-(180-loose)//2
        @test power<=-8
        @test power+1-1//2<=-15//2
    end
    for μ in big(2).^(1:30), D in big(2).^(0:12)
        t=D//μ
        # Integral from separation 0 to 1 of min(1,t^2/r^2).
        mass=t>=1 ? 1 : t+t^2*(1/t-1)
        @test mass<=2t
        @test mass>=min(t,1)
    end
end

function direct()
    # Integral from 0 to 1 of exp(i mu x y) exp(-i D x y) dx,
    # with external length y. Exact integration, sampled y.
    for R in (1,3,11), λ in (16,64,256,1024)
        μ=λ*R
        N=4μ
        energy(D)=sum(y->sinc((μ-D)*y/(2pi))^2,(1:N)./N)/N
        @test 1<μ*energy(R)<5
        @test energy(μ)==1 # a phase-compensated insertion evades suppression
        # Keeping the full displacement avoids an uncontrolled phase.
        @test abs(cis(μ*(1/λ))-1)>0.1
    end
end

@testset "Polar losses, mixed kernel and the cost of a moving observable" begin
    strips()
    widths()
    direct()
end
end