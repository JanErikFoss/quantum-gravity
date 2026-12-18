module CheckRelativeTail
using Test

function products()
    # V=2^k |W d|, R=2^r. Integrate the dyadic majorant
    # over the full unit square. Collapse i+j=s exactly.
    Q=Rational{BigInt}
    for k=0:60, r=0:2:12
        a=k-r÷2
        # s>=a has weight one. Its total area is (a+2)2^(-a-1).
        if a>=1
            I=(a+2)//big(2)^(a+1)+sum((s+1)//big(2)^(s+2+2*(a-s)) for s=0:a-1)
            @test I==(3a+3)//big(2)^(a+2)+1//big(2)^(2a+2)
            @test I<=(a+1)//big(2)^a
            @test I>=(a+1)//big(2)^(a+1)
        else
            @test 1<=Q(big(2)^(-a))
        end
    end
    for h=1:40
        λ=big(2)^(60h)
        R=big(2)^(6h)
        # fixed T=1 and endpoint eta>=lambda^(-1/4).
        small=sqrt(big(1.0)/λ*R)*big(2)^(15h)
        @test small==big(2.0)^(-12h)
        @test small*big(2)^(10h)==big(2.0)^(-2h)
        @test (R+small*big(2)^(10h))/big(2)^(20h)<=2big(2.0)^(-14h)
        # Contrast a radius eta=lambda^(-1/2) with the retained boxes.
        @test small*big(2)^(15h)>1
        @test sum(1+i for i=0:66h)<=(1+66h)^2
    end
end

function elimination()
    # Exact indefinite old solve at small m with linear forcing.
    # G(t)=F(1+v*t), old action is sigma*t^2/2 after one
    # signed eigenmode has been split. Shortened angular direction l.
    for σ in (-1,1), a in (-2,-1,1,2), j=1:7, k=1:8, h=0:4
        m=1//big(2)^(j+5)
        l=1//big(2)^k
        sk=1//big(2)^h
        F=l^2*sk^2
        t=-σ*m*F*a
        action(y)=σ*y^2/2+m*F*(1+a*y)
        @test σ*t+m*F*a==0
        @test action(t)/m == F-σ*m*a^2*F^2/2
        @test action(t+l)-action(t)==σ*l^2/2
        @test abs(action(t)/m-F)<=2m*F^2
        @test abs(1-σ*m*a^2*F)>=1//2
    end
end

@testset "Product region, strip displacement and signed old elimination" begin
    products()
    elimination()
end
end