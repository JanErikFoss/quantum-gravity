module CheckProjectedRadial
using Test
include("projected_radial.jl")
using .ProjectedRadial
function verify()
    h=big(2.0)^(-100)
    for s in BigFloat[3//4,5//4], t in BigFloat[1//16,-1//8], u in (1//4,1//3)
        S(y)=radial_sample(s,y,64;u).limit
        dS=(S(t+h)-S(t-h))/(2h)
        @test abs(dS)>big"0.0001"
        # At an exact zero the old derivative remains detectable.
        F(x,y)=x*(S(y)-S(t))
        @test F(s,t)==0
        @test abs(mixed(F,s,t,h)-dS)<big"1e-60"
        @test mixed((x,y)->y,s,t,h)==0 # old phase alone
        prev=big"1e100"
        for R in big(2).^(8:4:32)
            f(x,y)=radial_sample(x,y,R;u).finite
            dr=(f(s+h,t)-f(s-h,t))/(2h)
            err=maximum(abs,[f(s,t)-s*S(t),dr-S(t),mixed(f,s,t,h)-dS])
            @test err<prev/4
            @test err*R<100
            if R>=2^20
                @test abs(mixed(f,s,t,h)-2dS)>abs(dS)/2
            end
            prev=err
        end
    end
end
function scales()
    # Residue q log q at a chart boundary. Keeping q/rho^2
    # fixed preserves the radial and mixed derivatives.
    for j=1:60, k=1:5
        s=BigFloat(k)/3
        u=big(2.0)^(-j)
        f(x,y)=x^2*u^2*log(x*u)*y
        h=big(2.0)^(-100)
        @test abs(mixed(f,s,s,h)-s*u^2*(1+2log(s*u)))<big"1e-54"
        @test abs(mixed(f,s,s,h))<6(1+j)*u^2
        # Changing the unscaled mark additively need not be bounded.
        @test inv(u^2)==big(4)^j
    end
end
@testset "Private radial test from an old projected variation" begin
    setprecision(512) do
        verify()
        scales()
    end
end
end