module CheckExteriorRecovery
using Test
include("exterior_recovery.jl")
using .ExteriorRecovery
const Q=Rational{BigInt}
function verify()
    for k=0:14
        K=kernels(k)
        @test iseven(K.d) && K.d>=k+2
        for P in (K.low,K.high)
            for m=0:k
                @test minimum(keys(P))>m
                @test iszero(sum(v*prod((big(i-m+1):big(i));init=big(1)) for (i,v) in P))
            end
        end
        for q=0:36, J in (1,11,19)
            @test evaluated(K,q,Q(1,J))==(q==0)
        end
        @test moment(K.low,K.d)!=0 # omitting the higher derivative is biased
    end
    @test_throws DomainError kernels(-1)
end

function tangents()
    for J in BigFloat[16,256,4096,65536], t in -3:3, g in -4:4
        x=BigFloat(1//7)
        c=BigFloat(12//7)
        a=c+x+g/(4sqrt(J))
        phi=x+t/(5sqrt(J))
        # Raw spinor overlap at a fixed target, with a nonlinear
        # lift phase. The derivative is at fixed physical spin.
        function logfactor(y,compensate)
            F=J*a*(log(cos(y-phi))+im*(y+2y^2))
            F-J*(a-c-y)^2/2-(compensate ? im*J*a*(y+2y^2) : 0)
        end
        r=BigFloat(2)^(-98)
        D(b)=(logfactor(x+r,b)-logfactor(x-r,b))/(2r*sqrt(J))
        v=D(true)
        @test abs(v-aligned_gradient(J,a,c,x,phi))<big"1e-52"
        loss=real(-logfactor(x,true))
        @test abs(v)<=5sqrt(abs(loss))+big"1e-50"
        @test abs(imag(D(false)))>=sqrt(J)
        if iszero(t)&&iszero(g)
            @test abs(v)<big"1e-50"
        end
    end
end
@testset "Exact compact recovery, boundary jets and the exterior character" begin
    verify()
    setprecision(tangents,384)
end
end