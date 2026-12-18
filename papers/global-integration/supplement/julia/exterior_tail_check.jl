module CheckExteriorTail
using Test
using LinearAlgebra

function power_checks()
    # In P_J units after the old transfer. Pay lambda^(1/20)
    # for any fixed number of logarithms on the high tail.
    charge = 10*(1//2 + 1//20)
    for double in 0:1, m in 0:(double==1 ? 1 : 4)
        heavy = 180-m-double
        loose = m+double
        @test heavy+loose==180
        for n in 1:12
            poles=2n+1
            @test -(poles//2)+(poles+1)//2==1//2
            @test 100-(heavy+loose+51)//2 == -31//2
            @test 80-heavy//2+charge <= -5//2
            @test 80-heavy//2+charge+1//2 <= -2
        end
    end
    aux = 63+9-165//2
    @test aux==-21//2
    @test aux+5==-11//2
    for d in 0:3
        @test 4+1-(9-d)//2-d//2 == 1//2
        @test aux+d//2+1//2 <= -17//2
        @test aux+d//2+1//2+charge <= -3
    end
    @test 1//2+1//20-3//4<0 # deep double port
    @test 1//2-5//4<0 # three affected ports
end

function displaced()
    # A two-row model with large linear forcing and a spectator b.
    # Its nonzero imaginary gradients vanish at displaced points.
    # Heavy-to-old coupling h scales as 1/sqrt(R).
    for k in BigInt[2,7,113,2^20,2^60], b in -4:4, B in 1:7
        h=1//k
        a=2+b^2
        H=[1 h; h a]
        rhs=[k*B,B+1]
        center=H\rhs
        @test H*center==rhs
        @test abs(center[2])<=1
        @test abs(center[1])>=k*B/2
        @test 2abs(b*center[2])<=2
        @test abs(b*center[2]^2)<=1
        # A spectator acting on the heavy curvature would fail.
        @test abs(center[1]^2)>=k^2//4
        for p in 1:4
            for s in (-1,1), t in (-1,1)
                u=H\(rhs+[s*p,t*p])
                @test maximum(abs,u-center)<=2p
                @test abs(u[2])+h*abs(u[1])<=4(p+B)
            end
        end
    end
end

function folded()
    # Independently integrate the exact row kernel for z=t^2,
    # over a finite grid using midpoint enclosures of monotone pieces.
    # Check the bound through the change from one to two resolved sides.
    for m in (1,3,7,13,32,64)
        scale = m^2
        N=4scale
        for j in 0:4m
            # z = (j/N)^2 for the near-endpoint tests
            for a in (j,N-j)
                # upper Riemann sum on [0,1], mirrored
                row=2sum(i -> inv(1+scale*min(abs(i^2-a^2),abs((i+1)^2-a^2))/N^2)^2,0:N-1)/N
                @test row*m*(1+m*a/N)<12
            end
        end
    end
end
@testset "High spin exterior power counts, moving centers and signed folds" begin
    power_checks()
    displaced()
    folded()
end
end