include("r292_paired.jl")
using .Paired292,Test
include("r284_profile.jl")
using .Profile284: powerup

@testset "Independent angular averages and radial weights" begin
    J,small,I=radial292()
    println(Float64.((J,small,I,(max(J,small/(31//20)^2)/I)^3)))
    @test I>3246//1000
    @test J<174//10
    @test small<(174//10)*(31//20)^2
    @test (17400//3246)^3<156
end

@testset "Spoke singularity and parity progression" begin
    f(d)=min(big(31)//20,big(d)//(d-1))
    G=[146,400,146,57,33,23,17].//100
    for h=0:6
        i=h==0 ? 3 : h+1
        total=big(0)//1
        while i<24
            total+=f(i)^4*powerup(1//i,5//3)
            i+=2
        end
        total+=3//4*powerup(5//(5i-17),2//3)
        @test total^3<=G[h+1]^2
    end
    @test (3//4)^3*7^2<(7-12//5)^2
    residual=G[1]+2sum(G[h+1]-1//h for h=1:6)
    @test residual*31//25*(25//24)^3<15
    @test 3+8*65//100+24*(1+344//100)/31+15<27
    @test sum(big(1)//i^2 for i=2:20)+1//20<65//100
    @test 2*((31//20)^3-1)<8
    @test 3*((3//2)^3-1)<8
    for z=2:3
        @test f(z)^12<=big(3)^6*(z+1-12//5)*z^5
    end
end

@testset "Infinite range reduction" begin
    expbelow(x)=sum(x^j/factorial(big(j)) for j=0:50)
    @test expbelow(big(344)//100)>31
    @test expbelow(big(716)//100)>1280
    @test 47//100+1//300==23//75+1//6
    @test 2*(23//75+1//6)-1//12==259//300
    H=1280
    common=156*(big(31)//30)^2*powerup(27+3*716//100,1//3)*powerup(1//H,259//300)
    near=powerup(3//1,1//2)*powerup(2//1,1//12)*powerup(4//3,39//100)
    far=powerup(1/(1//4-7//(5H)),5//12)
    @test common*max(near,far)<260//100
    L=2H
    @test 1//2-7//(5L)>499//1000
    tail=156*(big(31)//30)^2*powerup(3//1,1//2)*powerup(2//1,1//12)*
        powerup(1//31,3//100)*(1001//1000)*powerup(2//5+1//L,1//3)*
        powerup(1000//(499L),5//6)
    println(Float64.((common*near,common*far,tail)))
    @test tail<55//100
    @test 2720^3+550^3<2734^3
end

include("r273_core.jl")
using .Core273
@testset "Independent R273 enumeration" begin
    rows=filter(r->minimum(r)>0,cutrows(9))
    sharp=coreprofile(rows,envelope292)
    loose=coreprofile(rows,r->envelope292(r;sharp=false))
    for ((a,b),v) in sharp
        upper=separated292(a+1,b+1,2:10)
        @test v<=loose[(a,b)]*(1+1e-12)
        @test loose[(a,b)]<=upper^3*(1+1e-12)
    end
    for A in (31,32,75,128),S in (2,3,A-1,A,A+1,2A)
        h=abs(A-S)
        @test spoke292(A,S)^1.5<=(h<=6 ? [1.46,4.,1.46,.57,.33,.23,.17][h+1] : 1/h)
    end
end

using LinearAlgebra,Random
@testset "Independent rotations on a spin-one singlet" begin
    rng=Xoshiro(1292001)
    rotations=[circshift(Matrix{Float64}(I,3,3),(k,0))*Diagonal([a,b,a*b])
        for a in (-1,1) for b in (-1,1) for k=0:2]
    psi=vec([sign((i-j)*(j-k)*(k-i))/sqrt(6) for i=1:3,j=1:3,k=1:3])
    for _=1:3
        w=[randn(rng,ComplexF64,3,3) for i=1:3]
        h=[sqrt(Hermitian(w[1]'*w[1])),w[2]'*w[2],w[3]'*w[3]]
        blocks=[[r*H*r' for r in rotations] for H in h]
        avg=sum(real(dot(psi,kron(x,y,z)*psi)) for (x,y,z) in Iterators.product(blocks...))/12^3
        @test avg≈prod(tr,h)/27
        @test avg<=prod(W->opnorm(W)*sum(svdvals(W)),w)/27/opnorm(w[1])+1e-12
    end
end