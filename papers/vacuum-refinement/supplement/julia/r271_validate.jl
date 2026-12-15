include("r269_mirror.jl")
include("r271_basin.jl")
using .Basin271, .Mirror269, Random, Test

@testset "Exact bounds on the contraction region" begin
    h=big(9)//4
    r=(h,h,h)
    @test all(advance(r).<r)
    @test maximum(iteratebound(r,4))<1//16
    @test sum(1//(s*s) for s=2:6)+1//6 < 2//3
    @test 1//16+1//81+1//81<1//10
    @test (1+2//3*(1//2)^3)*(1+2//3*(1//2))/2 < 1-1//10*(1//2)^6
    @test (1+2//3*(1//2))^2/4 < 1-1//10*(1//2)^6
end

@testset "Actual normalized recursion with signed synthetic cells" begin
    rng=Xoshiro(1271)
    for N=1:3, factor in (0.01,0.3,1.2)
        data=randn(rng,ntuple(_->N+1,6)...).*factor
        data[1,1,1,1,1,1]=1
        cell(X,Z,a)=fill(data[(Z .+ 1)...,(a .+ 1)...],1,1,1)
        G=gramdisk(cell,N,z->1.)
        old=cornerprofile(G,0,N)
        for j=1:3
            new=cornerprofile(G,j,N)
            @test all(new.<=advance(old).*(1+1e-12))
            if maximum(old)<=9/4
                @test maximum(new)<maximum(old)
            end
            old=new
        end
        # A source supported on all-empty outputs leaves nonempty internal
        # connectors on the constant diagonal only.
        H=gramdisk(cell,N,z->Int(sum(z)==0))
        for j=0:2
            profile=cornerprofile(H,j,N)
            @test profile[1]==profile[2]==0
            expected=maximum((m+1)^5*(sqrt(m+1)*abs(data[1,1,1,m+1,m+1,m+1]))^(2*3^j) for m=1:N)
            @test profile[3]≈expected rtol=1e-11
        end
    end
end

@testset "Cubic response of the pinned column via complex roots" begin
    N=2
    data=randn(Xoshiro(892),ntuple(_->N+1,6)...).*0.12
    data[1,1,1,1,1,1]=1
    cell(X,Z,a)=fill(data[(Z .+ 1)...,(a .+ 1)...],1,1,1)
    o=(0,0,0)
    for j=1:3
        roots=cispi.(2 .* (0:3^j) ./ (3^j+1))
        values=[gramdisk(cell,N,z->sum(z)==0 ? 1 : y;T=ComplexF64)(j,o,o,o) for y in roots]
        coeff(k)=sum(values.*roots.^(-k))/length(roots)
        @test coeff(0)≈1 atol=1e-12
        @test abs(coeff(1))+abs(coeff(2))<1e-12
        expected=sum((m+1)^5*data[m+1,m+1,1,1,1,m+1]^6 for m=1:N)
        @test coeff(3)/3^(j-1)≈expected atol=1e-12
    end
end
