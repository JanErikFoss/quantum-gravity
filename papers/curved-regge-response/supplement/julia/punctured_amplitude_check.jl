module PuncturedAmplitude
using LinearAlgebra, Test
"--local-only" in ARGS || include("opposite_null_check.jl")
const Q=Rational{BigInt}
m=Diagonal(Q[1,1,1,-1])
function gram(x)
    return det(x'*m*x)
end
@testset "A forbidden ray at infinity can contain regular finite edge points" begin
    # The rim lies in a spacelike old facet. Its projection
    # perpendicular to v spans a plane with a timelike vector.
    b=Q[1,0,0,0]
    h=Q(1)/20
    x=[Q[3,1,1,h],Q[4,2,1,h],Q[2,4,1,0]]
    U=hcat(x...)[2:4,:]
    P=U'*Diagonal(Q[1,1,-1])*U
    @test det(P)<0
    @test all(det(P[[i,j],[i,j]])>0 for i=1:3 for j=i+1:3)
    Δ=Q[-1 -1;1 0;0 1]
    @test det(Δ'*P*Δ)<0
    y(t)=gram(hcat(x...).-t*b)
    @test y(0)>0 && y(1)>0
    @test y(1//3)>0
    @test y(1000)<0
    @test y(2)-2y(1)+y(0)==2det(Δ'*P*Δ)
end

@testset "The whole high-label tail and the two radial ends" begin
    for k=0:5
        a=Q(1)/2^(2k)
        ratio=Q(1)/2^21
        @test sum((a/4^j)^10/2^(k+j) for j=0:6)==a^10/2^k*(1-ratio^7)/(1-ratio)
        @test a^10*(Q(1)/2^k)==Q(1)/big(2)^(21k)
        @test (Q(1)/2)*2==1
    end
    @test 63+5-159//2==-23//2
    @test -23//2+1==-21//2
end

@testset "Five excluded endpoints and ten edge strata" begin
    fs=[(i,j) for i=1:5 for j=i+1:5]
    for a=1:5
        @test count(f->a in f,fs)==4
        @test count(f->!(a in f),fs)==6
    end
    for f in fs
        @test all(a->any(e->e!=f && a in e,fs),1:5)
    end
end
end