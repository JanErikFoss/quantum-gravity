module NullThreshold
using Test,LinearAlgebra
"--local-only" in ARGS || include("odd_period_check.jl")

# Independent Euclidean least-squares version of the reduced shape norm.
function reduced(faces,x)
    I3=Matrix{Float64}(I,3,3)
    W=zeros(3,3)
    b=zeros(3)
    @test norm(sum(faces))≤2e-13
    @test norm(sum(x))≤2e-13
    for (v,u) in zip(faces,x)
        W+=norm(v)*I3-v*transpose(v)/norm(v)
        b+=cross(v,u)/norm(v)
    end
    r=W\b
    y=[u-cross(r,v) for (v,u) in zip(faces,x)]
    @test norm(sum(cross(v,h)/norm(v) for (v,h) in zip(faces,y)))<1e-12
    sum(dot(h,h)/norm(v) for (v,h) in zip(faces,y))/2
end
function scalar(u,v,a,b,t)
    x=cross(u,v)
    c(w,a,b)=reduced([w*u,w*v,a,b],[w*x,-w*x,zero(x),zero(x)])
    z=a+t*(u+v)
    d=c(1.0,a,b)
    p=c(-t,-a,z)
    q=c(t-1,-b,-z)
    d/(d+p+q)
end
@testset "Separate the two null endpoints using the fixed base" begin
    u,v=[1.,1.,1.],[1.,-1.,-1.]
    a,b=[-1.,1.,-1.],[-1.,-1.,1.]
    # Regular tetrahedron. The independent least-squares calculation
    # checks the two by two Schur elimination used in the proof.
    m=2/sqrt(3)
    r=m+sqrt(2)-2/(3*(sqrt(3)+1/sqrt(3)))
    @test r>m
    @test scalar(u,v,a,b,0.5)≈(m+r)/(m+3r)
    @test abs(scalar(u,v,a,b,1e-7)-0.5)<1e-6
    for t in (-2.,-0.2,0.2,0.5,0.8,1.4)
        @test scalar(u,v,a,b,t)≈scalar(u,v,b,a,1-t)
        @test 0<scalar(u,v,a,b,t)<1
        @test scalar(u,v,a,b,t)≈scalar(5u,5v,5a,5b,t)
    end
    # In jk-perp let p=(1,0), q=(0,1), i=(a,b,T).
    # Null roots satisfy (a*t-b*(1-t))²=T²*((1-t)²+t²).
    for a in 3:8,b in 2:6,T in (1,2)
        T≥min(a,b) && continue
        s=a+b
        h=s*s-2T*T
        l=-2b*s+2T*T
        c=b*b-T*T
        @test h>0 && c>0 && h+l+c>0
        @test h*b*b+l*b*s+c*s*s<0
        t,tt=((-l+z*sqrt(l*l-4h*c))/(2h) for z in (-1,1))
        @test 0<t<b/s<tt<1
        M=[t -(1-t);tt -(1-tt)]
        @test det(M)≈tt-t
        @test !iszero(det(M))
    end
end
@testset "Signed density can cancel at equal scalar" begin
    # F(t)=t(1-t), with opposite weights at paired points.
    # A generic gap lets one endpoint contribute alone.
    a,b=big(1)//5,big(3)//5
    F(t)=t*(1-t)
    @test F(a)!=F(b)
    @test F(a)==F(1-a)
    for k=1:12
        # primitive of F^k F' is F^(k+1)/(k+1)
        prim(t)=F(t)^(k+1)/(k+1)
        @test prim(1)==prim(0)
        @test prim(a)!=prim(b)
        @test prim(a)==prim(1-a)
    end
end
end