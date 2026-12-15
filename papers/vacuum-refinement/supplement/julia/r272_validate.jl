include("r272_largegamma.jl")
using Test
# Standalone quadrature extracted from R066, 107-star/coupling.jl.

# Integrate in x=r+log(1-(1-exp(-2r))t), independently of hypseries.
function fourier66(n,γ,r; panels=2048)
    ρ=γ*n/2
    acc=zeros(ComplexF64,n+1)
    for k=0:panels
        x=r*(2k/panels-1)
        t=clamp(expm1(x-r)/expm1(-2r),0.,1.)
        u=clamp(t*exp(-r-x),0.,1.)
        weight=k==0 || k==panels ? 1 : isodd(k) ? 4 : 2
        for h=0:n
            acc[h+1]+=weight*cis(-ρ*x)*binomial(n,h)*
                sqrt(t*u)^h*sqrt((1-t)*(1-u))^(n-h)
        end
    end
    acc*((n+1)*r/(3panels*sinh(r)))
end


using .LargeGamma272
@testset "R272 constants" begin
    # 2 + 2 sqrt(7 pi) < 12, using pi < 22/7.
    @test 7*(big(22)//7)<25
    @test (12-2)^2>4*7*(big(22)//7)
    h=11//big(100)
    @test (1+20h)*(1+20h^3)<5*(1-h^6)
    @test (1+20h)^2<25*(1-h^6)
    @test 5h<1
    @test (26//25)*(576//10000)^2<(59//1000)^2
    @test big(90000)^4*(48//big(10000))^11*(26//25)^2<(39//big(1000))^4
    C=sum(binomial(3,k)*3*(8//big(5))^k*2^binomial(k,2)*(59//big(1000))^(3-k)*
          (39//big(1000))^k*20//(2+k) for k=0:3)
    @test C<7//100
    @test C+(17//100)^2<1//10
    @test (C+(17//100)^2)*(1+C)<(1-C^2)*11//100
    @test (7//10)*3-2==1//10
    @test (1//2)*3+3//5-2==1//10
    @test (1//2)*2-1//5>7//10
    @test (11//20-1//10)*2-1//5==7//10
    @test 6^5*2^2<8^5
    @test (26//25)/36<(17//100)^2
    @test 4+2*(7//8*4+16//8)==15
    @test (5//2)^3<16
    @test 4*60^2*15^2//9==360000
    @test certificate(10000).passes
    @test certificate(-10000).passes
    @test !certificate(1000).passes
    @test (7//10)*6-3>1
end
@testset "Physical wedge trace and scalar exception" begin
    for n in (0,1,2,5),g in (-200.,300.),r in (.4,1.,1.5)
        vals=fourier66(n,g,r;panels=16384)
        @test sum(abs,vals)*sinh(r)/r <= tracecap(n,g,r)+1e-10
    end
    for g in (10000.,-10000.)
        v=fourier66(1,g,1.;panels=65536)
        @test sum(abs,v)*sinh(1.)<=tracecap(1,g,1.)
        @test tracecap(0,g,1.)==1
    end
end
@testset "Fusion ranges and sparse support" begin
    for a=1:24,b=1:24
        @test sum(d->d^(-.6),abs(a-b)+1:2:a+b-1)<=2.5*(a*b)^.2
    end
    edges=[(i,j) for i=1:4 for j=i+1:4]
    counts=zeros(Int,6)
    for mask=1:63
        selected=edges[[!iszero(mask & (1<<(i-1))) for i=1:6]]
        deg=[count(e->v in e,selected) for v=1:4]
        1 in deg && continue
        k=length(selected)
        counts[k]+=1
        if k<=4
            @test maximum(deg)==2
            @test count(==(2),deg)==k
            @test deg[1]==0 || deg[1]==2
        end
    end
    @test counts==[0,0,4,3,6,1]
end
