using LinearAlgebra,Test
function core102(a,b,A,B,x,target)
    h=1-(a+b)/4
    p=(b-4h)/(b+4h)
    q=(a-4h)/(a+4h)
    @test 1//2<p<1
    @test a/4+b/3>1 && h>0
    @test (1+p)*A^2==(1+q)*B^2
    G=fill(-p,3,3)
    G[diagind(G)].=1
    @test det(G)<0
    k2=(1-(A//B)^2*(1+p)/2)/(1-p^2)
    @test k2>0
    I3=Matrix{Rational{BigInt}}(I,3,3)
    W=(A//B)*(I3[:,[3,1,2]]-I3)/2
    D=G\I3[:,[2,3,1]]
    @test W'*G*D+D'*G*W==zero(G)
    H=W'*G*W+k2*det(G)*(D'*G*D)
    t=((x//B)^2-3)/6
    @test H==(1-t)*I3.+t
    @test det(H)>0 && abs(t)<1
    @test sum(H)==(x//B)^2
    @test det(W+D)==-det(W-D)
    @test det(W)==0
    c=x//(3B)
    @test (q+c^2)/(1-c^2)==target
    @test 1<p/(1-p)<4target^3-3target
    println((;p,q,k2,t,internal=target,exterior=p/(1-p)))
end
@testset "unequal exterior core" begin
    a,b=big(12)//7,big(25)//13
    core102(a,b,104,105,175,68//49)
    core102(b,a,105,104,156,97//78)
end

# Compute rapidities from squared lengths, separately from their simplified forms.
function axial(a,b)
    p = 2b/(4-a)-1
    q = 2a/(4-b)-1
    c2 = b/(3*(4-b))
    @test 1//2 < p < 1 && 1//2 < q < 1
    (q+c2)/(1-c2), p/(1-p)
end
function matched(gamma, rho)
    # F^2 is the Fourier multiplier on the even doubled-spin lattice.
    [k for k in 0:7 if abs(1+cis(gamma*(3-2count_ones(k))*rho)) < 1e-10]
end
@testset "Fixed-coupling family" begin
    for i in big(1):100, R in (1+i//101,1+101//i,1+i^3//13)
        a,b = 12R/(14R-7),(42R-30)/(14R-7)
        @test 0 < a < b < 3 && a+b < 4
        r0,u0 = axial(a,b)
        s0,_ = axial(b,a)
        @test r0 == 2R-1 && s0 == 1+(R-1)/(10R-7)
        @test 1 < s0 < r0 && 1 < u0 < 4r0^3-3r0
        r,s,u = acosh.(BigFloat.((r0,s0,u0)))
        for gamma in (pi/(3r),-pi/(3r))
            @test matched(gamma,r)==[0,7]
            @test isempty(matched(gamma,s))
            @test 0 < abs(gamma)*u < pi
            rows = ComplexF64[1 1; cis(gamma*u) cis(-gamma*u)]
            @test prod(svdvals(rows)) ≈ 2abs(sin(gamma*u)) rtol=1e-10
        end
    end
    @test (3*44+3*8-9+1)÷2 - (30+12+1+1) == 30
end

# Reconstruct the axial lift explicitly. Conjugating the inverse swaps
# the rapidities while preserving the compact half-turn. This is an
# aligned-axis model, not the full seam contraction.
@testset "Lift signs, offsets and destructive interference" begin
    a,b = 12//7,25//13
    r0,u0 = axial(a,b)
    s0,_ = axial(b,a)
    r,s,u = acosh.(Float64.((r0,s0,u0)))
    gamma = pi/(3r)
    for rho in (r,s), mask in 0:7
        step = 1.0 + 0im
        for j in 0:2
            g = Diagonal([im*exp(rho/2),-im*exp(-rho/2)])
            @test det(g) ≈ 1
            h = isodd(mask >> j) ? inv(g') : g
            z = h[1,1]
            step *= z/abs(z) * cis(gamma*log(abs(z)))
        end
        @test step^2 ≈ -cis(gamma*rho*(3-2count_ones(mask)))
        @test abs((-step)^2-step^2) < 1e-13
        # An alternating weight on allowed labels changes the selection.
        if rho==r && mask in (0,7)
            @test abs(1-step^2)<1e-12
            @test abs(1+step^2)>1.99
        end
    end
    P = ComplexF64[1 1; cis(gamma*u) cis(-gamma*u)]
    cancelled = P*[1,-1]
    @test iszero(cancelled[1]) && abs(cancelled[2]) > 1e-3
    @test rank(ones(2,2)) == 1
    for t in range(0,2pi,length=101)
        x = [1,cis(t)]
        @test norm(P*x)+1e-12 >= sqrt(2-2abs(cos(gamma*u)))*norm(x)
    end
end

using Random, Test
function checkangular()
    rng=Xoshiro(982)
    for r in (0.,1e-9,0.25,6.,20.), n in (1,2,6,18), i in 1:20
        a,b,p=rand(rng,3)
        q=p/(p+(1-p)*exp(-2r))
        A,B,C,D=cis.(2pi*rand(rng,4)).*sqrt.([(1-a)*(1-p),a*p,(1-b)*(1-q),b*q])
        u,v=A*C,B*D
        h=max(abs2(sqrt(u)+sqrt(v)),abs2(sqrt(u)-sqrt(v)))
        t=2asin.(sqrt.([a,b,p,q]))
        f(z)=((A+B*z)*(C+D*conj(z)))^n
        avg=sum(f(cis(2pi*k/(n+1))) for k in 0:n)/(n+1)
        coef=sum(binomial(n,k)^2*u^(n-k)*v^k for k in 0:n)
        @test abs(avg-coef)<2e-14
        @test abs(coef)<=h^n+2e-14
        @test h<=cos((maximum(t)-minimum(t))/2)+2e-14
    end
    # Equal probabilities, phase difference 0 or pi.
    for (phase,target) in ((1.,1.),(-1.,.5))
        u,v=0.25+0im,0.25*phase+0im
        @test max(abs2(sqrt(u)+sqrt(v)),abs2(sqrt(u)-sqrt(v))) ≈ target
    end
end

@testset "Angular coefficient including the zero-boost phase control" begin
    checkangular()
end
