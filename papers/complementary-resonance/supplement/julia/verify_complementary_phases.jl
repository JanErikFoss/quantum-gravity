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
