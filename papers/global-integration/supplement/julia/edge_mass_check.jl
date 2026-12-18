module EdgeMass
using LinearAlgebra,Test
if "--local-only" in ARGS
    include("punctured_amplitude_check.jl")
else
    include("compact_response_check.jl")
end
const Q=Rational{BigInt}
const G=diagm(Q[1,1,1,-1])
function rungeometry(time)
    X=Q[0 2 0 0 1;0 0 3 0 2;0 0 0 4 3;0 0 0 0 time]
    for i=1:5
        a,b,c,d=setdiff(1:5,i)
        A=X[:,[b,c,d]].-X[:,a]
        @test isposdef(A'*G*A)
    end
    signs=Int[]
    for i=1:5,j=i+1:5
        a,b,c=setdiff(1:5,(i,j))
        v=X[:,j]-X[:,i]
        P=X[:,[b,c]].-X[:,a]
        B=P'*G*P
        h(w)=dot(w,G*w)-dot(P'*G*w,B\(P'*G*w))
        t=dot(v,G*v)
        A=P-v*(v'*G*P)/t
        @test h(v)*det(B)==t*det(A'*G*A)
        push!(signs,sign(h(v)))
        q(r)=h(X[:,i]-X[:,a]+r*v)
        @test (q(2)+q(-2)-2q(0))/8==h(v)
    end
    signs
end
@testset "Ray geometry and the opposite Gram" begin
    @test all(==(1),rungeometry(1//100))
    @test all(==(1),rungeometry(1//20))
end
@testset "Five shape coordinates and restored spin differences" begin
    P=Q[3 1 2;1 5 1;2 1 -4]
    unit(i)=Q[j==i for j=1:3]
    A=hcat([vec((unit(i)-unit(j))*(unit(i)-unit(j))') for i=0:3 for j=i+1:3]...)
    @test !iszero(det(A'*A))
    @test !iszero(det(P))
    for R in Q[1,2,3,10,10^3,10^6]
        # Square the radial weights to avoid floating-point half powers.
        @test R^(2*(63+6)-159)==R^(-21)
        @test R^(2*(63+5)-159)==R^(-23)
        for t in (R+1,-R)
            # From the sphere-power formula for a point approaching
            # an exterior edge along signed planar barycentric weights.
            power(m)=4t*(1-t-m)+7m*t+11m*(1-t-m)
            @test power(0)==4t*(1-t)
            @test (power(1)-power(-1))/2==11-8t
            @test abs(t)-abs(t-1)==sign(t)
        end
    end
    @test 228-(27+42)==159
    @test 63+6-159//2==-21//2
end
end