using Test, LinearAlgebra

# Rational example with a second outgoing channel. Orthogonal components
# that disappear under a premature boundary compression contribute to S'*S.
@testset "Complete intermediate sum" begin
    S=big.([10 0 2 0;0 0 1 3;2 1 0 0;0 3 0 1]).//10
    I0=Matrix{BigInt}(I,4,4)[:,1:2]
    C=S*I0
    G=C'*C
    projected=I0'*S*I0
    @test G==I0'*S^2*I0
    @test det(projected)==0 && projected[1,1]>0 && det(G)>0
    @test G-projected'*projected==C[3:4,:]'*C[3:4,:]
    # Positive scalar normalization cannot keep both diagonal entries
    # once the relative second column vanishes.
    for a=0:8
        t=big(1)//2^a
        Y=C*Diagonal([1,t])
        H=Y'*Y/G[1,1]
        @test H[1,1]==1 && H[2,2]<=t^2
        @test 0<det(H)<=t^2
        @test Diagonal([1,1/t])*H*Diagonal([1,1/t])==G/G[1,1]
    end
end

@testset "All admissible child assignments at small labels" begin
    ok(i,j,k)=abs(i-j)<=k<=i+j && iseven(i+j+k)
    count=zeros(Int,4)
    for a=0:6,b=0:6,c=0:6
        ok(a,b,c) || continue
        for x=0:6,y=0:6,z=0:6
            ok(a,y,z) && ok(b,x,z) && ok(c,x,y) || continue
            occupied=(a+y+z>0)+(b+x+z>0)+(c+x+y>0)
            count[occupied+1]+=1
            if a+b+c>0
                @test occupied>=2
            elseif x+y+z>0
                @test x==y==z && occupied==3
            end
        end
    end
    @test count[1]==1 && count[2]==0 && minimum(count[3:end])>0
    # e <= .5 b^m and t <= 10^(-6m), m=2^(j-5), b=1/1000.
    @test 4//big(10)^18 <= 1//4_000_000
end