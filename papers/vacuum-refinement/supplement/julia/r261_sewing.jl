using Test, LinearAlgebra, Random
include("r254_lift.jl")

function geometry261()
    M=Set([(1,3),(1,4),(2,3),(2,4)])
    F=vec([(i,j,k) for i=1:2,j=3:4,k=5:6])
    for r=2:6
        G,_=lift254(F,loop254(F,1,0),first)
        H,_=lift254(G,loop254(G,1,0),first)
        n=vertex254(F)
        j=vertex254(G)
        for match in (M,Set{Tuple{Int,Int}}())
            sites=Set(j+i for (i,f) in enumerate(G) if isdisjoint(edges254([f]),match))
            old=Set(n+i for (i,f) in enumerate(F) if isdisjoint(edges254([f]),match))
            @test length(sites)==length(H)÷3-2length(match)
            @test length(old)==length(H)÷9-2length(match)
            @test length(H)-3length(sites)-2length(match)==4length(match)
            # Flip all complete disks. Edges on their outside are single
            # channels with both seam labels zero.
            pairs=Dict{Tuple{Int,Int},Int}()
            for (a,b,c) in H
                @test a<=n
                if b in old
                    @test c in sites
                    @test isdisjoint(edges254([(a,b,c)]),match)
                    pairs[(b,c)]=get(pairs,(b,c),0)+1
                end
            end
            @test length(pairs)==3length(old)
            @test all(==(2),values(pairs))
            @test length(unique(last.(collect(keys(pairs)))))==length(pairs)
        end
        F=G
    end
end
@testset "Nine-face disks" begin
    geometry261()
end

# Test the rectangular output lower bound with deliberately tied outside
# sectors. A finite model checks the linear algebra, not physical values.
function mixture261()
    pow(A,n)=reduce(kron,fill(A,n))
    rng=Xoshiro(261)
    for trial=1:6
        K=rand(rng,2,2)
        K=(K+K')/2
        K/=opnorm(K)
        B=reverse(K,dims=(1,2))
        r=zeros(1,8)
        r[1]=0.4
        S=pow(K,6)+pow(B,6)
        L=pow(vcat(pow(K,3),r),2)+pow(vcat(pow(B,3),r),2)
        eig=eigen(Symmetric(S))
        psi=abs.(eig.vectors[:,end])
        @test 1-1e-11<=eig.values[end]<=2+1e-11
        @test norm(L*psi)>eig.values[end]
        for A in (K,B)
            u=abs.(eigen(Symmetric(A)).vectors[:,end])
            p=u[1]^6
            eps=0.4*p/4
            test=pow(vcat(pow(u,3),eps)/sqrt(1+eps^2),2)
            w=pow(u,6)
            bound=0.0
            for i=0:63
                empty=(i%8==0)+(i÷8==0)
                bound+=psi[i+1]*w[i+1]*(1+eps*0.4/u[1]^3)^empty/(1+eps^2)
            end
            @test dot(test,L*psi)>=bound-1e-11
        end
    end
end
@testset "Competing tensor powers" begin
    mixture261()
end