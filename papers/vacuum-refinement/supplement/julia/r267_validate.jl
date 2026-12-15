using Test, LinearAlgebra, Random
include("r262_disk.jl")
include("r267_response.jl")
using .Disk262, .Response267
function validate267()
    rng=Xoshiro(267)
    @testset "Two generations and tilted disk" begin
        p=patch(2)
        for N=1:3
            for x in states9(N)
                triples=[map(e->x[e],edges(f)) for f in leaves(p)]
                @test count(active,triples)==2count(i->x[(i,4)]>0,1:3)
                @test all(X->active(X,N)==(X[3]>0),triples)
            end
        end
        # Test the leaf insertion on signed local data with full channel axes.
        cache=Dict{Tuple,Array{Float64,3}}()
        function cell(X,Z,y)
            get!(cache,(X,Z,y)) do
                dims=ntuple(i->length(intersect(abs(X[i]-Z[i]):2:X[i]+Z[i],
                    abs(y[mod1(i+1,3)]-y[mod1(i+2,3)]):2:y[mod1(i+1,3)]+y[mod1(i+2,3)])),3)
                randn(rng,dims)
            end
        end
        vals=[2count(i->x[(i,4)]>0,1:3) for x in states9(1)]
        for m=0:1
            D=matrix9(cell,1,m)
            for (s,t) in ((-0.4,0.2),(0.0,0.8),(-Inf,-Inf))
                w(v)=Diagonal([n==0 ? 1.0 : exp(n*v/2) for n in vals])
                @test matrix9(source(cell,active,s;out=t),1,m)≈w(t)*D*w(s)
            end
            R=ring(cell,1,m)
            @test D[vals.==0,vals.==0]≈kron(R,R,R)
        end
    end
    @testset "Signs, degeneracy and response" begin
        for _=1:40
            f=8
            B=randn(rng,7,7)
            S=Matrix(Symmetric(B))
            g=collect(0:6)
            E=eigen(Symmetric(S))
            psi=E.vectors[:,argmax(abs.(E.values))]
            h=0.3
            L,U=bracket(S,g,f,h)
            @test L<=dot(abs2.(psi),g)/f<=U
            keep=g.<=2
            r=opnorm(S[keep,keep])/opnorm(S)
            @test sum(abs2,psi[keep])<=lowmass(r)+1e-12
            D=Diagonal(exp.(-h*g/2))
            @test r<=exp(2h)*opnorm(D*S*D)/opnorm(S)+1e-12
            for t in (-0.3,0.3)
                D=Diagonal(exp.(t*g/2))
                @test dot(abs2.(psi),exp.(t*g))<=(opnorm(D*S)/opnorm(S))^2+1e-12
            end
        end
        # A differentiable symmetric pressure is insufficient for concentration.
        S=[0. 1.;1. 0.]
        for f in (10,100,200)
            g=[0,f]
            @test collect(bracket(S,g,f,0.2))≈[0.5,0.5]
            @test lowmass(0.0)==0.5
            @test opnorm(S*Diagonal([1.,0.]))==opnorm(S)
            @test sum(abs2,([1.,1.]/sqrt(2)).*(g./f.-0.5))≈0.25
        end
    end
end
validate267()