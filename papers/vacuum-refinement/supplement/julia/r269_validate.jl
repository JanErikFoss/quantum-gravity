include("r262_disk.jl")
include("r269_mirror.jl")
using .Disk262, .Mirror269, Test, LinearAlgebra, Random

function direct269(cell,j,N,weight)
    p=patch(j)
    es=unique([e for f in leaves(p) for e in edges(f)])
    x=Dict(e=>0 for e in es)
    rim=edges(p.corners)
    inside=setdiff(es,collect(rim))
    triples=vec(collect(Iterators.product(ntuple(_->0:N,3)...)))
    total=firstmoment=joint=diagonal=second=0.
    for z in triples
        states=typeof(x)[]
        for u in Iterators.product(ntuple(_->0:N,length(inside))...)
            out=Dict(zip(vcat(collect(rim),inside),(z...,u...)))
            all(f->Disk262.tri(Disk262.labels(out,f)...),leaves(p)) && push!(states,out)
        end
        isempty(states) && continue
        function entry(out,a)
            t=block(cell,p,x,out,a,N)
            isempty(t) ? 0. : only(t)
        end
        D=[entry(out,a) for out in states,a in triples]
        d=Diagonal([prod(a .+ 1) for a in triples])
        W=[prod(f->weight(Disk262.labels(out,f)),leaves(p)) for out in states]
        prob=abs2.(D*d*D')
        total+=sum(prob)
        if sum(prob)>0
            second+=sum(W'*prob)^2/sum(prob)
        end
        diagonal+=sum(abs2.(D)*d^2*abs2.(D)')
        firstmoment+=sum(W'*prob)
        joint+=dot(W,prob*W)
    end
    total,firstmoment/total,joint/total-(firstmoment/total)^2,diagonal,(joint-second)/total,second/total-(firstmoment/total)^2
end

@testset "Doubled disk versus explicit mirrored amplitudes" begin
    rng=Xoshiro(1269)
    for (N,j) in ((1,1),(2,1),(1,2))
        data=randn(rng,ntuple(_->N+1,6)...)
        function cell(X,Z,a)
            dims=ntuple(i->Int(Disk262.tri(Z[i],a[mod1(i+1,3)],a[mod1(i+2,3)])),3)
            fill(data[(Z .+ 1)...,(a .+ 1)...],dims)
        end
        G=gramdisk(cell,N,z->1)
        for weight in (z->1,z->Int(sum(z)==0),z->(-0.7)^z[1]*exp(0.12z[3]))
            stats=mirrorstats(G,gramdisk(cell,N,weight),j,N)
            mass,mean,cov,incoherent,within,between=direct269(cell,j,N,weight)
            @test mass≈stats.norm2
            @test mean≈stats.mean atol=1e-12
            @test cov≈stats.covariance atol=1e-12
            @test within≈stats.within atol=1e-12
            @test between≈stats.between atol=1e-12
            @test stats.within>=0 && stats.between>=0
            @test !isapprox(mass,incoherent)
            if weight((1,1,0))==1
                @test stats.covariance<=100eps(Float64)^2
            elseif weight((1,1,0))==0
                @test stats.within>0
                @test stats.between>0
            end
        end
    end
end
@testset "Strict witness and disappearing covariance" begin
    @test 9*(18//big(25))^12<1
    # Explicit full-rank amplitude with determinant shrinking to zero.
    lastcov=Inf
    for k=1:8
        D=[1. 0.;1. 2.0^(-k)]
        P=abs2.(D*D')
        P/=sum(P)
        cov=P[1,1]-sum(P[1,:])^2
        @test 0<cov<lastcov
        lastcov=cov
    end
end
