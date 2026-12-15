include("r262_disk.jl")
include("r269_mirror.jl")
include("r270_cut.jl")
using .Disk262, .Mirror269, .Cut270, Random, Test, LinearAlgebra

function explicit270(cell,N,B)
    p=patch(1)
    triples=vec(collect(Iterators.product(ntuple(_->0:N,3)...)))
    x=Dict(e=>0 for f in leaves(p) for e in edges(f))
    function row(z,u,a)
        out=Dict(zip((edges(p.corners)...,(1,4),(2,4),(3,4)),(z...,u...)))
        all(f->Disk262.tri(Disk262.labels(out,f)...),leaves(p)) || return 0.
        t=block(cell,p,x,out,a,N)
        isempty(t) ? 0. : sqrt(prod(a .+ 1))*only(t)
    end
    keep=[maximum(a)<=B for a in triples]
    full=Matrix{Float64}[]
    kept=Matrix{Float64}[]
    for z in triples
        L=[row(z,u,a) for u in triples,a in triples]
        push!(full,L*L')
        push!(kept,L[:,keep]*L[:,keep]')
    end
    # Remove rows of zero mass after making the two copies of z explicit.
    D=cat(full...;dims=(1,2))
    take=diag(D).!=0
    D[take,take],cat(kept...;dims=(1,2))[take,take]
end

@testset "Nuclear mass and measured correlations" begin
    rng=Xoshiro(1270)
    for N=1:2
        data=randn(rng,ntuple(_->N+1,6)...)
        function cell(X,Z,a)
            dims=ntuple(i->Int(Disk262.tri(Z[i],a[mod1(i+1,3)],a[mod1(i+2,3)])),3)
            fill(data[(Z .+ 1)...,(a .+ 1)...],dims)
        end
        G=gramdisk(cell,N,z->1)
        for B=0:N
            A,K=explicit270(cell,N,B)
            r=mirrorcut(G,1,N,B)
            t=truncation(A,K)
            @test r.norm2≈norm(A)^2
            @test r.kept2≈norm(K)^2
            @test r.relative_error≈t.relative_error atol=1e-13
            @test r.relative_trace_tail≈tr(A-K)/norm(A) atol=1e-13
            @test r.relative_error<=r.relative_trace_tail+1e-12
            @test r.information_bound≈t.information_bound atol=1e-12
            @test t.mutual<=r.information_bound+1e-12
            @test t.variation<=2t.relative_error+1e-12
            @test rank(K)<=(B+1)^3*(2B+1)^3
        end
    end
    for k=1:25
        A=randn(rng,8,3)*randn(rng,3,11)
        t=truncation(A,A)
        @test t.mutual<=t.information_bound+1e-12
        @test t.information_bound<=log(3)+1e-12
    end
end

# Group the joint law of two k-bit strings by *both* previously exposed prefixes.
function conditional270(p,k)
    result=zeros(k)
    for i=1:k
        blocks=Dict{Tuple{Int,Int},Matrix{Float64}}()
        for c in CartesianIndices(p)
            iszero(p[c]) && continue
            x,y=Tuple(c).-1
            M=get!(()->zeros(2,2),blocks,(x>>(k-i+1),y>>(k-i+1)))
            M[1+((x>>(k-i))&1),1+((y>>(k-i))&1)]+=p[c]
        end
        result[i]=sum(sum(M)*information(M) for M in values(blocks))/sum(p)
    end
    result
end
@testset "Fresh information given both prefixes" begin
    rng=Xoshiro(2270)
    for k=1:7
        n=2^k
        copied=zeros(n,n)
        copied[1,1]=copied[n,n]=1
        @test conditional270(copied,k)≈[log(2);zeros(k-1)]
        @test information(copied)≈log(2)
        @test conditional270(Matrix{Float64}(I,n,n),k)≈fill(log(2),k)
        joint=rand(rng,n,n)
        @test sum(conditional270(joint,k))<=information(joint)+1e-12
        @test sum(conditional270(ones(n,n),k))≈0 atol=1e-12
    end
end
