include("r294_probe.jl")
include("r262_disk.jl")
include("r269_mirror.jl")
using .Probe294,.Disk262,.Mirror269,Test,Random,LinearAlgebra

@testset "Fixed local support and pinning" begin
    for m=3:8
        p=patch(m)
        for child=1:3
            address=fill(child,m-3)
            probe=patchprobe(p,address)
            @test length(unique(probe))==length(probe)==39+m-3
            @test isempty(intersect(probe,edges(p.corners)))
            known=Set(p.corners)
            for (i,j) in probe
                @test i in known
                push!(known,j)
            end
            @test length(known)==3+m-3+13
        end
    end
    @test_throws ArgumentError patchprobe(patch(4),Int[])
    @test_throws ArgumentError patchprobe(patch(2),Int[])
end

@testset "Raw alternating return and signal" begin
    rng=Xoshiro(1294001)
    J=[0. 1.;-1. 0.]
    for n in (4,11,60), trial=1:12
        M=randn(rng,n,2)
        M[:,1]./=norm(M[:,1])
        M[1:2,2].=2M[1:2,1]
        a=M[1:2,:]
        G=M'*M
        H=a'*a
        s=alternating(G,H)
        mass=abs2.(M*J*M')./2
        @test s.weight≈sum(mass)
        @test s.marginal≈sum(mass[1:2,:])/sum(mass)
        @test abs(s.joint)<1e-12
        @test s.covariance≈-s.marginal^2
        Z=randn(rng,3,2)
        V=vcat(kron(M,[.6,.8]),Z)
        G[1,1]=1.
        @test gramstep(G,Z'*Z)≈V'*V/sum(abs2,V[:,1])
    end
    @test_throws ArgumentError alternating(ones(2,2),zeros(2,2))
    @test alternating(Matrix{Float64}(I,2,2),.5*Matrix{Float64}(I,2,2)).covariance==0
    @test tailbound(9,1)<tailbound(8,1)
end

@testset "Complex tilted disk at the physical source center" begin
    N=1
    rng=Xoshiro(1294002)
    vals=randn(rng,ntuple(_->N+1,6)...)*.04
    vals[1,1,1,1,1,1]=1
    cell(X,Z,a)=fill(vals[(Z.+1)...,(a.+1)...],1,1,1)
    o=(0,0,0)
    for z in (0.,.001,-.001,.001im,-.001im)
        G=gramdisk(cell,N,x->exp(z*sum(x)/3);T=ComplexF64)
        for j=1:3
            P=G(j,o,o,o)
            R=G(j+1,o,o,o)
            # With zero corners the three spokes share the center label.
            expected=sum((s+1)^2*G(j,(s,s,0),(0,0,s),(0,0,s))^3 for s=0:N)
            @test R≈expected
            @test abs(R/P^3-1)<.5^6/10
        end
    end
    @test exp(.2)<1.25
    @test logprob(10^15,1.,1.)<0
    @test logprob(1,1.,1.)==0
end

@testset "Pinned occupation variance by coefficient extraction" begin
    N=1
    o=(0,0,0)
    # Positive synthetic weights so the occupied triangle has nonzero mass.
    cell(X,Z,a)=fill(sum(Z)+sum(a)==0 ? 1. : .3,1,1,1)
    measure(j,y)=gramdisk(cell,N,z->sum(z)>0 ? y : 1.;T=ComplexF64)(j,o,o,o)
    function stats(j)
        local avg,var
        n=3^j
        roots=cispi.(2 .* (0:n) ./ (n+1))
        samples=[measure(j,y) for y in roots]
        mass=[real(sum(samples.*roots.^(-k)))/(n+1) for k=0:n]
        p=mass/sum(mass)
        avg=sum((0:n).*p)
        var=sum(((0:n).-avg).^2 .*p)
        @test minimum(mass)>-1e-12
        @test mass[1]≈1
        @test var>0
        @test sum(mass)≈real(measure(j,1.))
        sum(mass),avg,var
    end
    P,avg,var=stats(1)
    for j=2:4
        R,nextavg,nextvar=stats(j)
        pin=P^3/R
        @test 0<pin<=1+1e-12
        @test nextavg>=3pin*avg-1e-10
        @test nextvar>=3pin*var-1e-10
        P,avg,var=R,nextavg,nextvar
    end
    @test (1//4)^6/(10*(1-(1//4)^6))<1//40000
end