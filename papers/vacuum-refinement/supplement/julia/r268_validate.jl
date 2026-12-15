include("r265_caps.jl")
include("r267_response.jl")
include("r268_midpoint.jl")
using .Response267, .Midpoint268

function bridge268(p,b)
    z=Dict{Tuple{Int,Int},Int}()
    for child in p.children,(i,q) in enumerate(child.children)
        # Outer center is vertex 4, the child center inherits its connector b.
        apex=i==3 ? q.corners[3] : q.corners[1]
        for f in leaves(q),e in edges(f)
            value=apex in e ? b : 0
            @assert get(z,e,value)==value
            z[e]=value
        end
    end
    z
end

function check268()
    rng=Xoshiro(268)
    @testset "Bridge from a fixed connector to zero" begin
        # Flat strip eigenvalues with independent positive empty-face weights.
        function cell(X,Z,y)
            dims=ntuple(i->Int(admit268(Z[i],y[mod1(i+1,3)],y[mod1(i+2,3)])),3)
            if sum(X)>0 || 0 in dims
                return zeros(dims)
            end
            if sum(Z)==0
                return fill((1-0.02y[1])/sqrt(1+y[1]),dims)
            end
            i=findfirst(==(0),Z)
            i===nothing && return zeros(dims)
            n=maximum(Z)
            m=y[mod1(i+1,3)]
            sign=i==2 ? (-1)^m : 1
            fill(sign*(1-0.01n-0.03m)/sqrt((n+1)*(m+1)),dims)
        end
        for b=1:3,j=0:2
            p=patch(j+2)
            z=bridge268(p,b)
            x=Dict(e=>0 for e in keys(z))
            a=only(block(cell,p,x,z,(0,0,0),3))
            v=1-0.01b
            w=1-0.04b
            strip=(1-0.02b)^(3^j-2^j)
            expected=(b+1)*(v^(2^j)*(w^(2^j)*strip)^2)^3
            @test abs(a)≈expected rtol=1e-11
            @test all(z[e]==0 for e in edges(p.corners))
        end
    end
    @testset "Actual midpoint ordering, masks and region sums" begin
        states=states9(1)
        omega=Float64[sum(values(x))==0 for x in states]
        p=patch(2)
        reg=Dict(f=>i for (i,c) in enumerate(p.children) for f in leaves(c))
        counts=reduce(hcat,[partitioncounts(leaves(p),x,f->reg[f],3,active) for x in states])
        cell=mock265(rng)
        for m=0:1
            S=matrix9(cell,1,m)
            law=midpoint(S,omega)
            @test sum(law.probability)≈1
            @test exp(law.logreturn)≈dot(omega,S'*S*omega)
            frozen=matrix9(source(pin(cell),active,0.;out=-Inf),1,m)
            @test norm(frozen)≈norm(ring(cell,1,m)[:,1])^3
            @test norm(S*omega)>norm(frozen)
            for t in (-0.4,0.,0.2)
                tilted=matrix9(source(pin(cell),active,0.;out=t),1,m)
                @test tilted≈Diagonal(exp.(t/2 .* vec(sum(counts,dims=1))))*S*Diagonal(omega)
                @test norm(tilted)^2/exp(law.logreturn)≈dot(law.probability,exp.(t .* vec(sum(counts,dims=1))))
            end
            for i=1:3
                @test dot(counts[i,:],law.probability)≈dot(omega,S'*Diagonal(counts[i,:])*S*omega)/exp(law.logreturn)
            end
        end
        @test_throws DomainError midpoint(zeros(2,2),ones(2))
        # Coherent addition precedes squaring.
        @test midpoint([1. -1.; 1. 1.],ones(2)).probability≈[0.,1.]
    end
    @testset "Even block selection" begin
        for regions=1:6,h=1:4
            totals=fill(3^h,regions)
            excluded=rand(rng,0:1,regions)
            kept=2 .* ((totals.-excluded).÷2)
            @test all(iseven,kept)
            @test all(0 .<= totals.-kept .<= 2)
            for trial=1:3
                v=randn(rng,regions)
                @test prod(v.^kept)>=0
            end
        end
    end
end
admit268(a,b,c)=abs(a-b)<=c<=a+b && iseven(a+b+c)
check268()