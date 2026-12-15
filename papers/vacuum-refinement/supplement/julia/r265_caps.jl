using Test, LinearAlgebra, Random
include("r262_disk.jl")
using .Disk262

# A synthetic disk obeying the ordered strip sign, with positive Gram
# matrices on each base and unconstrained real entries elsewhere.
function mock265(rng)
    grams=Dict{Tuple,Matrix{Float64}}()
    other=Dict{Tuple,Array{Float64,3}}()
    function cell(X,Z,y)
        dims=ntuple(i->length(intersect(abs(X[i]-Z[i]):2:X[i]+Z[i],
            abs(y[mod1(i+1,3)]-y[mod1(i+2,3)]):2:y[mod1(i+1,3)]+y[mod1(i+2,3)])),3)
        0 in dims && return zeros(dims)
        i=findfirst(j->X[j]==Z[j]==0,1:3)
        if isnothing(i)
            return get!(() -> randn(rng,dims),other,(X,Z,y))
        end
        j=mod1(i+1,3)
        @assert X[j]==X[mod1(i+2,3)] && Z[j]==Z[mod1(i+2,3)]
        x,z,b,c=X[j],Z[j],y[j],y[i]
        V=get!(grams,(x,z,b,c)) do
            A=randn(rng,dims[j],dims[j])
            (x==z==0 ? ones(1,1) : (A*A'+I)/4)
        end
        phase=(i==2 && x+z>0) ? (-1)^b : 1
        reshape(V,dims)*(phase/sqrt((x+1)*(z+1)*(b+1)))
    end
    cell
end

# All mirrored test disks have label 2 throughout. The routed cap uses
# only spokes at its apex and zero everywhere else.
function fill265!(x,p,center)
    for f in leaves(p),e in edges(f)
        val=(center==0 || center in e) ? 2 : 0
        @assert get(x,e,val)==val
        x[e]=val
    end
end
function check265()
    rng=Xoshiro(265)
    N=2
    cell=mock265(rng)
    @testset "Exact routed caps and reflected closing" begin
        for j=0:2
            p=patch(j+2)
            x=Dict{Tuple{Int,Int},Int}()
            for child in p.children
                for k=1:3
                    fill265!(x,child.children[k],k==3 ? child.center : 0)
                end
            end
            A,B,C=p.children[1].children
            for b=0:N
                expected=0.0
                for a=0:N
                    R=nothing
                    for c=0:N
                        W=dropdims(block(cell,C,x,x,(b,b,c),N),dims=3)*sqrt(b+1)
                        V=dropdims(cell((2,2,0),(2,2,0),(b,b,c)),dims=3)*sqrt(9*(b+1))
                        @test W≈V^(2^j) atol=1e-10
                        T=block(cell,A,x,x,(b,a,c),N)
                        @test T≈block(cell,B,x,x,(b,a,c),N)
                        r=size(T,3)
                        isnothing(R) && (R=zeros(r,r))
                        for k in axes(T,1)
                            M=T[k,:,:]
                            R.+=(c+1)*(M'*W*M)
                        end
                    end
                    isempty(R) || @test eigmin(Symmetric(R))>=-1e-9*max(1,norm(R))
                    expected+=(a+1)*tr(R^3)/(b+1)
                end
                D=only(block(cell,p,x,x,(b,b,b),N))*sqrt(b+1)
                @test D≈expected rtol=1e-9 atol=1e-10
            end
        end
    end
end
check265()