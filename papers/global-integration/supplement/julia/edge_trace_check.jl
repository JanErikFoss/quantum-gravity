module CheckEdgeTrace
using Test, LinearAlgebra
include("edge_trace.jl")
using .EdgeTrace
function check()
    # Compare the coherent formula with a direct sum over both
    # polarities and either sign convention at each angular point.
    g=Complex{BigFloat}[1 2im 1; 3 -im 2; 2im 0 -1; -1 1 0; 5+3im 0 0]
    for m=-11:2:11,mask=0:31
        c=[isodd(mask>>k) ? 1 : -1 for k=0:4]
        y=[sum(g[i,j]*cis(e*big(pi)*(m+s*c[i])/4)/2 for i=1:5,s=(-1,1))
           for e=(1,-1), j=1:3]
        a=edge_rows(g,m)
        @test norm(a.oriented-y)<big"1e-80"
        @test norm(a.gram-y'*y)<big"1e-80"
        @test norm(y[1,:]-cis(m*big(pi)/2)*y[2,:])<big"1e-80"
        @test norm(a.gram-sum(g,dims=1)'*sum(g,dims=1))<big"1e-80"
    end
    @test norm(edge_rows([g;-g],1).gram)==0
    for k=1:40
        J=BigFloat(4)^k
        λ=sqrt(J)
        γ=λ/J
        for h=0:2k
            f(n)=wrong_shell(γ,n,λ)
            n=BigFloat(2)^h
            @test f(n)≈sqrt(n/J)
            @test sum(f(BigFloat(2)^i) for i=0:h)<4sqrt(n/J)
            w=n/J
            p=integrated_model(w,λ)
            @test 0<p<=min(w^2,2w/λ)
            u=sqrt(w)
            for b in (u,u^2,BigFloat(1))
                @test sqrt(p)*u^2*b/w<=sqrt(2/λ)*wall_factor(u,b)
            end
        end
    end
end

# Signed circle coefficient model on a null wall. At zero coefficient
# its derivative can still grow logarithmically. Length entries L have
# homogeneous degree one in the common squared-length scale.
function threshold()
    for c in BigFloat[-1,0,2], k=1:32
        L=BigFloat[1,1,2+c/2]
        A=BigFloat[-1,-1,1]
        w=exp(-BigFloat(k+1))
        gradient=A*(1+log(w))
        @test dot(L,gradient)≈c/2*(1+log(w))
        @test maximum(abs,gradient)≈k
    end
end
@testset "Line pole recombination, opposite threshold and mixed dyadic gain" begin
    setprecision(BigFloat,384) do
        check()
        threshold()
    end
end
end