# Supply the directory with the archived Regge driver and its three dependencies.
using LinearAlgebra, Test
include(joinpath(abspath(ARGS[1]),"audit_slab_overlap_regge.jl"))

function affine_slope(X,t,E)
    # Affine dependence of six points, normalized by the last coefficient.
    v=[t...,9,10]
    Z=[ones(eltype(X),1,6); X[:,v]]
    w=zeros(eltype(X),10)
    w[v]=[-(Z[:,1:5]\Z[:,6]);1]
    @test iszero(Z*w[v])
    @test !iszero(w[9]*w[10])
    [-w[i]*w[j]/(w[9]*w[10]) for (i,j) in E]
end

setprecision(BigFloat,384) do
    @testset "Affine normal and direct Regge response" begin
        for label in (:v2,:v7)
            (;P,K,E,q)=pc33_regge_setup(label)
            ext=E[1:end-1]
            a=affine_slope(K.X,P.F.tet,ext)
            b=affine_slope(K.X,P.G.tet,ext)
            n=a-b
            @test !iszero(n)
            # Every infinitesimal displacement of any vertex is annihilated.
            for k in 1:10, d in 1:4
                dq=[2*((i==k)-(j==k))*dot(K.metric[d,:],K.X[:,i]-K.X[:,j]) for (i,j) in ext]
                @test iszero(dot(n,dq))
            end
            H,M,V=[pc_rg_hessian(C,q,E,big"1e-31") for C in (P.base,P.F.cells,P.S.cells)]
            A=M[end,end]
            B=V[end,end]-A
            D=V[1:19,1:19]-V[1:19,end]*transpose(V[end,1:19])/V[end,end]-H[1:19,1:19]
            pred=A*B/(A+B)*BigFloat.(n*transpose(n))
            err=norm(D-pred)/norm(H)
            @test A>0 && B<0 && A+B>0
            @test err<big"1e-47"
            @test norm(D)/norm(H)≈(label==:v2 ? 0.44507049856590847 : 0.23179809096331216) rtol=1e-13
            println(label," residual ",Float64(err),"  |n|^2 = ",sum(abs2,n))
        end
    end
end
