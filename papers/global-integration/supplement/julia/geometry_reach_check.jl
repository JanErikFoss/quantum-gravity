module GeometryReach
using Test,LinearAlgebra
"--local-only" in ARGS || include("separated_phase_check.jl")
include("shape_blocks.jl")
include("shape_derivative.jl")
function ranktest(alt)
    D=reference()
    C=chart(D;reverse_gauge=alt)
    B,v,_,R,J=bare(D,C,alt)
    b,_,S,A=solve_private(B,v)
    X=zeros(K,length(B),length(b))
    X[b,:]=Matrix{K}(I,length(b),length(b))
    X[v,:]=A
    E=mismatches(R,J,X)
    L=zeros(K,length(B),5)
    L[b,:]=E
    _,G=factorize!(deepcopy(B))
    Z=solve!(copy(L),G)
    @test testsolve(B,Z,L)
    full=project(R,J,Z,zero(R.X))
    @test val.(full)==transpose(L)*Z
    @test iszero(slope.(full))
    # Independent derivative check. Length dilation doubles precisely
    # the Hessian entries that contain area rather than spin variations.
    Z0=copy(Z)
    for u in values(J.spin)
        u==0 || (Z0[u,:].=K(0))
    end
    T=zeros(K,5,5)
    for j in eachindex(B),(k,x) in B[j]
        T.+=x*Z0[j,:]*transpose(Z0[k,:])
    end
    @test slope.(project(R,J,Z,R.X))==2T
    @test iszero(slope.(project(R,J,Z,ones(K,size(R.X)))))
    dirs=[(i,a) for i in (4,7,8,9) for a in 1:4]
    @test isdisjoint(first.(dirs),D.parent)
    cols=Vector{K}[]
    joint=zero(R.X)
    for (l,(i,a)) in pairs(dirs)
        v=zero(R.X)
        v[a,i]=K(1)
        joint[a,i]=K(l)
        T1=-slope.(project(R,J,Z,v;reverse_order=alt))
        @test T1==transpose(T1)
        push!(cols,[T1[j,k] for j in 1:5 for k in j:5])
    end
    M=hcat(cols...)
    fullsum=-slope.(project(R,J,Z,joint;reverse_order=!alt))
    @test [fullsum[j,k] for j in 1:5 for k in j:5]==M*K.(1:16)
    d,U=fieldsolve(M[:,1:15],Matrix{K}(I,15,15))
    @test d==K(186259,915211)
    @test M[:,1:15]*U==I
    println("gauge ",alt," geometry minor ",d)
    M
end
@testset "Exterior geometry controls the entire symmetric feedback at fixed parent" begin
    @test ranktest(false)==ranktest(true)
end
end