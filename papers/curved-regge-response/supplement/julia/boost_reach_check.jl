module BoostReach
using Test,LinearAlgebra
"--local-only" in ARGS || include("geometry_reach_check.jl")
include("shape_blocks.jl")
include("shape_derivative.jl")
function endpoint_logs(R)
    # Compare the eigenvalue ratio with the discriminant expressed via area.
    ends=Dict(f=>SH.Port[] for f in R.boundary)
    for d in R.ext, f in facets(d)
        push!(ends[f],d)
    end
    for (f,ports) in ends
        @test length(ports)==2
        d,e=ports
        P,Q=R.H[d],R.H[e]
        h=tr(adj2(P)*Q)/2
        ids=[f[2],f[3],only(setdiff(d,f)),only(setdiff(e,f))]
        M=hcat((R.X[:,i]-R.X[:,f[1]] for i in ids)...)
        V=sum((-1)^(1+j)*M[1,j]*SH.minor3(M[2:4,setdiff(1:4,j)]) for j=1:4)
        a=V*R.A[f]
        @test h^2-a^2==det2(P)*det2(Q)
        g=inv2(R.U[f])*adj2(P)*Q*R.U[f]
        @test iszero(g[1,2]) && iszero(g[2,1])
        @test g[1,1]/g[2,2] in ((h+a)/(h-a),(h-a)/(h+a))
        f==(1,4,5) && @test !iszero(a*h)
    end
    println("paired boundary faces ",length(ends))
end
function ranktest(alt,rev)
    D=reference()
    C=chart(D;reverse_gauge=alt)
    B,v,_,R,J=bare(D,C,alt)
    !alt && !rev && endpoint_logs(R)
    if rev
        R=merge(R,(;sign=-R.sign))
        B=matrix(assemble(R,J))
    end
    b,_,_,A=solve_private(B,v)
    X=zeros(K,length(B),length(b))
    X[b,:]=Matrix{K}(I,length(b),length(b))
    X[v,:]=A
    E=mismatches(R,J,X)
    f=(1,4,5)
    @test f in R.boundary
    L=zeros(K,length(B),6)
    L[b,1:5]=E
    L[J.spin[f],6]=K(1)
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
    T=zeros(K,6,6)
    for j in eachindex(B),(k,x) in B[j]
        T.+=x*Z0[j,:]*transpose(Z0[k,:])
    end
    @test slope.(project(R,J,Z,R.X))==2T
    @test iszero(slope.(project(R,J,Z,ones(K,size(R.X)))))
    dirs=[(i,a) for i in (4,7,8,9,10,11,12,13,14,15,16,17) for a in 1:4]
    @test isdisjoint(first.(dirs),D.parent)
    cols=Vector{K}[]
    joint=zero(R.X)
    column(T)=vcat([T[j,k] for j=1:5 for k=j:5],T[1:5,6])
    for (l,(i,a)) in pairs(dirs)
        v=zero(R.X)
        v[a,i]=K(1)
        joint[a,i]=K(l)
        T1=-slope.(project(R,J,Z,v;reverse_order=alt))
        @test T1==transpose(T1)
        push!(cols,column(T1))
    end
    M=hcat(cols...)
    fullsum=-slope.(project(R,J,Z,joint;reverse_order=!alt))
    @test column(fullsum)==M*K.(1:length(dirs))
    d,U=fieldsolve(M[1:15,1:15],Matrix{K}(I,15,15))
    rev || @test d==K(186259,915211)
    @test M[1:15,1:15]*U==I
    ix=1:20
    d20,V=fieldsolve(M[:,ix],Matrix{K}(I,20,20))
    @test M[:,ix]*V==I
    rev || @test d20==K(919245,873156)
    M
end
@testset "One exterior logarithm with varying feedback at fixed parent" begin
    function both(alt)
        M=vcat(ranktest(alt,false),ranktest(alt,true))
        ix=pivotcolumns(M)
        @test ix==1:40
        d40,V=fieldsolve(M[:,ix],Matrix{K}(I,40,40))
        @test d40==K(228228,541173)
        @test M[:,ix]*V==I
        println("gauge ",alt," stacked minor ",d40)
        M
    end
    @test both(false)==both(true)
end
end