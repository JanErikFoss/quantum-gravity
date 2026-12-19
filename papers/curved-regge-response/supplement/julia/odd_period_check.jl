module OddPeriod
using Test,LinearAlgebra
"--local-only" in ARGS || include("singleton_check.jl")
include("shape_blocks.jl")
include("slide_period_rank.jl")
using .SlidePeriodRank
const SR=SlidePeriodRank
function resultant(a,b)
    m,n=length(a)-1,length(b)-1
    G=zeros(K,m+n,m+n)
    for j=1:n
        G[j:j+m,j]=a
    end
    for j=1:m
        G[j:j+n,j+n]=b
    end
    fielddet(G)
end
function check()
    D,E,G,S0=polar_data()
    F=edgecase(D,1,2,K(3)/K(5),3)
    Z=chart(F)
    w=private_indices(F,Z)
    H=assemble(F,Z)
    E=E[:,3:5]
    G=G[9:4:17,9:4:17]
    a=pivotcolumns(transpose(E))
    _,T=fieldsolve(transpose(E[a,:]),Matrix{K}(I,3,3))
    function h(d)
        Q=F.V[F.rim]*F.H[d]*F.U[F.rim]
        Q[2,2]/Q[1,1]
    end
    @test (h(F.da),h(F.db))==(K(1),K(720016))
    @test length(varying(H))==18
    V=diagm(K[2,3,5])-G
    function vals(t)
        b,d,S1=reduce_private(matrix(H,t),w)
        M=transpose(T)*(S0-S1)[a,a]*T
        @test E*M*transpose(E)==S0-S1
        B=Matrix{K}(I,3,3)+V*M
        r,Q=fieldsolve(B,Matrix{K}(I,3,3))
        @test !iszero(r)
        L=M*Q
        @test iszero(L[1,2]) && iszero(L[1,3])
        @test B*Q==I
        @test L==transpose(L)
        d*r*K[1,L[2,2],L[2,3],L[3,3]]
    end
    A=hcat(vals.(K.(1:37))...)
    _,P0=fieldsolve(K[K(j)^k for j in 1:5,k in 0:4],transpose(A[:,1:5]))
    @test K[K(j)^k for j in 1:37,k in 0:4]*P0==transpose(A)
    P,N,R,S=eachcol(P0)
    p,q=h(F.da),h(F.db)
    @test !iszero(P[5]) && !iszero(P[1])
    @test !iszero(evalpoly(p,P)) && !iszero(evalpoly(q,P))
    @test !iszero(resultant(P,P[2:5].*K.(1:4)))
    X=scale_certificate([P zeros(K,5,6)],h(F.da),h(F.db))
    M=X[:,8:end]
    for B in (N,S)
        C=zeros(K,30,6)
        for r=0:5
            C[2:26,r+1]=SR.mul(R,SR.mul(SR.powers(B,r)[end],SR.powers(P,5-r)[end]))
        end
        d,Z=fieldsolve([C M],Matrix{K}(I,30,30))
        @test !iszero(d)
        @test [C M]*Z==I
        println("odd determinant ",d)
        B==N && @test d==K(626510,868592)
        @test iszero(fielddet([zeros(K,30,6) M]))
    end
end
@testset "Odd cross moments span the six period classes" check()
end