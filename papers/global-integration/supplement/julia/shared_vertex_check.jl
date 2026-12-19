module SharedVertex
using LinearAlgebra,Test
const Q=Rational{BigInt}
const G=diagm(Q[1,1,1,-1])
const V=Q[1 0 0 5//3; 0 1 0 5//3; 0 0 1 5//3; 0 0 0 4//3]
const F=1:4
rest(x...)=setdiff(F,[x...])
pair(u,v)=dot(u,G*v)

function rank_exact(M)
    A=copy(M)
    n=0
    for i in axes(A,2)
        j=findfirst(k->!iszero(A[k,i]),n+1:size(A,1))
        isnothing(j) && continue
        n+=1
        j+=n-1
        A[n,:],A[j,:]=A[j,:],A[n,:]
        for k=n+1:size(A,1)
            iszero(A[k,i]) || (A[k,:]-=A[n,:].*(A[k,i]/A[n,i]))
        end
    end
    n
end
# A unit wedge variation is represented by w perpendicular to the
# spoke axis and the local lift. Each incidence shares one velocity.
function linear_test(Y)
    M=zeros(Q,60,60)
    spokes=[(l,i) for l in F for i in rest(l)]
    ports=[(l,i,j) for l in F for i in rest(l) for j in rest(l) if i<j]
    block(l,i)=4*findfirst(==((l,i)),spokes) .- (3:-1:0)
    n=0
    for (l,i) in spokes
        for a in (V[:,i],Y[l])
            n+=1
            M[n,block(l,i)]=G*a
        end
    end
    for (k,(l,i,j)) in enumerate(ports)
        B=G*hcat(V[:,i],V[:,j],Y[l])
        N=[(-1)^u*det(B[rest(u),:]) for u in F]
        @test pair(N,N)<0
        for u in (i,j)
            n+=1
            M[n,block(l,u)]=G*N
            M[n,48+k]=-1
        end
    end
    for i in F,j in rest(i)
        l,h=rest(i,j)
        n+=1
        M[n,block(l,i)]=G*V[:,j]
        M[n,block(h,i)]=-G*V[:,j]
        Z=V[:,[i,j]]
        a=Z'*G*Y[l]
        @test a==Z'*G*Y[h]
        b=Z*((Z'*G*Z)\a)
        @test pair(b,b)<pair(Y[l],Y[l])
    end
    @test n==60
    rank_exact(M)
end

@testset "Shared spoke equations with zero, one and two simultaneous time folds" begin
    # The choices have rational unit pin normals.
    normals=[Q[4//3,0,0,5//3],Q[0,4//3,0,5//3],
             Q[0,0,4//3,5//3],Q[0,0,0,1]]
    for l in F
        N=normals[l]
        @test pair(N,N)==-1 && iszero(V[:,rest(l)]'*G*N)
    end
    B=V[:,2:4].-V[:,1]
    @test isposdef(Symmetric(B'*G*B))
    for d in Q[0,1,1//5]
        u,v=Q(40),Q(320)
        lift(t)=(3*(t+inv(t))/2+5)/4
        X=Q[lift(u),lift(v),2,d]
        defect=d==1 ? Q(1) : Q(0)
        y=d==1 ? Q[(u-inv(u))/2,(v-inv(v))/2,0,0] : [pair(X,N) for N in normals]
        @test count(iszero,y)==(d==1 ? 2 : d==0 ? 1 : 0)
        for mask in (0,3,5,8,15)
            Y=[X+(pair(X,N)+(-1)^(mask>>(l-1))*y[l])*N for (l,N) in enumerate(normals)]
            @test all(pair(a,a)==pair(X,X)+defect for a in Y)
            @test linear_test(Y)==56
        end
    end
end

@testset "Joint powers before and after the fast width" begin
    @test 4*(4+1)-32//2==4
    @test -15+26//2==-2
    for J in (256,1024,65536), L in 2 .^(0:trailing_zeros(J)), T in (0.1,1.0,3.0)
        B=L/sqrt(J)
        g=T/sqrt(J)
        bound=sqrt(g)*B^4*min(1,B^-3)/sqrt(1+L*g)
        @test bound<=sqrt(L/J)
    end
end
end
