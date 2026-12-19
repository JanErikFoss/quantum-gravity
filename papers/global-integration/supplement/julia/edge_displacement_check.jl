module EdgeDisplacement
using Test,LinearAlgebra
const Q=Rational{BigInt}
@testset "Signed ideal extension acts on all four area bivectors" begin
    L=Q(4)
    ell=Q(7,3)
    tau=Q(3,5)
    t=Q(9,5)
    a=Q[0,0,0]; b=Q[L,0,0]; p=Q[t*L,ell,0]
    for q in Q[-1//2,-1//10,-1//10000,1//2,1//10,1//10000], te in (-1,1),
        sig in (-1,1), m in Q[1//10,1//500]
        r=2q/(1+q^2)
        h=te*(1-q^2)/(1+q^2)
        s=2r/(1+r^2)
        c=sig*(1-r^2)/(1+r^2)
        A=s/r
        @test r^2+h^2==s^2+c^2==1
        @test (A-h*(h*A))/abs(r)==abs(s)
        o=tau*b+m/L*Q[0,c,s]
        op=tau*b+m/L*Q[0,c,abs(s)]
        J=diagm(Q[sign(q),sign(q),1])
        for (u,v) in ((a,b),(a,p),(b,p))
            @test J*cross(u-op,v-op)==cross(u-o,v-o)
        end
        @test J*cross(b,p)==cross(b,p)
        # The two positive subareas are compared with their signed planar pieces.
        for u in (a,b)
            Y=cross(p-u,o-u)
            w=abs(Y[3])
            @test w>1
            @test dot(Y,Y)-w^2==(m*s/L)^2*dot(p-u,p-u)
        end
        @test abs(c-sig)*(1+abs(c))==s^2
        @test abs(cross(p-a,o-a)[3])+abs(cross(p-b,o-b)[3])+m*c==L*ell
    end
end
@testset "Translation and powers for the combined normal chart" begin
    for M in (1,19,10685), d=0:3
        # m^(M/2) n^(-(M+9-d)/2) gains n^(-d/2) from strips.
        @test M//2-(M+9-d)//2-d//2==-9//2
    end
end
end
