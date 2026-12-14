include("test_interference_rank.jl")
function matchmeans(A,B,d,W,J,label)
    F=(W/opnorm(W))\svd(J).U[:,1:rank(J)]
    H=inv(B)
    K(C)=F'*(inv(C)-I)*F
    D=K(B)-K(A)
    L=d*transpose(d)
    g=F'*H*d
    G=g*transpose(g)
    q=transpose(d)*H*d
    alpha=dot(G,D)/dot(G,G)
    w=alpha/(1-alpha*q)
    wC=-dot(L,B-A)/dot(L,L)
    edge(w)=norm(K(B+w*L)-K(A))/norm(K(A))
    spin(w)=norm(B+w*L-A)/norm(A)
    p=inv(1+w)
    @test norm(K(B+w*L)-K(A)-(D-alpha*G))<1e-9
    @test norm(p*d/p-d)<1e-12
    @test norm(p*(1-p)*(d/p)*transpose(d/p)-w*L)<1e-10
    @test edge(w)<=edge(wC)+1e-10
    @test spin(wC)<=spin(w)+1e-10
    @test edge(w)<=edge(0)+1e-10
    @test spin(wC)<=spin(0)+1e-10
    println("MEANS ",(;label,d=norm(d),base=edge(0),best=edge(w),spin_at_edge=spin(w),
        baseC=spin(0),bestC=spin(wC),edge_at_spin=edge(wC),p,sep=norm(d/p),cancel=abs(p)+abs(1-p)))
    # Image of |w-wC| <= |wC| under alpha=w/(1+q*w).
    den=1+2real(wC*q)
    @test den>0
    center=wC/den
    t=alpha-center
    constrained=center+t*min(1,abs(center)/abs(t))
    feasible=constrained/(1-q*constrained)
    @test spin(feasible)<=spin(0)+1e-10
    @test edge(w)-1e-10<=edge(feasible)<=edge(wC)+1e-10
    projected(M,v,k)=norm(svdvals(M-v*(v'*M)/dot(v,v))[k+1:end])
    floors=[projected(D,g,k)/norm(K(A)) for k in 0:5]
    spinfloors=[projected(B-A,d,k)/norm(A) for k in 0:5]
    println("JOINT ",(;label,edge=edge(feasible),spin=spin(feasible),floors,spinfloors))
    # Construct the optimal free rank-one edge update without the mean constraint.
    S=svd(D)
    u=S.U[:,1]
    z=u*sqrt(S.S[1]*conj(dot(conj(u),S.V[:,1])))
    h=(F'*H)\z
    v=h/sqrt(1-transpose(h)*H*h)
    Bstar=B+v*transpose(v)
    @test norm(K(Bstar)-K(B)+z*transpose(z))<1e-9
    @test abs(norm(K(Bstar)-K(A))-norm(S.S[2:end]))<1e-9
    println("FREE ",(;label,spin=norm(Bstar-A)/norm(A),step=norm(v)^2,alignment=abs(dot(g,z))/norm(g)/norm(z)))
end
function means_run(bank,tree)
    @testset "Match first derivative and optimize second" begin
        for u in sort(collect(keys(tree)))
            a,b=tree[u].a,tree[u].b
            d=a.root.mean[end-23:end]-b.root.mean[end-23:end]
            matchmeans(a.C,b.C,d,bank[u].W,bank[u].J,u)
        end
    end
end
if abspath(PROGRAM_FILE)==@__FILE__
    means_run(deserialize.(ARGS[1:2])...)
end