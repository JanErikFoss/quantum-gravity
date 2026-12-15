include("r292_boxes.jl")
include("r273_core.jl")
using Test,.Core273
# Independent formula for the same two upper bounds.
function compare292(a,b,s,x,y,z)
    d=(a,b,s,x,y,z)
    opposite=(5,4,6,2,1,3)
    p=[d[i]*d[opposite[i]] for i=1:6]
    h=[d[i]*sqrt(maximum(p[j] for j=1:6 if j!=i && j!=opposite[i])) for i=1:6]
    prod(t->t/(t-1),d)*min(.025/sort(h;rev=true)[2],156/sqrt(prod(Float64,d)*maximum(p)))
end
@testset "Direct profiles and non-singleton groups" begin
    small=grid292(2,10)
    rows=[r for r in cutrows(8) if minimum(r)>0 && max(r[1],r[2])<5]
    m=coreprofile(rows,r->compare292((r.+1)...))
    for (pair,v) in m
        a,b=map(x->Bin292(x+1,x+1),pair)
        @test v<=(1+1e-12)*score292(a,b,small)^3
    end
    for (a,b,t) in ((Bin292(3,4),Bin292(5,7),Bin292(3,6)),
                    (Bin292(60,63),Bin292(65,67),Bin292(61,64)),
                    (Bin292(98,100),Bin292(99,102),Bin292(110,112)))
        h=max(a.h,b.h)+t.h
        grid=(s=[t],out=[Bin292(d,d) for d=2:h],idx=[1;collect(1:h-1)])
        A,B,S=a.h,b.l,t.h
        zmin,zmax=abs(A-B)+1,A+B-1
        total=0.
        for X=abs(A-S)+1:2:A+S-1,Y=abs(B-S)+1:2:B+S-1
            min(X,Y)==1 && continue
            w=0.
            for Z=max(zmin,abs(X-Y)+1):2:min(zmax,X+Y-1)
                Z==1 && continue
                w+=sqrt(Z)*compare292(A,B,S,X,Y,Z)^2
            end
            total+=X*Y*w^2
        end
        @test 0<S*total^.75<=profile292(a,b,grid)
    end
end