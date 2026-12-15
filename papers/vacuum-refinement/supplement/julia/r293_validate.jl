include("r293_sparse.jl")
include("r262_disk.jl")
include("r271_basin.jl")
using .Sparse293,.Disk262,.Basin271,Test,Random,LinearAlgebra

@testset "Uniform vacuum start and sparse propagation" begin
    @test maximum(iteratebound(ntuple(_->big(9)//4,3),4))<1//16
    @test (2//3)*(1//64)/(1-1//64)<1//2
    @test 9*(big(18)//25)^12<1
    for j=8:11
        b=(big(1)//4)^(2^(j-8))
        for corners in Iterators.product(0:3,0:3,0:3)
            sum(corners)>0 || continue
            D=prod(corners.+1)
            live=count(e->any(i->corners[i]>0,e),edges((1,2,3)))
            @test (b^live+(2//3)*b^3)/D<=b^2
        end
    end
    @test logerror293(30,500,6,1e50,1e-50)<-1000
    @test probe293(18,30,6,1e50,1e-50).covupper<-.2
end

# Synthetic admissible cells test connector support, spoke weights and
# integration of all channels against R262. They do not sample the vertex.
function cell293(X,Z,y)
    dims=ntuple(i->length(intersect(abs(X[i]-Z[i]):2:X[i]+Z[i],
        abs(y[mod1(i+1,3)]-y[mod1(i+2,3)]):2:y[mod1(i+1,3)]+y[mod1(i+2,3)])),3)
    x,z,t=maximum(X),maximum(Z),maximum(y)
    if x==z==0
        return fill(1.,dims)
    end
    mag=x!=z ? -.3 : (.4+.025t)
    fill(mag/sqrt((x+1)*(z+1)),dims)
end
@testset "Direct age-two loop projection on pinned open disk" begin
    p=patch(3)
    rim=Set(edges(p.corners))
    E=Set(e for f in leaves(p) for e in edges(f))
    spoke(n)=Dict(e=>(p.center in e ? n : 0) for e in E)
    @test count(==(2),values(spoke(2)))==12
    @test all(e->spoke(2)[e]==0,rim)
    K=[only(block(cell293,p,spoke(x),spoke(z),(0,0,0),4)) for x in (0,2),z in (0,2)]
    @test K[1,1]≈1
    @test K[1,2]≈K[2,1]≈3*.3^12
    @test K[2,2]≈sum((t+1)*(.4+.025t)^12 for t=0:2:4)
    @test det(K)>0
end

@testset "Alternating input and negative controls" begin
    rng=Xoshiro(1293001)
    J=[0. 1.;-1. 0.]
    for n in (2,3,8,64), _=1:10
        M=randn(rng,n,2)
        w=witness293(M)
        P=abs2.(M*J*M')
        P./=sum(P)
        s=w.score
        @test P*ones(n)≈w.marginal
        @test dot(s,P*s)-dot(s,w.marginal)^2≈w.covariance
        @test w.covariance<=-.25+1e-12
        @test maximum(abs,s)<=1
        product=abs2.(M[:,1]*M[:,2]')
        product./=sum(product)
        @test abs(dot(s,product*s)-dot(s,product*ones(n))*dot(s,product'*ones(n)))<1e-12
    end
    @test_throws ArgumentError witness293(ones(4,2))
    # A non-identical pair of maps can hide the signal in this basis.
    H=[1. 1.;1. -1.]/sqrt(2)
    @test abs2.(J*H')./2≈fill(.25,2,2)
end

# Split a disk into the star of its first center and the maximal
# descendant disks that no longer touch it.
function frontier293(p)
    ring=Disk262.Patch[]
    detached=Disk262.Patch[]
    function visit(q)
        if !(p.center in q.corners)
            push!(detached,q)
        elseif q.center==0
            push!(ring,q)
        else
            foreach(visit,q.children)
        end
    end
    foreach(visit,p.children)
    ring,detached
end

@testset "Aging loop sector and off-star outputs" begin
    for a=2:7
        p=patch(a+1)
        ring,off=frontier293(p)
        @test length(ring)==3*2^a
        @test length(off)==3*(2^a-1)
        @test sum(q->length(leaves(q)),off)+length(ring)==3^(a+1)
        @test all(n->count(q->length(leaves(q))==3^n,off)==3*2^(a-1-n),0:a-1)
        # Empty rims propagate zero connectors in order of distance
        # down the tree. Test all new intermediate spoke endpoints.
        known=Set(p.corners)
        for q in sort(off;by=q->maximum(q.corners))
            @test count(in(known),q.corners)>=2
            union!(known,q.corners)
        end
        @test all(q->count(in(known),q.corners)==2,ring)
        @test 1+sum(n->3*2^(a-1-n),0:a-1)==3*2^a-2
    end
    p=patch(4)
    ring,off=frontier293(p)
    active=first(q for q in off if length(leaves(q))==3)
    E=Set(e for f in leaves(p) for e in edges(f))
    loop(n)=Dict(e=>(p.center in e ? n : 0) for e in E)
    # A nonempty row *inside* an unmarked disk, in addition to the loop.
    z=loop(2)
    for e in E
        active.center in e && (z[e]=2)
    end
    value=only(block(cell293,p,loop(2),z,(0,0,0),4))
    ringvalue=sum((t+1)*(.4+.025t)^24 for t=0:2:4)
    @test value≈ringvalue*3*(-.3)^3
    @test value!=0
end