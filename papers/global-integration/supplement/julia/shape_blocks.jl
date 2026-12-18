# Shared bare and edge-star blocks for the exact tests from R1491.
include("slide_field.jl")
include("slide_hessian.jl")
include("slide_elimination.jl")
using .SlideField,.SlideHessian,.SlideElimination

function private_indices(D,C)
    v=Int[]
    for ((i,d),(x,y)) in C.frame
        D.o in D.cells[i] && append!(v,[x;y])
    end
    for ((i,f),t) in C.cp
        D.o in D.cells[i] && append!(v,t)
    end
    for (f,i) in C.spin
        D.o in f && push!(v,i)
    end
    sort!(filter!(!iszero,v))
end
function solve_private(A,v)
    b=sort!(unique(j for i in v for j in keys(A[i]) if j ∉ v))
    F=[get(A[i],j,K(0)) for i in v,j in v]
    L=[get(A[i],j,K(0)) for i in v,j in b]
    d,U=fieldsolve(F,L)
    @test !iszero(d)
    @test F*U==L
    b,d,transpose(L)*U,-U
end
function reduce_private(A,v)
    b,d,S,_=solve_private(A,v)
    b,d,S
end
function pivotcolumns(A)
    X=copy(A)
    ix=Int[]
    for j in axes(X,2)
        i=length(ix)+1
        k=findfirst(r->!iszero(X[r,j]),i:size(X,1))
        isnothing(k) && continue
        k+=i-1
        X[i,:],X[k,:]=X[k,:],X[i,:]
        X[i,:].*=inv(X[i,j])
        for q in i+1:size(X,1)
            X[q,:].-=X[q,j].*X[i,:]
        end
        push!(ix,j)
    end
    ix
end
function bare(D,C,alt)
    # Restore the parent with the same 5 exterior interface slots.
    w=length(D.cells)-5
    cells=[D.cells[1:w];[D.parent]]
    ports=Dict{NTuple{4,Int},Vector{Int}}()
    for (i,c) in enumerate(cells),d in SlideHessian.facets(c)
        push!(get!(ports,d,Int[]),i)
    end
    signs=SlideHessian.orientations(cells,ports)
    @test signs[1:w]==D.sign[1:w]
    R=merge(D,(;cells,ports,sign=signs,axial=empty(D.axial),A=filter(p->!(D.o in first(p)),D.A)))
    J=chart(R;reverse_gauge=alt)
    for d in SlideHessian.facets(D.parent)
        i=first(ports[d])
        # Fix the X rotation always on the unchanged side.
        a,b=J.frame[i,d]
        p,q=J.frame[w+1,d]
        if !iszero(a[1])
            @assert iszero(p[1])
            J.frame[i,d]=(p,b)
            J.frame[w+1,d]=(a,q)
        end
    end
    U=zeros(Int,C.n)
    v=Int[]
    for ((i,d),(x,y)) in J.frame
        if i>w
            append!(v,[x;y])
        else
            for (k,l) in zip(vcat(C.frame[i,d]...),[x;y])
                @assert (k==0)==(l==0)
                k==0 || (U[k]=l)
            end
        end
    end
    for ((i,f),t) in J.cp
        if i>w
            append!(v,t)
        else
            for (k,l) in zip(C.cp[i,f],t)
                U[k]=l
            end
        end
    end
    for (f,j) in J.spin
        j==0 || (U[C.spin[f]]=j)
    end
    filter!(!iszero,v)
    @test length(v)==44
    B=matrix(assemble(R,J))
    B,v,U,R,J
end
using .SlideHessian.WingIncidence
const SH=SlideHessian
function reference()
    D=first(edge_lines(develop(edge_limit=true)))
    # Use one fixed old reference normal on every parent face.
    for d in facets(D.parent),f in facets(d)
        ref=facet(f...,first(setdiff(D.parent,f)))
        D.V[f]=inv2(D.U[f])*inv2(D.H[ref])
    end
    D
end
# A finite field has no ordering. Supply the physical signs of τ and 1−τ.
function edgecase(D,p,q,τ,i;split_signs=(1,1))
    @assert split_signs in ((1,1),(1,-1),(-1,1))
    o=D.o
    X=copy(D.X)
    X[:,o]=(1-τ)*X[:,p]+τ*X[:,q]
    absent=facet(p,q,o)
    old(j)=facet(p,q,j)
    paired(j)=facet(p,q,j,o)
    base(j,k)=facet(p,q,j,k)
    off=setdiff(D.parent,[p,q])
    @assert i in off
    seam=paired(i)
    j,k=setdiff(off,i)
    da,db=base(i,j),base(i,k)
    axial=Dict(paired(l)=>facet(p,l,o) for l in off)
    H=copy(D.H)
    for d in keys(D.ports)
        if o in d && !haskey(axial,d)
            H[d]=SH.normal(X,d)
        end
    end
    for l in off
        H[paired(l)]=D.H[l==i ? da : base(i,l)]
    end
    A,P,U,V,flip=copy.((D.A,D.P,D.U,D.V,D.flip))
    for dict in (A,P,U,V,flip)
        delete!(dict,absent)
    end
    for a in D.parent,b in D.parent
        a<b || continue
        f=facet(a,b,o)
        f==absent && continue
        W=SH.plane(X,f)
        if a in off && b in off
            A[f]=root(-det2(W))
            flip[f]=1
            ref=facet(p,a,b,o)
        else
            l=a in off ? a : b
            signed=(p in f ? τ : 1-τ)*D.A[old(l)]
            polarity=split_signs[p in f ? 1 : 2]
            A[f]=polarity*signed
            flip[f]=W.*inv(signed)==SH.I2-2D.P[old(l)] ? 1 : -1
            ref=base(l,first(setdiff(off,l)))
        end
        @assert A[f]^2==-det2(W)
        P[f]=(SH.I2+W.*(flip[f]/A[f])).*inv(K(2))
        U[f]=hcat(P[f][:,1],(SH.I2-P[f])[:,2])
        V[f]=inv2(U[f])*inv2(H[ref])
        if !(a in off && b in off)
            @assert P[f]==(polarity==1 ? SH.I2-D.P[old(l)] : D.P[old(l)])
        end
    end
    rim=axial[seam]
    removed=Set(f for f in D.removed if o ∉ f)
    push!(removed,facet(p,first(off),o))
    merge(D,(;X,H,A,P,U,V,flip,absent,axial,seam,rim,da,db,removed))
end

# Bare mismatch basis of R1492
function slots(F,J,i,d,f,X)
    a,b=SH.halfedge!(SH.Term[],F,J,i,d,f,1)
    applyrow(g)=sum(t*X[u,:] for (u,t) in g)
    applyrow(a),applyrow(b)
end
function mismatches(R,J,X)
    E=Vector{K}[]
    for (k,d) in pairs(facets(R.parent))
        j,i=R.ports[d]
        G=Vector{K}[]
        for (a,f) in pairs(facets(d))
            s=R.sign[i]*R.flip[f]*(-1)^(k+a)
            z,w=slots(R,J,i,d,f,X)
            Z,W=slots(R,J,j,d,f,X)
            push!(G,s==1 ? W-w : Z-z)
        end
        @test pivotcolumns(hcat(G...))==[1]
        push!(E,first(G))
    end
    hcat(E...)
end

# Raw and lifted polar data for comparison with any edge.
function polar_data()
    D=reference()
    C=chart(D)
    b,_,S=reduce_private(matrix(assemble(D,C)),private_indices(D,C))
    B,vb,U,R,J=bare(D,C,false)
    bb,_,Sb,L0=solve_private(B,vb)
    ib=indexin(bb,U[b])
    S0=zeros(K,size(S))
    S0[ib,ib]=Sb
    X=zeros(K,length(B),length(b))
    X[U[b],:]=Matrix{K}(I,length(b),length(b))
    X[vb,ib]=L0
    E=mismatches(R,J,X)
    # Raw polar slots on the 44 internal degrees of freedom.
    X=zeros(K,length(B),44)
    X[vb,:]=Matrix{K}(I,44,44)
    W=zeros(K,44,20)
    for (l,d) in pairs(facets(R.parent))
        h=last(R.ports[d])
        for (j,f) in pairs(facets(d))
            u,v=slots(R,J,h,d,f,X)
            s=R.sign[h]*R.flip[f]*(-1)^(l+j)
            W[:,4(l-1)+j]=s==1 ? v : u
        end
    end
    A0=[get(B[i],j,K(0)) for i in vb,j in vb]
    _,Z=fieldsolve(A0,W)
    @test A0*Z==W
    G=transpose(W)*Z
    for i in 1:5
        ix=4(i-1).+(1:4)
        @test length(pivotcolumns(G[ix,setdiff(1:20,ix)]))==1
    end
    D,E,G,S0
end