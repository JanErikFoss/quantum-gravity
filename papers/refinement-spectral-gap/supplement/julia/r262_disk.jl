module Disk262
export patch, block, states9, matrix9, edges, leaves, ring

struct Patch
    corners::NTuple{3,Int}
    center::Int  # zero denotes a leaf
    children::Vector{Patch}
end
edges(f)=((f[2],f[3]),(f[1],f[3]),(f[1],f[2]))
function patch(depth::Int)
    @assert depth>=0
    next=Ref(3)
    function split(f,k)
        k==0 && return Patch(f,0,Patch[])
        s=(next[]+=1)
        Patch(f,s,[split((i,j,s),k-1) for (i,j) in edges(f)])
    end
    split((1,2,3),depth)
end
leaves(p)=p.center==0 ? [p.corners] : reduce(vcat,leaves.(p.children))
labels(x,f)=map(e->x[e],edges(f))

# A cell provider receives (seam triples x,z in opposite-edge order,
# connector triple y in vertex order) and returns the normalized, unweighted
# tensor on the three shared channel spaces, including zero-length axes.
# The seam maps specify ALL seam labels, including the rim.
function block(cell,p::Patch,x,z,y,N)
    if p.center==0
        X,Z=labels(x,p.corners),labels(z,p.corners)
        w=prod((i+1)*(j+1) for (i,j) in zip(X,Z))^0.25
        return w*cell(X,Z,y)
    end
    a,b,c=y
    result=nothing
    for s=0:N
        A=block(cell,p.children[1],x,z,(b,c,s),N)
        B=block(cell,p.children[2],x,z,(a,c,s),N)
        C=block(cell,p.children[3],x,z,(a,b,s),N)
        if isnothing(result)
            result=zeros(promote_type(eltype(A),eltype(B),eltype(C)),size(A,3),size(B,3),size(C,3))
        end
        # All three internal edges use intrinsic order. No conjugation.
        @views for i in axes(A,3),j in axes(B,3)
            T=transpose(A[:,:,i])*B[:,:,j]
            for k in axes(C,3)
                result[i,j,k]+=(s+1)*sum(T.*C[:,:,k])
            end
        end
    end
    result
end

const State=Dict{Tuple{Int,Int},Int}
tri(a,b,c)=abs(a-b)<=c<=a+b && iseven(a+b+c)
function states9(N)
    states=State[]
    for r in Iterators.product(ntuple(_->0:N,3)...)
        choices=[[(l,h) for l=0:N for h=0:N if tri(r[i],l,h) && tri(r[j],l,h)]
                 for (i,j) in edges((1,2,3))]
        for sectors in Iterators.product(choices...)
            x=State(e=>0 for e in edges((1,2,3)))
            for i=1:3
                x[(i,4)]=r[i]
            end
            for (a,(i,j)) in enumerate(edges((1,2,3)))
                l,h=sectors[a]
                x[(i,a+4)]=x[(j,a+4)]=l
                x[(4,a+4)]=h
            end
            push!(states,x)
        end
    end
    states
end

# For zero rim, multiply a whole patch by sqrt(m+1) at every depth.
# Euler counting leaves (m+1)^2 outside the tensor product on a sphere.
function matrix9(cell,N,m;states=states9(N))
    @assert 0<=m<=N
    p=patch(2)
    [only(block(cell,p,x,z,(m,m,m),N))*sqrt(m+1) for z in states,x in states]
end

function ring(cell,N,m)
    p=patch(1)
    function star(n)
        State(e=>(4 in e ? n : 0) for f in leaves(p) for e in edges(f))
    end
    [only(block(cell,p,star(x),star(z),(m,m,m),N))*sqrt(m+1) for z=0:N,x=0:N]
end
end