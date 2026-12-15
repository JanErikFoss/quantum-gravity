module Mirror269
using LinearAlgebra
export gramdisk, mirrorstats

const Triple=NTuple{3,Int}
const empty3=(0,0,0)
tri(a,b,c)=abs(a-b)<=c<=a+b && iseven(a+b+c)
# The input is pinned to zero. All shared edge channels are unique if allowed.
allowed(z,a,b)=tri(z,a,b)
rim(z,a)=allowed(z[1],a[2],a[3]) && allowed(z[2],a[1],a[3]) && allowed(z[3],a[1],a[2])

"""Return a memoized double disk. weight is a real per-output-face factor
inserted once between two amplitude copies. cell follows Disk262.block.
Use one closure for each cutoff and weight. T controls accumulation."""
function gramdisk(cell,N,weight; T=Float64)
    cache=Dict{Tuple{Int,Triple,Triple,Triple},T}()
    function gram(j,z,a,b)
        j>=0 || throw(ArgumentError("negative depth"))
        rim(z,a) && rim(z,b) || return zero(T)
        isless(b,a) && return gram(j,z,b,a)
        key=(j,z,a,b)
        haskey(cache,key) && return cache[key]
        total=zero(T)
        if j==0
            if tri(z...)
                # Two copies of the R262 quarter weights.
                total=T(weight(z))*sqrt(prod(i->T(i+1),z))*
                    only(cell(empty3,z,a))*only(cell(empty3,z,b))
            end
        else
            for s=0:N,t=0:N
                choices=ntuple(i->[u for u=0:N if tri(u,a[i],s) && tri(u,b[i],t)],3)
                for (x,y,w) in Iterators.product(choices...)
                    left=gram(j-1,(w,y,z[1]),(a[2],a[3],s),(b[2],b[3],t))
                    iszero(left) && continue
                    mid=gram(j-1,(w,x,z[2]),(a[1],a[3],s),(b[1],b[3],t))
                    iszero(mid) && continue
                    right=gram(j-1,(y,x,z[3]),(a[1],a[2],s),(b[1],b[2],t))
                    total+=(s+1)*(t+1)*left*mid*right
                end
            end
        end
        cache[key]=total
    end
    gram
end

"""Mirrored disk covariance for a product of leaf weights on each side.
G is unweighted, H has one insertion. Pairs a != b retain interference.
Returns unnormalized rim masses and conditional means too."""
function mirrorstats(G,H,j,N; T=Float64)
    triples=collect(Iterators.product(ntuple(_->0:N,3)...))[:]
    dim(a)=prod(x->T(x+1),a)
    sectors=NamedTuple[]
    for z in triples
        corners=filter(a->rim(z,a),triples)
        isempty(corners) && continue
        # Absorb a square root of each corner dimension in each disk.
        g=T[sqrt(dim(a)*dim(b))*G(j,z,a,b) for a in corners,b in corners]
        h=T[sqrt(dim(a)*dim(b))*H(j,z,a,b) for a in corners,b in corners]
        mass=sum(abs2,g)
        iszero(mass) && continue
        mean=dot(g,h)/mass
        push!(sectors,(;z,mass,mean,covariance=sum(abs2,h-mean*g)/mass))
    end
    isempty(sectors) && throw(DomainError(j,"zero return"))
    norm2=sum(s.mass for s in sectors)
    mean=sum(s.mass*s.mean for s in sectors)/norm2
    within=sum(s.mass*s.covariance for s in sectors)/norm2
    between=sum(s.mass*(s.mean-mean)^2 for s in sectors)/norm2
    (;norm2,mean,within,between,covariance=within+between,sectors)
end
end
