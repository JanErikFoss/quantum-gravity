module Basin271
export cornerprofile, advance, iteratebound

"""Squared ratios of vacuum disk column norms, summed over output rims.
The gramdisk callback must use a nonnegative insertion. Numerical diagnostics
only unless the supplied Gram entries and all omitted tails are enclosed."""
function cornerprofile(G,j,N;T=Float64)
    labels=vec(collect(Iterators.product(ntuple(_->0:N,3)...)))
    o=(0,0,0)
    base=G(j,o,o,o)
    isfinite(base) && base>0 || throw(DomainError(base))
    result=zeros(T,3)
    for a in labels
        k=count(!iszero,a)
        k==0 && continue
        total=sum(z->G(j,z,a,a),labels)
        isfinite(total) && total>=0 || throw(DomainError(total))
        result[k]=max(result[k],prod(x->T(x+1)^2,a)*total/base)
    end
    Tuple(result)
end

"""Upper bounds for the next squared ratios. Exact with rational inputs."""
function advance(r)
    a,b,c=r
    ( (a^2+a*b^2/10)/4,
      (a^2*b+b^2*c/10)/16,
      (b^3+(4//9)*c^3+(4//3)*max(b,c)^3)/64 )
end
function iteratebound(r,n)
    for _=1:n
        r=advance(r)
    end
    r
end
end
