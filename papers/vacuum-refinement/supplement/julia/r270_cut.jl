module Cut270
using LinearAlgebra
export mirrorcut, information, truncation

"""Classical mutual information of nonnegative masses, in nats.
An arbitrary overall normalization cancels."""
function information(masses)
    total=sum(masses)
    total>0 && isfinite(total) && all(>=(0),masses) || throw(DomainError(total))
    p=masses/total
    rows=sum(p,dims=2)
    cols=sum(p,dims=1)
    sum(p[i,j]>0 ? p[i,j]*(log(p[i,j])-log(rows[i])-log(cols[j])) : zero(eltype(p))
        for i in axes(p,1),j in axes(p,2))
end

"""R269 vacuum mirrored disk. G comes from gramdisk with unit insertion.
Keep terms whose corner labels are <= B. Other interior sums are unchanged.
The omitted nuclear mass is exact because each term is a positive outer product."""
function mirrorcut(G,j,N,B; T=Float64)
    0<=B<=N || throw(DomainError(B))
    triples=vec(collect(Iterators.product(ntuple(_->0:N,3)...)))
    norm2=kept2=omitted2=traceall=tail=zero(T)
    for z in triples
        diag=[prod(i->T(i+1),a)*G(j,z,a,a) for a in triples]
        for (i,a) in pairs(triples)
            iszero(diag[i]) && continue
            traceall+=diag[i]
            keepa=maximum(a)<=B
            keepa || (tail+=diag[i])
            for (k,b) in pairs(triples)
                iszero(diag[k]) && continue
                term=prod(x->T(x+1),a)*prod(x->T(x+1),b)*abs2(G(j,z,a,b))
                norm2+=term
                keepb=maximum(b)<=B
                keepa && keepb && (kept2+=term)
                !keepa && !keepb && (omitted2+=term)
            end
        end
    end
    norm2>0 && isfinite(norm2) || throw(DomainError(norm2))
    (;norm2,kept2,relative_error=sqrt(omitted2/norm2),relative_trace_tail=tail/sqrt(norm2),
      information_bound=2log(traceall/sqrt(norm2)))
end

"""Exact normalized errors for independently assembled full and truncated amplitudes."""
function truncation(A,K)
    h=norm(A)
    h>0 && norm(K)>0 || throw(DomainError(h))
    p=abs2.(A/h)
    q=abs2.(K/norm(K))
    (;variation=sum(abs,p-q)/2,relative_error=norm(A-K)/h,
      information_bound=2log(sum(svdvals(A))/h),mutual=information(p))
end
end
