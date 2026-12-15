module Sparse293
using LinearAlgebra
export witness293, logerror293, probe293

"""A counting-basis witness for the normalized alternating product of
the two columns of a real injective map. No tensor square is needed."""
function witness293(M::AbstractMatrix{<:Real})
    size(M,2)==2 || throw(DimensionMismatch())
    F=svd(float.(M))
    length(F.S)==2 && F.S[2]>100eps(eltype(F.S))*F.S[1] ||
        throw(ArgumentError("two numerically independent columns required"))
    u,v=eachcol(F.U)
    marginal=(u.^2 .+ v.^2)./2
    # Rows are marginal times a unit vector in the real Bloch circle.
    q=hcat((u.^2 .- v.^2)./2,u.*v)
    axis=argmax(vec(sum(abs,q;dims=1)))
    score=sign.(q[:,axis])
    (;score,marginal,covariance=-sum(abs2,q'*score))
end

"""Log bound for the global relative norm error. Inputs L >= 1, 0 < l <= 1
are block constants. Returns a diagnostic, not an estimate of those inputs."""
function logerror293(j,k,vertices,L,l)
    @assert j>=8 && k>=0 && vertices>=4 && L>=1 && 0<l<=1
    # exp(t)-1 <= t exp(t) avoids loss at small t.
    z=log(2vertices/3)-exp2(j-8)*log(4.)
    k*(log(4.)+log(L)-log(l))+z+exp(z)
end

"""Two selected loops, with a probe on their last depth levels.
Uses C <= 2. The bound applies to identical ordered local blocks."""
function probe293(depth,j,vertices,L,l)
    @assert 8<=depth<=j
    globalerr=exp(logerror293(j,2,vertices,L,l))
    b=exp(-3log(4.)*exp2(depth-8))
    # Divide both errors by the common lower bound (l/2)^2.
    truncation=(4L/l)^2*(8/3)*b/(1-b)
    (;globalerr,truncation,covupper=-1/4+12*(globalerr+truncation))
end
end