module Midpoint268
using LinearAlgebra

export pin, midpoint, partitioncounts

"""Project the input of a zero-exterior disk to the empty seam."""
pin(cell)=(X,Z,y)->sum(X)==0 ? cell(X,Z,y) : zero.(cell(X,Z,y))

"""Midpoint law from amplitudes already summed over histories.
Rows index all allowed intermediate states, columns the incoming boundary.
The second transfer is the adjoint of the first.
"""
function midpoint(S,boundary)
    v=S*boundary
    a=norm(v)
    a>0 && isfinite(a) || throw(DomainError(a,"invalid return amplitude"))
    (;probability=abs2.(v/a),logreturn=2log(a))
end

"""Disjoint face counts by region. region(f) returns an integer in 1:n."""
function partitioncounts(faces,x,region,n,g)
    counts=zeros(Int,n)
    for f in faces
        a,b,c=f
        counts[region(f)]+=g((x[(b,c)],x[(a,c)],x[(a,b)]))
    end
    counts
end
end