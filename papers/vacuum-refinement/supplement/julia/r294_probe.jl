module Probe294
using LinearAlgebra
export patchprobe, alternating, gramstep, tailbound, logprob

"""One output edge at each ancestor split and all interior edges of
the selected three-round disk. Uses Disk262.Patch and a child address."""
function patchprobe(p, address)
    result=Tuple{Int,Int}[]
    for k in address
        1<=k<=3 && p.center!=0 || throw(ArgumentError("invalid address"))
        push!(result,(p.corners[1],p.center))
        p=p.children[k]
    end
    function visit(q,depth)
        if depth==0
            q.center==0 || throw(ArgumentError("disk is too deep"))
            return
        end
        q.center!=0 || throw(ArgumentError("disk is too shallow"))
        append!(result,[(i,q.center) for i in q.corners])
        foreach(child->visit(child,depth-1),q.children)
    end
    visit(p,3)
    result
end

"""Squared response relative to two pinned vacuum disks, and the
two-copy probability for the same row event in each disk."""
function alternating(G,H)
    size(G)==size(H)==(2,2) || throw(DimensionMismatch())
    isposdef(Symmetric(G)) || throw(ArgumentError("lost column rank"))
    w=det(G)
    p=tr(G\H)/2
    joint=det(H)/w
    (;weight=w,marginal=p,joint,covariance=joint-p^2)
end

"""Gram step with the zero-spoke rows restored and the orthogonal
positive-center Gram E in child vacuum units. Index 1 is vacuum."""
function gramstep(G,E)
    @assert G[1,1]==1 && size(G)==size(E)==(2,2)
    (G+E)/(1+E[1,1])
end

"""Uniform upper bound for the Gram tail from depth m onwards,
given a certified R293 constant L. Diagnostic floating evaluation."""
function tailbound(m,L)
    @assert m>=8 && L>=1
    b6=exp(-6log(4.)*exp2(m-8))
    (2L)^2*(8/9)*b6/(1-b6)
end

"""Log concentration bound for M occupied test slots. The relative
tilted log gain must be bounded by overhead on the whole real interval."""
function logprob(M,epsilon,overhead;depth=8)
    @assert M>=1 && 0<epsilon<=2 && overhead>=0 && depth>=8
    radius=1/(5*3.0^depth)
    min(0.,log(2.)+overhead-M*epsilon^2*radius^2/8)
end
end