module EdgeTrace
using LinearAlgebra
include("placement_trace.jl")
using .PlacementTrace
export edge_rows, wrong_shell, wall_factor, integrated_model

# Input rows carry the common one-polarity residue without the
# Fresnel phase or the half from the spin integral. Sum coherently.
function edge_rows(residues,signature)
    T=typeof(real(zero(eltype(residues))))
    row=sum(residues,dims=1)/2
    A=[row;row]
    (;oriented=channels(A,signature),gram=pair_gram(A))
end

# Ordinary mixed estimate before small angular interference.
# Fold logarithms and summable symbol weights are external.
function wrong_shell(γ,N,λ)
    min(sqrt(γ*N),sqrt(γ*N/λ))
end

function wall_factor(u,b)
    u>0 && b>0 || throw(DomainError((u,b)))
    # du/u gives 1/(2w) in w=u^2. O(sqrt(w)) survives
    # the squared estimate. Ignore the log gain in the phase.
    u^2*b/u
end

# Model repeated-transfer kernel on [0,w]^2, exact integral.
function integrated_model(w,λ)
    2*(λ*w-log1p(λ*w))/λ^2
end
end