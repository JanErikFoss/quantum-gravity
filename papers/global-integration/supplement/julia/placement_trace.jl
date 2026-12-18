module PlacementTrace
using LinearAlgebra
export channels, pair_matrix, pair_gram, oriented, sector_sum, parent_amplitudes

# sector 1 has positive scalar Hessian for the chosen representative
# sector 2 has negative scalar Hessian. All Gaussian magnitudes belong
# inside the two input rows. Rows of the output are the two orientations.
function pair_matrix(signature::Integer,T=Float64)
    u=cis(T(pi)/4)
    d=Diagonal([u^signature,u^(-signature)])
    d*[u conj(u);conj(u) u]
end
channels(A,signature::Integer=0)=pair_matrix(signature,typeof(real(zero(eltype(A)))))*A
pair_gram(A)=2*(A'*A)

# First combine contributions coherently, including those belonging to
# different components of the same private signature region.
function sector_sum(coeff,signs)
    size(coeff,1)==length(signs) || throw(DimensionMismatch())
    all(s->abs(s)==1,signs) || throw(DomainError(signs))
    [sum(coeff[signs.==s,k];init=zero(eltype(coeff))) for s in (1,-1), k in axes(coeff,2)]
end

# Independent form of the stationary sum, using all real signatures.
function oriented(coeff,signs,sig,eps)
    T=typeof(real(zero(eltype(coeff))))
    vec(transpose(cis.(T(pi)/4*eps*(sig .+ signs)))*coeff)
end

# Inverse control with two independently addressable placement sectors.
function parent_amplitudes(A,sig,w)
    size(A)==(2,2) || throw(DimensionMismatch())
    A\(pair_matrix(sig,typeof(real(zero(eltype(A)))))'*w/2)
end
end