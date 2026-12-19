module UnrestrictedTrace
using LinearAlgebra
export branch_gram, branch_fraction, packet_factor, packet_map, packet_adjoint

# Each matrix is the E row, sampled in exterior lengths by rows.
# Each column is a probe setting. One branch per reversal pair.
function branch_gram(E,weights)
    all(x->x>=0,weights) || throw(DomainError(weights))
    sum(2*(e'*Diagonal(weights)*e) for e in E)
end

function branch_fraction(E,weights,idx; column=1, signs=2)
    signs in 0:2 || throw(DomainError(signs))
    den=real(branch_gram(E,weights)[column,column])
    den>0 || throw(DomainError(den,"zero leading intensity"))
    signs*sum(weights.*abs2.(E[idx][:,column]))/den
end

# Unitary Fourier transform of the chirped window in one dimension.
# w(t)=pi^(-1/4) exp(-t^2/2), chirp curvature a.
function packet_factor(v,a)
    b=one(a)-im*a
    oftype(float(real(a)),pi)^(-1//4)*exp(-v^2/(2b))/sqrt(b)
end

# Finite cyclic model of the coherent transform. It uses the
# phase of U(X,p) relative to X and all packet locations.
function packet_map(x,w)
    n=length(x)
    length(w)==n || throw(DimensionMismatch())
    F=[cispi(-2*k*l/n)/sqrt(n) for k=0:n-1,l=0:n-1]
    F*[w[l+1]*x[mod1(X+l,n)] for l=0:n-1,X=1:n]
end
function packet_adjoint(Y,w)
    n=length(w)
    size(Y)==(n,n) || throw(DimensionMismatch())
    F=[cispi(-2*k*l/n)/sqrt(n) for k=0:n-1,l=0:n-1]
    z=F'*Y
    [sum(conj(w[l+1])*z[l+1,mod1(j-l,n)] for l=0:n-1) for j=1:n]
end
end