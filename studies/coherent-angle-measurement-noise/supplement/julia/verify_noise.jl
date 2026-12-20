# Independent of the sphere quadrature. Check the operator polynomial for every
# ordered spin pair, including unequal labels and the one-dimensional spin zero.
using LinearAlgebra, Test

function angular_momentum(twice_spin)
    j = twice_spin / 2
    magnetic = collect(j:-1:-j)
    up = zeros(ComplexF64, twice_spin + 1, twice_spin + 1)
    for (column, m) in enumerate(magnetic)
        column == 1 && continue
        up[column - 1, column] = sqrt((j-m)*(j+m+1))
    end
    return ((up + up') / 2, (up - up') / (2im), Diagonal(magnetic))
end

function single_leg(spin)
    J = angular_momentum(spin)
    u = 1 + spin / 2
    function leakage(a, b)
        first = J[a] * J[b] / u^2
        second = (J[a]*J[b] + J[b]*J[a] + (a == b)*u*I) / (u*(2u+1))
        return second - first
    end
    return J, [leakage(a,b) for a in 1:3, b in 1:3]
end

function pair_floor(u,v)
    return (u+v-1)*(2u+2v-1) / (u^2*v^2*(2u+1)*(2v+1))
end

function check_pair(p,q)
    u, v = 1 + p/2, 1 + q/2
    J, A = single_leg(p)
    K, B = single_leg(q)
    X = sum(kron(J[a], K[a]) for a in 1:3)
    W = sum(kron(A[a,b], B[a,b]) for a in 1:3, b in 1:3)
    predicted = (u*v*I-X)*((u*v+u+v)*I-X) / (u^2*v^2*(2u+1)*(2v+1))
    @test norm(W-W') < 2e-13
    @test norm(W-predicted) < 2e-13
    @test eigmin(Hermitian(W)) ≈ pair_floor(u,v) atol=2e-14
    @test pair_floor(u,v) > 0
end

@testset "Double leakage for ordered pairs, spins 0 to 4" begin
    BLAS.set_num_threads(1)
    for p in 0:8, q in 0:8
        check_pair(p,q)
    end
end
