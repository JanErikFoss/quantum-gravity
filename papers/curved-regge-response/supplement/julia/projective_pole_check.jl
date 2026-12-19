module ProjectivePoleCheck

using LinearAlgebra, Test

# The two columns are holomorphic representatives, still unnormalized.
# Compare the imaginary log derivative of the normalized ket-bra
# and the norm phase with the expression in real slope coordinates.
function connection(z, dz, scale)
    col = [one(z), scale * z]
    tangent = [zero(z), scale * dz]
    dot(col, tangent) / real(dot(col, col))
end

@testset "Projective slope at fixed frames" begin
    for a in (0, 1//7, -2//9), b in (0, -1//4, 2//5),
        ε in (0, 1//1024, 1//2, 1), γ in (0, 37//100, -3//2)
        z = complex(big(a), big(b))
        θ(dz) = connection(z, dz, 1) - connection(z, dz, ε)
        slopes = [θ(one(z)), θ(im * one(z))]
        ell = imag.(slopes)
        total = ell + γ * real.(slopes)
        c = (1 - big(ε)^2) / ((1 + abs2(z)) * (1 + big(ε)^2 * abs2(z)))
        @test ell == c * [-imag(z), real(z)]
        @test dot(ell, real.(slopes)) == 0
        @test sum(abs2, total) == (1 + γ^2) * c^2 * abs2(z)
    end
end

end
