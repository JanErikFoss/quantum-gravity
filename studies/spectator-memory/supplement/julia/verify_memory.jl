# Rebuild the tangent dynamics and compare projected and full impulse responses.
using DelimitedFiles, LinearAlgebra, Test

function matrix(name)
    root = isempty(ARGS) ? joinpath(@__DIR__, "..", "data") : only(ARGS)
    a = readdlm(joinpath(root, "$name.tsv"), Float64)
    n = size(a, 2) ÷ 2
    complex.(a[:, 1:n], a[:, n+1:end])
end

function step(kernel, a)
    inside = axes(a, 1)
    outside = length(inside)+1:size(kernel, 1)
    k = kernel[outside, inside]
    h = kernel[inside, inside]
    response = k / (I - a*h)
    b = kernel[outside, outside] + response*a*transpose(k)
    ((b + transpose(b))/2, response)
end

# Columns are orthonormal in the propagated tangent metric.
whiten(a) = inv(cholesky(Hermitian(I - a*a')).L)
function chain(n, reverse_order)
    a = matrix("input")
    axes4 = matrix("tensor")
    basis = Matrix{ComplexF64}(I, 4, 4)
    kernels = matrix.(["incoming", "bulk8", "bulk16", "last"])
    blocks = Matrix{ComplexF64}[]
    for j in 1:n
        middle = xor(iseven(j), reverse_order) ? 2 : 3
        kernel = kernels[j == 1 ? 1 : j == n ? 4 : middle]
        b, response = step(kernel, a)
        @test opnorm(b) < 1
        w = whiten(b)
        q = qr(w*axes4).Q * Matrix{ComplexF64}(I, 28, 28)
        push!(blocks, q' * w * response * (whiten(a) \ basis))
        a, basis = b, q
    end
    blocks
end

function errors(blocks, rank)
    # Carry all earlier unit impulses as separate groups of four columns.
    full = reduced = Matrix{ComplexF64}(I, 4, 4)
    exact_tail = tail = factor = zeros(ComplexF64, 0, 0)
    worst = 0.0
    for (j, m) in enumerate(blocks)
        returned = m[1:4, 5:end] * (exact_tail - tail)
        for k in 1:4:size(returned, 2)
            worst = max(worst, opnorm(returned[:, k:k+3]))
        end
        full = m*full
        reduced = m*reduced
        j == length(blocks) && break
        inject = m[5:end, 1:4]
        carry = m[5:end, 5:end]
        reach(x) = hcat(inject, carry*x)
        f = svd(reach(factor))
        keep = 1:min(rank, length(f.S))
        v = f.U[:, keep]
        factor = v*Diagonal(f.S[keep])
        project(x) = v*(v'*x)
        tail = project(reach(tail))
        exact_tail = reach(exact_tail)
        reduced[5:end, :] = project(reduced[5:end, :])
    end
    [worst, opnorm((full - reduced)[1:4, :])]
end

BLAS.set_num_threads(1)
@testset "Spectator memory" begin
    a = matrix("input")
    source = matrix("source")
    function gram(blocks)
        y = foldl((x, m) -> m*x, blocks; init=whiten(a)*source)
        y'*y
    end
    @test gram(chain(2, false)) ≈ matrix("gram")
    b, response = step(matrix("direct48"), a)
    direct = whiten(b)*response*source
    expected = ([0.00718213 0.0378993; 7.67312e-9 1.64399e-7; 3.33e-12 6.09e-11],
                [0.00648748 0.0365116; 9.48765e-9 1.64815e-7; 4.96e-12 6.31e-11])
    for reverse_order in (false, true)
        @test gram(chain(4, reverse_order)) ≈ direct'*direct rtol=1e-8
        blocks = chain(64, reverse_order)
        for (i, rank) in enumerate((4, 6, 8))
            result = errors(blocks, rank)
            println((; reverse_order, rank, result))
            target = expected[1 + reverse_order][i, :]
            @test all(isapprox.(result, target; rtol=0.01, atol=3e-13))
        end
    end
end
