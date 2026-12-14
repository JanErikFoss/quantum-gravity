# Standalone reconstruction of the full-matrix and whitened Gram errors.
using LinearAlgebra, DelimitedFiles, Test

function read_matrix(dir, name)
    a = readdlm(joinpath(dir, "$name.tsv"), Float64)
    n = size(a, 2) ÷ 2
    complex.(a[:, 1:n], a[:, n+1:end])
end

function measure(dir)
    u = read_matrix(dir, "frame")
    f = read_matrix(dir, "exact")
    @test size(f) == (64, 64)
    @test u'*u ≈ I
    rows = readdlm(joinpath(dir, "norms.tsv"), '\t'; skipstart=1)
    map(eachrow(rows)) do row
        name, full, residual, remainder = row
        b = read_matrix(dir, name)
        @test norm(f) ≈ full
        @test norm(b-f) ≈ residual
        # SVD computes the same support as thresholding the squared singular values.
        s = svd(b*u)
        keep = s.S .> 1e-6*maximum(s.S)
        w = u*s.V[:, keep]*Diagonal(1 ./ s.S[keep])
        @test (b*w)'*(b*w) ≈ I
        delta = opnorm((f-b)*w)
        defect = opnorm((f*w)'*(f*w) - I)
        @test defect <= 2delta + delta^2 + 1e-10
        if isfinite(remainder)
            @test residual <= remainder
            @test delta <= remainder*opnorm(w)
        end
        [residual/full, defect, count(keep)]
    end
end

BLAS.set_num_threads(1)
@testset "Six-cell shell reconstruction" begin
    root = isempty(ARGS) ? joinpath(@__DIR__, "..", "data") : only(ARGS)
    @test size(readdlm(joinpath(root, "labels.tsv"))) == (5, 24)
    values = [measure(joinpath(root, string(i))) for i in 1:5]
    targets = [0.683 9.604; 0.0291 0.130; 5.78e-4 0.00217;
               8.49e-6 2.54e-5; 9.40e-8 1.95e-7; 0.128 0.434]
    for k in axes(targets, 1)
        result = reduce((x, y) -> max.(x, y), [v[k] for v in values])
        println(k, " ", result)
        @test all(isapprox.(result[1:2], targets[k, :]; rtol=0.008))
    end
end
