# Check all retained directions using plain-text matrices and Julia standard libraries.
using DelimitedFiles, LinearAlgebra, Test

function load_delta(path)
    parts = readdlm(path, Float64)
    @test size(parts) == (115, 230)
    return complex.(parts[:, 1:115], parts[:, 116:end])
end

function check_blocks(folder)
    expected = Set([(u, -1.0) for u in (-1.0, 0.0, 0.05, 1.0)])
    union!(expected, [(0.0, v) for v in (-0.5, 0.0, 0.5, 1.0)])
    seen = Set{Tuple{Float64,Float64}}()
    for i in 1:8
        stem = joinpath(folder, "case_$i")
        key = Tuple(vec(readdlm(stem * "_axes.tsv", Float64)))
        push!(seen, key)
        R = readdlm(stem * "_R.tsv", Float64)
        D = readdlm(stem * "_D.tsv", Float64)
        delta = load_delta(stem * "_length.tsv")
        @test size(R) == (96, 19)
        @test size(D) == (19, 19)
        scale = norm(D)
        pullback(s) = [I(19); s * R]
        gap(A, s) = transpose(pullback(s)) * A * pullback(s)
        relative(s) = norm(gap(delta, s) - D) / scale
        # Test the independent mixed block, invisible in the length pullback.
        mixed = norm(delta[20:end, :] * pullback(1)) / scale
        Q = delta[20:end, 20:end]
        model = [D + R' * Q * R  -R' * Q; -Q * R  Q]
        residual = norm(delta - model) / scale
        @test residual < 2e-9
        @test mixed < 1.3e-10
        @test relative(1) < 1.4e-9
        @test 611 < relative(0) < 671
        for s in (0.5, 0.9, 0.99, 1.01)
            @test abs(relative(s) - (1-s)^2 * relative(0)) < 1e-8
        end
        println(key, "  mixed = ", mixed, "  full = ", residual, "  pullback = ", relative(1))
        if key == (0.0, 0.0)
            bulk = load_delta(stem * "_bulk.tsv")
            response = gap(bulk, 1)
            coefficient = dot(D, response) / scale^2
            axis = vec(readdlm(stem * "_axis.tsv", Float64))
            right_error = norm(response - (response * axis) * axis') / scale
            fit_error = norm(response - coefficient * D) / scale
            println("Right projection = ", right_error, "  scalar fit = ", fit_error)
            @test right_error < 5e-10
            @test fit_error ≈ 5.07e-10 atol=1e-11
            @test coefficient ≈ 1.000134235 + 0.001587951im atol=1e-8
            @test norm(bulk[20:end, :] * pullback(1)) / scale ≈ 0.493 atol=0.001
        end
    end
    @test seen == expected
end

if abspath(PROGRAM_FILE) == @__FILE__
    folder = isempty(ARGS) ? joinpath(@__DIR__, "..", "data", "blocks") : only(ARGS)
    @testset "Boundary Hessian blocks" begin
        check_blocks(folder)
    end
end
