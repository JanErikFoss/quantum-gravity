using DelimitedFiles, LinearAlgebra, Test

function load_matrix(dir, name)
    row = readdlm(joinpath(dir, "$name.tsv"), Float64)
    n = size(row, 2) ÷ 2
    complex.(row[:, 1:n], row[:, n+1:end])
end

function verify_disk(dir)
    a, b, w, j, gap, separation, difference = load_matrix.(dir,
        ("A", "B", "W", "J", "gap", "separation", "difference"))
    d, v = vec(gap), vec(separation)
    p = dot(v, d)/dot(v, v)
    f = (w/opnorm(w)) \ svd(real(j)).U[:, 1:19]
    edge(x) = f'*(x\f - f)
    scale = norm(edge(a))
    residual(x) = edge(x) - edge(a)
    m = residual(b)
    outer = v*transpose(v)
    response(z) = b + z*difference + z*(1-z)*outer
    mean_floor = norm(d-p*v)/norm(d)
    if basename(dir) == "0.0"
        @test mean_floor ≈ 0.3433 atol=5e-5
        @test norm(residual(response(p)))/scale ≈ 0.2304 atol=5e-5
    end
    for target in (1.0, 0.75, 0.5)
        radius = norm(d)/norm(v)*sqrt(target^2 - mean_floor^2)
        center = response(p)
        linear = center \ (radius*(difference + (1-2p)*outer))
        quadratic = center \ (-radius^2*outer)
        eta = opnorm(linear) + opnorm(quadratic)
        @test eta < 0.042
        projection(x) = dot(m, x)/norm(m)
        coefficients = [projection(residual(center))]
        y = center\f
        previous = zero(y)
        for _ in 1:12
            previous, y = y, -linear*y - quadratic*previous
            push!(coefficients, projection(f'*y))
        end
        tail = opnorm(f)*(norm(linear*y + quadratic*previous) +
                           norm(quadratic*y))/(1-eta)
        phases = cispi.(2 .* (0:8191) ./ 8192)
        values = real.(evalpoly.(phases, Ref(coefficients)))
        correction = (pi/8192)^2 * sum((1:12).^2 .* abs.(coefficients[2:end]))/2
        lower = (minimum(values)-correction-tail)/scale
        z = p + radius*phases[argmin(values)]
        upper = norm(residual(response(z)))/scale
        baseline = norm(m)/scale
        println((geometry=basename(dir), target, lower, upper, baseline))
        @test norm(d-z*v)/norm(d) ≈ target
        @test lower <= upper
        @test target == 1 ? baseline-lower < 1.6e-5 : lower > baseline
        for t in cispi.(2 .* (0:32) ./ 33)
            exact = projection(residual(response(p+radius*t)))
            @test abs(exact-evalpoly(t, coefficients)) <= tail + 1e-10
        end
    end
end

BLAS.set_num_threads(1)
@testset "Constrained two-saddle response" begin
    root = isempty(ARGS) ? joinpath(@__DIR__, "..", "data") : only(ARGS)
    for u in ("-1.0", "0.0", "0.05", "1.0")
        verify_disk(joinpath(root, u))
    end
end
