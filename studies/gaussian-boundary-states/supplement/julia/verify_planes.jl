# Two independent levels of evidence: analytic inequalities for the binary64
# inputs as exact rationals, and a floating-point reconstruction of the seed.
using DelimitedFiles, LinearAlgebra, Test

J(U) = [-U[37:72,:]; U[1:36,:]]
coordinates(U,V) = (U'*J(U)) \ (U'*J(V))
compression(U,V) = coordinates(U,V)*coordinates(V,U)

# Newton recursion with half-traces. Verify the annihilator directly.
function half_polynomial(C)
    d = size(C,1) ÷ 2
    coeff = [one(eltype(C))]
    residual = one(C)
    for k in 1:d
        residual = C*residual
        push!(coeff, -tr(residual)/(2k))
        residual += last(coeff)*I
    end
    @test iszero(residual)
    # Verify all coefficients of the full characteristic polynomial.
    squared = zeros(eltype(C), 2d+1)
    for i in eachindex(coeff), j in eachindex(coeff)
        squared[i+j-1] += coeff[i]*coeff[j]
    end
    residual = one(C)
    for k in 1:2d
        residual = C*residual
        @test -tr(residual)/k == squared[k+1]
        residual += squared[k+1]*I
    end
    return coeff
end

function exact_test(axis,U,V)
    C = compression(U,V)
    if axis == 1
        f = half_polynomial(C)
        derivative = sum((5-i)*f[i] for i in eachindex(f))
        @test derivative < 0
        @test sum(f) > 0
        println("Axis 1 raw f'(1) = ",Float64(derivative))
    elseif axis == 2
        @test tr(C) > 8
        println("Axis 2 raw trace = ",Float64(tr(C)))
    else
        @test tr((I-C)^2) < 0
        println("Axis 3 raw trace of square = ",Float64(tr((I-C)^2)))
    end
    # Comparison problem: impose the four-step configuration columns at
    # both durations, leaving both phase blocks untouched.
    X = U[:,1:4]
    remove_config(M) = M - X*coordinates(X,M)
    A = remove_config(U[:,5:8])
    B = remove_config(V[:,5:8])
    @test iszero(X'*J(A)) && iszero(X'*J(B))
    reduced = compression(A,B)
    if axis == 1
        f = half_polynomial(reduced)
        value(x) = foldl((a,b) -> a*x+b, f)
        @test value(0) > 0
        @test value(4//5) < 0
        @test value(1) > 0
        println("Axis 1 matched polynomial = ", Float64.(f))
    elseif axis == 2
        @test tr(reduced) > 4
    else
        @test tr((I-reduced)^2) < 0
    end
end

function span(M)
    factor = svd(M)
    @test minimum(factor.S) > 2e-9*maximum(factor.S)
    return factor.U
end

function fit(U)
    A = span(U)
    B = nullspace(J(A)')
    S = [A B]
    polar(M) = sqrt(Symmetric((M'*J(M))'*(M'*J(M))))
    G = Symmetric(S' \ cat(polar(A),polar(B); dims=(1,2)) / S)
    @test isposdef(G)
    @test norm(G*J(G)-J(one(G))) / sqrt(72) < 1e-9
    return sqrt(G)
end

function excess(U)
    X = span(U[:,1:4])
    A = span(U)
    return expm1(opnorm(J(X)-A*(A'*J(X)))^2/4)
end

function verify(folder)
    BLAS.set_num_threads(1)
    for axis in 1:3
        U,V = [readdlm(joinpath(folder,"axis$(axis)_steps$(s).tsv"),Float64) for s in (4,8)]
        @test size(U) == size(V) == (72,8)
        @test all(isfinite,U) && all(isfinite,V)
        # Explicit binary64 conversion: exact tests refer to the parsed numbers.
        exact_test(axis,Rational{BigInt}.(U),Rational{BigInt}.(V))
        A,B = span(U[:,1:4]), span(V[:,1:4])
        distance = opnorm(A*A'-B*B')
        @test distance < 1e-11
        S = fit(U)
        held = excess(S*V)
        @test held ≈ (0.281501206,0.263506260,0.259922401)[axis] atol=1e-7
        @test excess(S*U) < 1e-19
        @test excess(fit(V)*V) < 1e-19
        println("Axis ",axis,": configuration distance ",distance,", held excess ",held)
    end
end

@testset "Duration-dependent Gaussian planes" begin
    verify(isempty(ARGS) ? joinpath(@__DIR__,"..","data") : only(ARGS))
end
