using Test

# The original complex coefficients and gaps are stored as real/imaginary pairs.
numbers(line) = parse.(Float64, [m.match for m in eachmatch(r"-?\d+\.\d+(?:e[+-]?\d+)?", line)])
@testset "Fold continuation" begin
    root, circles... = readlines(joinpath(@__DIR__, "..", "data", "fold.txt"))
    x = numbers(root)
    @test x[5]/x[4] < 2e-9
    b, c = hypot(x[6:7]...), hypot(x[8:9]...)
    @test length(circles) == 3
    for row in circles
        r, gap, re, im_part, aa, ab, ba, bb, hard = numbers(row)
        @test max(ab, ba)/min(aa, bb) < 2e-5
        @test hard > 0
        predicted = 4b/3*sqrt(2b/c)*r^1.5
        error = abs(hypot(re, im_part)/predicted - 1)
        println((; r, gap, predicted, error))
        @test error < 0.025
    end
end
