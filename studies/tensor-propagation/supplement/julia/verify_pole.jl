using Test, DelimitedFiles

@testset "Periodic Gaussian poles" begin
    rows = readdlm(joinpath(@__DIR__, "..", "data", "roots.tsv"), Float64; skipstart=1)
    @test size(rows) == (8, 9)
    for branch in (1, 2)
        data = rows[rows[:, 2] .== branch, :]
        @test data[:, 1] ≈ [0.04, 0.02, 0.01, 0.005]
        @test all(<(0), data[:, 4])
        @test maximum(data[:, 5]) < 1e-10
        @test maximum(data[:, 6]) < 1e-8
        @test abs(complex(data[end, 7:8]...)-0.5) < 0.0004
        @test data[end, 9] == 14
        for shifts in (data[:, 3] .- 1, data[:, 4])
            powers = log2.(abs.(shifts[1:end-1] ./ shifts[2:end]))
            println((; branch, powers))
            @test maximum(abs.(powers .- 2)) < 0.05
        end
    end
end
