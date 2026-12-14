using Test, LinearAlgebra

function component(row, name)
    s = split(split(row, ", $name = ")[2], ',')[1]
    parse(Complex{BigFloat}, s)
end

function evaluate_group(rows)
    @test length(rows) == 16
    @test length(unique(match(r"branch = \((.*?)\)", line)[1] for line in rows)) == 16
    field(name) = component.(rows, name)
    actual, target = field("actual"), field("target")
    # The exported exchange already includes its sign.
    @test norm(actual-field("contact")-field("exchange")) < 1e-12*norm(actual)
    @test maximum(abs, field("closure")) < 1e-12
    discrepancy = norm(actual-target)/norm(target)
    aligned = norm(field("aligned")-target)/norm(target)
    cutoff = norm(field("part"))
    Float64.([discrepancy, aligned, cutoff])
end

@testset "Balanced tree and force swap" begin
    root = joinpath(@__DIR__, "..", "data")
    allrows = readlines(joinpath(root, "tree.txt"))
    @test length(allrows) == 48
    values = map((2048, 4096, 8192)) do n
        result = evaluate_group(filter(line -> occursin("(n = $n,", line), allrows))
        println((; n, result))
        result
    end
    for i in 1:2
        @test values[i][1]/values[i+1][1] ≈ 4 rtol=0.01
    end
    for row in readlines(joinpath(root, "swap.txt"))
        # The earlier record includes the eight complex components after each error.
        scalar(name) = parse(Float64, match(Regex(", $name = (?:\\(error = )?([0-9.e+-]+)"), row)[1])
        @test scalar("microscopic") < scalar("bare")
        @test scalar("operator_only") > scalar("source_only") > 200
        if occursin("n = 64,", row)
            @test abs(scalar("hybrid") - scalar("microscopic")) <= scalar("auxiliary")
            @test scalar("hybrid") ≈ 0.139628 atol=1e-6
        end
    end
end
