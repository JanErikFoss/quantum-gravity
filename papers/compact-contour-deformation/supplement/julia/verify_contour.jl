using Test

function number(row, field)
    m = match(Regex(field * " = ([-+0-9.eE]+)"), row)
    isnothing(m) && error("Missing $field")
    parse(Float64, only(m.captures))
end

rows(name) = readlines(joinpath(@__DIR__, "..", "data", name * ".txt"))

@testset "Compact contour records" begin
    for (name, count, target) in (("tiles1", 1, 0.944915), ("tiles2", 6, 0.972882))
        tiles = rows(name)
        @test length(tiles) == count
        bounds = map(tiles) do row
            bound = number(row, "condition") * expm1(number(row, "rate_bound"))
            @test bound ≈ number(row, "ratio_bound")
            @test 0 < bound < 1
            bound
        end
        @test maximum(bounds) ≈ target atol=5e-7
    end
    coarse, fine, drift = rows("first")
    @test number(coarse, "amplitude") / number(fine, "amplitude") > 146
    @test number(coarse, "boost_covariance") / number(fine, "boost_covariance") > 75
    @test number(drift, "amplitude") > 30number(fine, "amplitude")
    row = only(rows("second"))
    for (line, target) in ((fine, 0.01953315), (row, 0.03622235))
        a, b = parse.(Float64, match(r"phase = \(([\d.]+), ([\d.]+)\)", line).captures)
        @test b-a ≈ target atol=1e-8
    end
    parts = parse.(Float64, match(r"direct = ([\d.]+) \+ ([\d.]+)im, deformed = ([\d.]+) \+ ([\d.]+)im", row).captures)
    ratio = complex(parts[3:4]...) / complex(parts[1:2]...)
    @test abs(ratio-1) ≈ number(row, "relative_amplitude_difference") rtol=1e-5
end
