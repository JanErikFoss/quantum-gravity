using Test

number(row, field) = parse(Float64, match(Regex(", $field = ([-+0-9.eE]+)"), row)[1])
@testset "Sewn tensor cut" begin
    rows = readlines(joinpath(@__DIR__, "..", "data", "cut.txt"))
    sewn = filter(x -> startswith(x, "REGGE TWO"), rows)
    @test length(sewn) == 7
    for row in sewn
        relative = number(row, "cut")/number(row, "reference") - 1
        @test relative ≈ number(row, "relative") atol=1e-13
        if occursin("precise = true", row)
            @test number(row, "closure") < 5e-16
        end
    end
    fine = filter(x -> occursin("ncos = 5,", x), sewn)
    @test number.(fine, "relative") ≈ [-0.0043471, 0.0111228, 0.00014005] atol=1e-7
    for n in (512, 1024)
        pair = filter(x -> occursin("n = $n,", x) && occursin("ncos = 3,", x), sewn)
        @test length(pair) == 2
        @test abs(number(pair[1], "cut")-number(pair[2], "cut"))/number(pair[1], "reference") < 3.5e-7
    end
    loop = only(filter(x -> startswith(x, "EXACT NATIVE TWO LINE LOOP (n = 1024,"), rows))
    @test number(loop, "closure") < 9e-12
    @test number(loop, "cluster") < 1.2e-11

    # Symmetric local radial integral with a scalar pole below the real axis.
    for width in (big"1e-2", big"1e-4", big"1e-6")
        integral = (log(2+im*width)-log(-2+im*width))/2
        @test abs(integral + im*BigFloat(pi)/2) <= width/2
    end
end
