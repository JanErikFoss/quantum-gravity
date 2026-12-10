using Test

include("budgets.jl")
include("cut_32.jl")
include("cut_41.jl")
include("quotient_sectors.jl")

@testset "Four-point quotient on the common rate grid" begin
    cuts = (1//100, 1//20, 3//20, 7//20, 1//2, 3//5, 13//20, 3//4, 9//10)
    result = corner_saturated_quotient_width_audit(1//1;
        fast_decay=corner_star_gain_fast, mixed_decay=corner_endpoint_mixed,
        strict_decay=corner_strict_quotient_slow_power, interior_cuts=cuts,
        eta_cuts=cuts, slow_limit=1//1)
    expected = [-2//1, -23//25, -1203//2000, -1//4, -1//4,
                -363//1000, -363//1000, -89//2000]
    for k in eachindex(expected)
        @test result.worst[k] == expected[k]
    end
end
