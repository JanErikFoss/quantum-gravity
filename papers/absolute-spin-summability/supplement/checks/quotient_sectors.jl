@testset "Five distinct points and the line endpoint" begin
    comparable = corner_positive_fixed_audit()
    @test comparable.endpoints == 4^10
    @test maximum(comparable.worst[1:end-1]) == -3//32
    @test comparable.worst[end] == 0
    @test comparable.endpoint_count == 1

    line = corner_line_fixed_margin()
    @test line.endpoint.vertices == 3^10
    @test line.endpoint.signature == fill(3, 10)
    @test line.inside < -3//10
    @test line.outside < 0
    @test line.worst < 0
end

@testset "Strict and saturated three-point quotients" begin
    pair = corner_two_slow_square_endpoint_audit()
    @test length(pair.vertices) == 25
    @test pair.worst == -1//4
    @test corner_strict_triple_full_audit().worst == -1//2
    @test corner_saturated_pair_fixed_width_audit().worst == -1//10
    @test corner_saturated_triple_fixed_width_audit().worst == -397//2000
end
