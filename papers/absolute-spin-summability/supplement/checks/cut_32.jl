@testset "3+2 fixed-width overlap and exact shell certificate" begin
    @test 9//50 < 23//125
    @test 6//25 < 105//424
    a=cut_32_full_width_audit()
    @test a.worst == -59//200
    @test a.checked == 233204
    A=[1,2]; B=[3,4,5]
    U=Dict(zip([cut_edges(A);cut_edges(B)],a.witness.U))
    P=Dict(zip(cut_fast_triples(A,B),a.witness.p))
    b=cut_32_slow_geometry(U,P,a.witness.L;mix=(1//1,1//1),hybrid=true,switch=1//2)
    @test b.power==a.worst
end
