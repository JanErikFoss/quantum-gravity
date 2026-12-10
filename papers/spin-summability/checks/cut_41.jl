@testset "Highest-rate cut charts exhaust the metric order patterns" begin
    plan=cut_41_geometry_plan()
    perms=cut_41_permutations(plan.E)
    canon(U)=minimum(Tuple(U[i] for i in s) for s in perms)
    axis=(0,1,2,3)
    atlas=Set(canon(U) for m in axis for g in axis for h in axis if m<=g<=h
              for U in ((h,h,h,m,g,g),(m,h,h,h,h,g),(m,h,h,h,h,h)))
    for U in Iterators.product(fill(axis,6)...)
        all(begin z=sort([U[i] for i in f]); z[2]==z[3] end for f in plan.f) || continue
        @test canon(U) in atlas
    end
end

@testset "Signed slow basis and full-width 4+1 overlap" begin
    @test 9//100 < 23//250
    P=cut_41_lattice_plan(cut_41_geometry_plan().f)
    U=ntuple(_->1//1,6)
    @test cut_41_slow_lattice(U,ntuple(_->1//1,4),P)==6
    @test cut_41_slow_lattice(U,(0//1,0//1,0//1,1//1),P)==3
    @test cut_41_balanced_audit((1//1,)).worst==-1
    a=cut_41_full_width_audit()
    @test a.worst==-27//200
    @test a.checked==15670
    @test a.witness.slowcount==327//100
end
