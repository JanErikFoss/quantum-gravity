using Test
function bank(name, n)
    a=readlines(joinpath(@__DIR__,"..","data",name*".txt"))
    @test length(unique(a))==length(a)==n
    a
end
function val(s,key)
    m=match(Regex("\\b"*key*" = ([-+.0-9eE]+)"),s)
    parse(Float64,m[1])
end
function zval(s,key)
    t=split(split(split(s,key*" = ")[2],",")[1],")")[1]
    parse(ComplexF64,replace(t," "=>""))
end
peak(a,k)=maximum(x->val(x,k),a)
@testset "Two-cut composition and patch transport" begin
    j=bank("RING_INTERFACE",12)
    b=bank("RING_CROSS",12)
    g=bank("RING_GAP",24)
    p=bank("OPEN_PATCH",18)
    a=bank("PATCH_ENVIRONMENTS",54)
    c=bank("PATCH_CUBIC",54)
    i=bank("PATCH_INTERIOR",24)
    key(s)=Tuple(val(s,k) for k in ("n","l","h","γ"))
    grid=Set(Iterators.product(3:5,2:3,(-1e-5,1e-5,1e-4),(0.1,0.3,1.0)))
    @test Set(key.(a))==Set(key.(c))==grid
    @test Set(Tuple(val(s,k) for k in ("p","l","r","γ")) for s in i)==Set(Iterators.product((0.16,-0.12),2:3,4:5,(0.1,0.3,1.0)))
    @test peak(j,"mat")<3.51e-13
    @test peak(j,"rel")<2.27e-11
    @test peak(b,"err")<2.63e-11
    @test peak(g,"err3")<9.08e-12
    @test peak(g,"rawerr")≈0.02665 rtol=0.001
    @test peak(g,"gap2")≈0.001356 rtol=0.001
    @test peak(g,"gap3")≈1.13e-6 rtol=0.01
    @test peak(p,"e")<2.56e-11
    @test peak(a,"err")<3.45e-11
    @test peak(a,"restore")<2.91e-11
    @test peak(a,"naive")≈1.110 rtol=0.001
    @test minimum(x->val(x,"naive"),a)≈0.0771 rtol=0.002
    reported=Dict(key(s)=>val(s,"quad") for s in c)
    for s in a
        q=abs(zval(s,"gap")/zval(s,"observed")-1)
        @test abs(q-reported[key(s)])<1e-10
    end
    @test peak(c,"err")<1.49e-11
    @test peak(c,"quad")≈0.014971 rtol=0.001
    @test peak(c,"residual")≈0.0001681 rtol=0.001
    @test all(s->val(s,"residual")<val(s,"quad"),c)
    @test peak(i,"fresh")<3.39e-11
    @test extrema(val(s,"stale") for s in i)[1]≈0.0172 rtol=0.005
    @test peak(i,"stale")≈0.0744 rtol=0.005
    for (x,k) in [(j,"rel"),(b,"err"),(p,"e"),(a,"err"),(c,"err"),(i,"fresh")]
        println(k," ",peak(x,k))
    end
end
