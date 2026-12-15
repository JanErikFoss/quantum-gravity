include("r292_boxes.jl")
include("r284_profile.jl")
include("r271_basin.jl")
using .Profile284,.Basin271

function all292(k=24)
    grid=grid292(k,2560)
    old=bins292(31,1279,k;even=false)
    for (bins,x,y) in ((grid.s,2,2559),(grid.out,2,3840),(old,31,1279))
        @assert [i for b in bins for i=b.l:b.h]==collect(x:y)
    end
    @assert all(d->let b=grid.out[grid.idx[d]]; b.l<=d<=b.h end,2:3840)
    pairs=[(i,j) for j=eachindex(old) for i=1:j]
    v=zeros(length(pairs))
    Threads.@threads :dynamic for p=eachindex(pairs)
        i,j=pairs[p]
        a,b=old[i],old[j]
        value=profile292(a,b,grid)
        @assert value>0 && isfinite(value)
        upper=Rational{BigInt}(value)*(1000001//1000000)
        @assert big(a.h*b.h)^27*upper^25<(big(261)//100)^75
        v[p]=cbrt(value*(a.h*b.h)^1.08) # display only
    end
    top=argmax(v)
    i,j=pairs[top]
    println((k,length(pairs),length(grid.s),length(grid.out),old[i].l,old[i].h,old[j].l,old[j].h,v[top]))
    @assert 2610^3+550^3<2620^3
    @assert 488388+394^2+2620^2<2750^2
    idx=[1,2,3,4,4]
    limits=limits284[idx,idx]
    limits[5,5]=275//100
    q=iterateprofile([1,2,3,16,31],limits)
    @assert maximum(q.rows)<982//1000
    next=iteratebound(ntuple(_->big(9)//4,3),4)
    @assert maximum(next)<1//256
    println((Float64(maximum(q.rows)),argmax(q.rows),Float64(maximum(next))))
end
abspath(PROGRAM_FILE)==(@__FILE__) && all292()