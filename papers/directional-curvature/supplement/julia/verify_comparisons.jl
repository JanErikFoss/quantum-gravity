# Read only the supplied text rows. No eval, saved Julia objects or packages.
using Test, Statistics, LinearAlgebra
rows(name, prefix)=filter(l->startswith(l,prefix*" ("),readlines(joinpath(@__DIR__,"..","data",name*".txt")))
num(s,key)=parse(Float64,split(split(split(s,key*" = ";limit=2)[2],",")[1],")")[1])
vecfield(s,key)=parse.(Float64,split(replace(split(split(s,key*" = [")[2],"]")[1],r"[,;]"=>" ")))
@testset "Geometric and held-out predictions" begin
    g=filter(s->occursin("name = :moving",s),rows("MOVING_NORMALS","GAP"))
    @test length(g)==8
    @test maximum(num(x,"err") for x in g)<1.3e-9
    ext=rows("EXTERNAL_SHAPES","NEW")
    @test length(unique([(num(x,"γ"),num(x,"i")) for x in ext]))==length(ext)==16
    @test all(x->num(x,"err")<num(x,"best"),ext)
    iso=rows("ISOLATED_PREDICTIONS","TEST")
    @test length(unique([(num(x,"γ"),num(x,"j")) for x in iso]))==length(iso)==24
    @test count(x->num(x,"linear")<num(x,"best"),iso)==18
    @test count(x->num(x,"quadratic")<num(x,"best"),iso)==20
    @test all(x->num(x,"quadratic")<num(x,"linear"),iso)
    @test all(x->(num(x,"quadratic")>=num(x,"best"))==(num(x,"j")==9),iso)
    println("Maximum isolated error: ",maximum(num(x,"quadratic") for x in iso))
end
@testset "Attachments and interfaces" begin
    sub=rows("ATTACHMENT_MATRIX","SUBSET")
    @test length(unique([(num(x,"mask"),num(x,"t"),num(x,"γ")) for x in sub]))==length(sub)==64
    @test maximum(num(x,"err") for x in sub)<3e-9
    pairs=filter(x->num(x,"mask") in (3,5,6),sub)
    @test length(pairs)==24
    @test count(x->num(x,"lo") < -1e-9 && num(x,"hi") > 1e-9,pairs)==21
    println("Scalar residuals at 0.3: ",extrema(num(x,"scalar") for x in pairs if num(x,"γ")==0.3))
    acts=rows("ATTACHMENT_ACTIONS","ACTION")
    values=[parse(ComplexF64,replace(split(split(x,"result = ")[2],",")[1]," "=>"")) for x in acts]
    @test length(acts)==2 && imag(values[1])*imag(values[2])<0
    @test maximum(num(x,"err") for x in acts)<7e-11
    # A common complex scalar times any real form gives two collinear rows.
    response = hcat(real.(values), imag.(values))
    distance = minimum(svdvals(response))
    @test distance ≈ 0.027941633 atol=1e-9
    @test distance/sqrt(2) > 0.01975
    println("Distance from the closest rank-one response ", distance)
    joins=rows("CELL_INTERFACES_ANALYTIC","JOIN")
    @test length(joins)==128
    @test all(x->all(==(4),vecfield(x,"ranks")),joins)
    println("Join maxima: ", [maximum(num(x,k) for x in joins) for k in ["err","residual","loss"]])
    cur=rows("CURVED_REFINED","CURVED")
    @test length(cur)==64
    @test count(x->num(x,"raw")>1e-7,cur)==8
    println("Raw, corrected, kernel and action maxima: ",[maximum(num(x,k) for x in cur) for k in ["raw","errA","errK","errS"]])
    @test maximum(num(x,"errS") for x in cur)<1.28e-8
end
@testset "Cubic contributions" begin
    pred=rows("CUBIC_RESPONSE","PRED")
    vals=rows("CUBIC_RESPONSE","CHECK")
    @test length(pred)==length(vals)==3
    for p in pred
        q=only(filter(x->num(x,"mask")==num(p,"mask"),vals))
        c=sum(vecfield(p,"slopes"))+num(p,"cube")
        exact=(4num(q,"ref2")-num(q,"ref1"))/3
        @test c≈num(q,"pred") atol=1e-12
        @test abs(c-exact)<4e-5
        if num(p,"mask")==3
            @test sum(vecfield(p,"slopes"))<0<c
        end
    end
    score=rows("CUBIC_SCORE","SCORE")
    @test length(score)==32
    side=reduce(vcat,[reshape(vecfield(x,"side"),2,2)' for x in score])
    gap=reduce(vcat,[vecfield(x,"gap")' for x in score])
    for m in (side,gap)
        @test all(m[:,2].<m[:,1])
        println("Medians and maxima: ",median(m;dims=1),maximum(m;dims=1))
    end
    @test all(x->allequal(vecfield(x,"signs")),score)
end
@testset "Growing disks" begin
    xs=rows("DISK_SWEEP","GROW")
    targets=Set((n,t) for n in 1:6 for t in (0.0005,0.001,0.002,0.006,0.012,-0.006))
    seen=Set((Int(num(x,"n")),num(x,"target")) for x in xs)
    @test length(xs)==length(seen)==35
    @test setdiff(targets,seen)==Set([(3,0.012)])
    @test all(x->abs(num(x,"peak")/abs(num(x,"target"))-1)<1e-6,xs)
    failures=filter(x->num(x,"ec")>=num(x,"eq"),xs)
    @test length(failures)==1
    @test (num(only(failures),"n"),num(only(failures),"target"))==(3,0.006)
    four=rows("DISK_QUARTIC","FOUR")
    @test length(four)==4
    for f in four
        e=vecfield(f,"errs")
        @test e[4]<minimum(e[1:3])
    end
end
# Recompute fixed-boundary predictions from individual complex records.
complexfield(s,key)=parse(ComplexF64,replace(split(split(split(s,key*" = ";limit=2)[2],",")[1],")")[1]," "=>""))
pairfield(s)=Tuple(parse.(Int,split(split(split(s,"p = (")[2],")")[1],", ")))
@testset "Fixed exterior and second direction" begin
    disk=rows("FIXED_DISK","DISK")
    @test length(disk)==90
    @test maximum(num(x,"ec") for x in disk)<2.18e-6
    R=rows("RING_KERNEL","RING")
    T=rows("RING_TRANSFER","TRANSFER")
    @test length(R)==27 && length(T)==30
    for γ in (0.1,0.3,1.0)
        r=Dict(pairfield(x)=>x for x in R if num(x,"γ")==γ)
        f(i,j)=complexfield(r[(i,j)],"free")
        obs(i,j)=mean(complexfield(x,"actual") for x in T if pairfield(x)==(i,j) && num(x,"γ")==γ)
        for key in ("full","frozen")
            a(i,j)=complexfield(r[(i,j)],key)
            spread=maximum(abs(a(i,j)-a(1,5)) for (i,j) in keys(r))
            mixed=maximum(abs(a(i,j)-a(i,5)-a(1,j)+a(1,5)) for i in 2:3,j in 3:4)
            println(γ," ",key," spread and interaction: ",spread," ",mixed)
            @test mixed>0
        end
        errs=Float64[]
        for i in 2:3,j in 3:4
            change=obs(i,j)-obs(1,5)
            a,b,c=f(i,5),f(1,j),f(1,5)
            err=abs.([f(i,j),a+b-c,inv(inv(a)+inv(b)-inv(c))].-c.-change)/abs(change)
            @test err[1]<3.47e-6 && err[3]<err[2]
            append!(errs,err)
        end
        println(γ," worst relative errors: ",maximum(reshape(errs,3,4);dims=2))
    end
end
