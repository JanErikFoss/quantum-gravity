include("r286_profile.jl")

struct Bin292
    l::Int
    h::Int
    spoke::Float64
    base::Float64
    center::Float64
end
sq292(d)=(d/(d-1))^2
function Bin292(l,h)
    maximumsum(f)=max(sum(f,l:2:h;init=0.),sum(f,l+1:2:h;init=0.))
    Bin292(l,h,maximumsum(d->d*sq292(d)^2),maximumsum(d->sqrt(d)*sq292(d)),
        sum(d->d*sq292(d)*sqrt(sq292(d)),l:h))
end
function bins292(l,h,k;even=true)
    result=Bin292[]
    while l<=h
        width=even ? max(2,2round(Int,l/(2k))) : max(1,round(Int,l/k))
        right=min(h,l+width-1)
        push!(result,Bin292(l,right))
        l=right+1
    end
    result
end
span292(a,b)=(max(2,a.l-b.h+1,b.l-a.h+1),a.h+b.h-1)
function grid292(k,H)
    s=bins292(2,H-1,k;even=false)
    out=bins292(2,H+H÷2,k)
    idx=[i for (i,o) in enumerate(out) for _=o.l:o.h]
    pushfirst!(idx,1)
    (;s,out,idx)
end
function profile292(a,b,grid;radialcap=.025)
    (;s,out,idx)=grid
    A,B=a.l,b.l
    zmin,zmax=span292(a,b)
    total=0.
    @assert 2<=min(A,B) && max(a.h,b.h)+s[end].h-1<=out[end].h<=4000
    @assert 0<radialcap<=1
    @inbounds for t in s
        S=t.l
        xl,xh=span292(a,t)
        yl,yh=span292(b,t)
        u=0.
        for i=idx[xl]:idx[xh],j=idx[yl]:idx[yh]
            x,y=out[i],out[j]
            X,Y=x.l,y.l
            zl,zh=span292(x,y)
            start=max(zmin,zl)
            stop=min(zmax,zh)
            start>stop && continue
            w=0.
            for k=idx[start]:idx[stop]
                z=out[k]
                Z=z.l
                radial=radialcap^2/den286(A,B,S,X,Y,Z)
                angle=156.0^2/(Float64(A)*B*S*X*Y*Z*max(A*Y,B*X,S*Z))
                w+=z.base*min(radial,angle)
            end
            u+=x.spoke*y.spoke*w^2
        end
        total+=t.center*sqrt(u)*sqrt(sqrt(u))
    end
    v=sq292(A)*sq292(B)
    total*v*sqrt(v)
end
score292(a,b,grid)=cbrt(profile292(a,b,grid)*(a.h*b.h)^1.08)