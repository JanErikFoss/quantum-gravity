module Core273
export coreprofile, admissible, cutrows

tri(a,b,c)=abs(a-b)<=c<=a+b && iseven(a+b+c)
admissible(a,b,s,x,y,z)=tri(a,s,x)&&tri(b,s,y)&&tri(a,b,z)&&tri(x,y,z)
# x touches the first corner and the center, y the second and the center.
# The leaf order is opposite-vertex. z is the old base edge.
cutrows(N)=[(a,b,s,x,y,z) for a=0:N for b=0:N for s=0:N for x=0:N for y=0:N for z=0:N
            if a+b+s>0 && admissible(a,b,s,x,y,z)]

"""Return cubed profile by old corner pair. Include every allowed output
and center in the box. entry is an integrated amplitude before quarter weights."""
function coreprofile(rows,entry;beta=.36)
    pairs=Dict{NTuple{5,Int},Float64}()
    for r in rows
        a,b,s,x,y,z=r
        key=(a,b,s,x,y)
        pairs[key]=get(pairs,key,0.)+sqrt((x+1)*(y+1)*(z+1))*abs2(entry(r))
    end
    centers=Dict{NTuple{3,Int},Float64}()
    for ((a,b,s,x,y),v) in pairs
        key=(a,b,s)
        centers[key]=get(centers,key,0.)+v^2
    end
    result=Dict{NTuple{2,Int},Float64}()
    for ((a,b,s),v) in centers
        key=(a,b)
        result[key]=get(result,key,0.)+((a+1)*(b+1))^(3beta)*(s+1)*v^.75
    end
    result
end
end
