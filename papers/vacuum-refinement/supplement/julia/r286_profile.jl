function den286(a,b,s,x,y,z)
    p=a*y
    q=b*x
    r=s*z
    h=max(q,r)
    k=max(p,r)
    j=max(p,q)
    first,second=0,0
    for v in (a*a*h,y*y*h,b*b*k,x*x*k,s*s*j,z*z*j)
        second=max(second,min(first,v))
        first=max(first,v)
    end
    second
end
function profile286(A,B,S,cap)
    u=0.
    for X=abs(A-S)+1:2:A+S-1,Y=abs(B-S)+1:2:B+S-1
        min(X,Y)==1 && continue
        w=0.
        for Z=max(abs(A-B),abs(X-Y))+1:2:min(A+B,X+Y)-1
            (Z==1 || max(A,B,S,X,Y,Z)<26) && continue
            w+=sqrt(float(Z))*cap[Z]/den286(A,B,S,X,Y,Z)
        end
        u+=X*Y*(cap[X]*cap[Y]*w)^2
    end
    r=sqrt(sqrt(u*(cap[A]*cap[B]*cap[S])^2))
    S*r*r*r
end
function all286(N)
    @assert 15<=N<=127
    cap=[d==1 ? 0. : (d/(d-1))^2 for d=1:2N]
    data=zeros(N,15)
    Threads.@threads :dynamic for B=3:N
        for A=3:min(15,B)
            t=sum(S->profile286(A,B,S,cap),2:N)
            # Exact comparison after allowing for roundoff of all positive terms.
            hi=Rational{BigInt}(t)*(1000001//1000000)
            @assert big(A*B)^27*hi^25<big(27)^75
            data[B,A]=cbrt((A*B)^1.08*t) # diagnostic only
        end
    end
    data
end
if abspath(PROGRAM_FILE)==(@__FILE__)
    d=all286(127)
    for A=3:15
        v,b=findmax(d[:,A])
        println((A,b,v,v*.025))
    end
end
