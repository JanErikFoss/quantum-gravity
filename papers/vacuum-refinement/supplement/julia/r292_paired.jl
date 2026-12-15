module Paired292
export radial292, envelope292, separated292, spoke292, f292

# Rigorous left rectangles for the larger of the two edge integrals
# at either end of a chosen matching. Both integrands decrease.
function radial292(;bins=2048,stop=72)
    @assert bins>=256 && ispow2(bins) && stop==72
    setprecision(BigFloat,160) do
        up(f)=setrounding(f,BigFloat,RoundUp)
        down(f)=setrounding(f,BigFloat,RoundDown)
        scale=BigFloat(1)/bins
        j=zero(BigFloat)
        base=zero(BigFloat)
        for i=0:bins*stop-1
            r=i*scale
            sh=down(()->sinh(r))
            ch=down(()->cosh(r))
            j,base=up() do
                p=i==0 ? one(BigFloat) : cbrt(r/sh)
                j+p*(1+1/ch)*scale,base+p*scale
            end
        end
        # cbrt(3r) <= r for r>=72
        tail=up(()->3*(stop+3)*exp(BigFloat(-stop)/3))
        mass=down(()->BigFloat(pi)^4/30)
        up(()->(;J=8*(j+2tail)/3,small=8*(base+tail),I=mass))
    end
end

f292(d)=min(1.55,d/(d-1))
function envelope292(row;sharp=true)
    a,b,s,x,y,z=row.+1
    P=max(a*y,b*x,s*z)
    prod(d->f292(d)/(d^(sharp ? .5 : 2/3)),(a,b,s,x,y,z))/(sharp ? sqrt(P) : 1.)
end
# Independent parity sums. Dimension one is excluded on every edge.
spoke292(A,S)=sum((f292(x)^4*x^(-5/3) for x=abs(A-S)+1:2:A+S-1 if x>=2);init=0.)
function separated292(A,B,centers)
    zsum=sum(f292(z)^2*z^(-5/6) for z=abs(A-B)+1:2:A+B-1 if z>=2)
    F(a)=sum(f292(s)^3/s*spoke292(a,s)^1.5 for s in centers)
    (A*B)^(-23/75)*f292(A)*f292(B)*sqrt(zsum)*(F(A)*F(B))^(1/6)
end
end