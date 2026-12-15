module Profile284
export iterateprofile, momentbound, powerup, limits284, starts284

# Use a numerical proposal only to locate an upper rational. Certify by powers.
function powerup(q::Rational,r::Rational)
    q>=0 && r>=0 || throw(DomainError((q,r)))
    iszero(q) && return iszero(r) ? big(1)//1 : big(0)//1
    scale=big(10)^28
    u=ceil(BigInt,scale*BigFloat(q)^BigFloat(r))//scale
    @assert u^denominator(r)>=big(q)^numerator(r)
    u
end
function momentbound(starts,i,e)
    x=starts[i]
    if i==length(starts)
        e>1 || throw(DomainError(e))
        return powerup(1//x,e)*(1+x/(e-1))
    end
    sum(powerup(1//j,e) for j=x:starts[i+1]-1)
end

# Dimension class 1 is the zero connector. Entry [1,1] excludes the trivial leaf.
const starts284=[1,2,3,16]
const limits284=[56 56 56 56; 56 70 104 104; 56 104 120 120; 56 104 120 230].//100

function iterateprofile(starts,limits;depth=4,beta=9//25)
    n=length(starts)
    @assert starts[1:2]==[1,2] && all(diff(starts).>0)
    @assert size(limits)==(n,n) && limits==transpose(limits) && minimum(limits)>=0
    @assert depth>=2 && beta>1//3
    m=big.(limits)
    m[1,1]=powerup(1+m[1,1]^3,1//3)
    I=1:n
    a=[m[i,j]*m[j,k]*m[k,i] for i=I,j=I,k=I]
    a[1,1,1]=1
    p=2beta
    history=[a]
    for _=2:depth
        moments=[momentbound(starts,l,r*(3p-1)) for l=I,r=1:2]
        b=similar(a)
        for k=I,j=I,i=I
            r=min(i,j,k)==1 ? 2 : 1
            t=sum(moments[l,r]*(a[i,j,l]*a[j,k,l]*a[k,i,l])^r for l=I)
            b[i,j,k]=powerup(t,1//r)
        end
        b[1,1,1]=1
        push!(history,b)
        a=b
        p*=2
    end
    @assert p>=1
    h=[powerup(1//d,p-1) for d=starts]
    rows=[a[i,j,k]*h[i]*h[j]*h[k] for i=I,j=I,k=I]
    rows[1,1,1]=0
    (;rows,history,p)
end
end
