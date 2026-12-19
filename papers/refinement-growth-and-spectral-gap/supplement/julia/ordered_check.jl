# Independent ordered fixed-point upper iteration. No production includes.
using Test
const D=Int128(10)^10
const Q=big(1)//D
up(x)=Int128(ceil(BigInt,x*D))
function rootup(x)
    # Positive fourth root, bracket by binary search.
    l=big(0); h=big(1000)*D
    u=big(D)^4*numerator(x)
    v=denominator(x)
    while h-l>1
        mid=(h+l)÷2
        mid^4*v>=u ? (h=mid) : (l=mid)
    end
    @assert l^4*v<u<=h^4*v
    h//big(D)
end
function ordered_leaf511(n)
    @assert 32<=n<=64
    # Independent transcription of J, K and N (thousandths).
    path=[490,610,409,400,375,376,358,367,361,375,380,393,403,415,425,436,
          447,458,468,479,489,499,509,519,529,538,547,557,566,575]
    spectator=[490,610,252,263,273,283,293,319,344,369,394,419]
    multi=([427,403],[510,477,444,472,464],[655,676,560,600,582,551,578,577,566],
           [763,673,686,708,728,661,682,700,689,639,660,686,684,673],
           [912,974,740,827,771,767,791,798,816,732,796,785,805,797,711,806,758,791,792,780],
           [1014,891,930,943,987,857,873,916,870,822,879,885,897,913,826,894,897,
            888,910,904,831,857,912,859,896,900,887])
    f=fill(D,n,n,n)
    inv=[rootup(1//i^3) for i=1:n]
    pos=[rootup(i^3//1) for i=1:n]
    for k=1:n,j=1:n,i=1:n
        h=max(i,j,k)
        h==1 && continue
        l=min(i,j,k)
        m=i+j+k-h-l
        if m==1
            c=max(h<=31 ? path[h-1] : 400,h<=13 ? spectator[h-1] : 400)
            f[i,j,k]=up(c*inv[h]/1000)
        else
            c=h<=7 ? multi[h-1][m*(m-1)÷2+l-1] : 620
            f[i,j,k]=cld(D*c,1000h)
        end
    end
    f,inv,pos
end
function check511(n;discard_overlap=false,route=false,observe=nothing)
    f,inv,pos=ordered_leaf511(n)
    a=big(2)//5; b=big(31)//50
    r=big(0)//1
    @assert big(n)^2*D^3<typemax(Int128)
    e=big(262)//1000
    for depth=0:10
        @assert minimum(f)>=0 && maximum(f)<=D
        t=max(a,b,maximum(pos[k]*f[1,1,k]*Q for k=2:n),
            maximum(k*f[i,j,k] for k=2:n for j=2:k for i=1:j)*Q)
        println((n,depth,Float64(t),Float64(r)))
        isnothing(observe) || observe(depth,t,r)
        if t<=1//1000
            # Integral test, sum from 2 <= 4. Subsequent t <= t^2.
            if route
                @test depth==5 && t<=1//10^6
                @test e<1//2000
                println("route at entry ",Float64(e))
            end
            return r+4t^3/(1-t^3)
        end
        # Use a left integral endpoint n instead of n+1/2.
        delta=sum(s*big(f[1,1,s])^3 for s=2:n)*Q^3+4a^3*rootup(1//n)
        r+=delta
        if route
            e=up(e^2+delta)*Q
            @test e<1
        end
        tail1=up((4//3)*a*b^2*inv[n])
        tail2=up(b^3/n)
        g=similar(f)
        for k=1:n,j=1:n,i=1:n
            if i==j==k==1
                g[i,j,k]=D
                continue
            end
            z=Int128(0)
            for s=1:n
                z+=s*f[i,j,s]*f[i,k,s]*f[j,k,s]
            end
            g[i,j,k]=cld(z,D^2)+((i>1)+(j>1)+(k>1)==1 ? tail1 : tail2)
        end
        @test g==permutedims(g,(2,1,3))==permutedims(g,(2,3,1))
        # External maximum >n. For small centers charge the
        # entire third-child price and remove its interval from the integral.
        y=sum(s*f[1,1,s] for s=2:n)*Q
        z=maximum(sum(s*f[i,j,s] for s=(i==1 ? 2 : 1):n) for i=1:n,j=2:n)*Q
        @test maximum(f[2:n,2:n,1])*Q<=b
        w=max(maximum(f[1,1,2:n])*Q,a*inv[n])
        if discard_overlap
            y+=(4//5)*a/rootup(1//n^5)
            z+=n*b
        end
        aa=a^2*inv[n]+b^2*((32//15)*a+max(0,y*rootup(1//n^5)-(4//5)*a))
        bb=2b^3+a*b*w*inv[n]+b^2*max(0,z/n-b)
        a,b=up(aa)*Q,up(bb)*Q
        f=g
    end
    error("failed to enter small regime")
end
@testset "Ordered transfer" begin
    r=check511(40;route=true)
    @show Float64(r)
    @test r<538//1000
    pin=big(262)//1000
    @test pin^3<18//1000 && pin^2<69//1000
    # Convexity controls the entire reset interval.
    for x in (0//1,538//1000)
        @test (69//1000+x)^2<=18//1000+x
    end
    @test (556//1000+2//1000)/(1-2//1000)<56//100
    @test (1-(56//100)^2)/(1+(56//100)^2)==429//821
    if "--control" in ARGS
        @test_throws AssertionError check511(40;discard_overlap=true)
    end
end
