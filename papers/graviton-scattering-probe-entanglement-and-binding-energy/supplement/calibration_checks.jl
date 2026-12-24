module CalibratedReturn
using Test
const Q = Rational{BigInt}
const C = Complex{Q}

export dilation_weight, calibrated_return

"""
    dilation_weight(dim, logjet)

Signed multiplier for extrapolating a stationary average to the origin.
logjet[j] is the coefficient of s^j in log(f(u/(1-s))/f(u)), j >= 1.
Include the density Jacobian for the chosen cap coordinates in f.
The outer taper on the total aperture score is applied separately.
Prefer Rational{BigInt} for controls or adequate multiprecision.
"""
function dilation_weight(dim::Integer, logjet::AbstractVector{<:Real})
    dim > 0 && all(isfinite,logjet) || throw(ArgumentError("invalid dimension or density jet"))
    T = promote_type(typeof(one(eltype(logjet))/1),typeof(dim))
    a = zeros(T,length(logjet)+1)
    a[1] = 1
    for n in 1:length(logjet)
        a[n+1] = sum((dim + j*logjet[j])*a[n-j+1] for j in 1:n)/n
    end
    sum(a)
end

"""
    calibrated_return(theta, empty, singles, doubles, fourth, pair, triple, weight)

Unscaled, uncentered four-source coefficient on the broad count.
Supply raw unnormalized count rows (no per-outcome division), the six
pair and four triple calibration functions, and signed radial weights.
Pair order 12,34,13,24,14,23. Triple column i omits i. Divide the
result by theta^2*h^2. No fourth-order calibration is supplied.
"""
function calibrated_return(theta::Real, empty::AbstractVector{<:Real},
                           singles::AbstractMatrix, doubles::AbstractMatrix,
                           fourth::AbstractVector, pair::AbstractMatrix,
                           triple::AbstractMatrix, weight::AbstractVector{<:Real})
    isfinite(theta) && theta>0 && all(isfinite,weight) ||
        throw(ArgumentError("invalid theta or weight"))
    n = length(empty)
    size(singles)==size(triple)==(n,4) && size(doubles)==size(pair)==(n,6) &&
        length(fourth)==length(weight)==n || throw(DimensionMismatch("count rows or slots"))
    z = mass(empty)
    function row(i)
        splits = sum(pair[i,j]*pair[i,j+1]*empty[i] -
                     pair[i,j]*doubles[i,j+1] - pair[i,j+1]*doubles[i,j] for j in (1,3,5))
        three = sum(triple[i,j]*singles[i,j] for j in 1:4)
        fourth[i] + splits - theta*three
    end
    sum(weight[i]*row(i) for i in eachindex(empty))/z
end


function mass(weights)
    all(w -> isfinite(w) && w >= 0, weights) ||
        throw(ArgumentError("need finite nonnegative empty weights"))
    z = sum(weights)
    isfinite(z) && z > 0 || throw(ArgumentError("need finite positive mass"))
    z
end

@testset "Radial extrapolation of a response with no fourth calibration" begin
    # The radial density in a unit ball is proportional to r^(d+a-1)*(1-r)^b.
    # Direct exact integration uses the beta recurrence, independent of the
    # exponential series in dilation_weight. All powers through K must vanish.
    for K in (1,2,5,12,85), d in (2,big(10)^15+1)
        a,b=3,K+2
        D=big(d)+a
        # Coefficient of (1-r)^(-j) in the summed Taylor jet.
        coeff(j)=(-1)^j*binomial(big(b),j)*binomial(D+b+K-j,K-j)
        for r in Q[1//7,2//5,11//12]
            jet=Q[(a+b-b/(1-r)^j)/j for j in 1:K]
            @test dilation_weight(d,jet)==sum(coeff(j)/(1-r)^j for j in 0:K)
        end
        # Integrate binomial expansion against the NONuniform law.
        mass0=one(Q)
        for n in 0:K+1
            m=mass0
            result=coeff(0)*m
            for j in 1:K
                m*=(D+n+b+1-j)//(b+1-j)
                result+=coeff(j)*m
            end
            @test result==(n==0 ? one(Q) : n<=K ? zero(Q) : (-1)^K*mass0)
            mass0*=(D+n)//(D+n+b+1)
        end
    end
    # Square-zero source expansion. Shift each lower value independently.
    w=Q[3,0,2,1]
    score=Q[1,-2,0,5]
    comp=(2,1,4,3,6,5)
    for seed in 1:10, theta in Q[1,1//7,1//big(10)^80]
        mat(t,n)=C[C(i*seed+t*j,i*j-t*seed)/17 for i in 1:4,j in 1:n]
        x,p,b,c=mat(1,4),mat(2,6),mat(3,6),mat(4,4)
        target=mat(5,1)[:,1]
        mom=copy(target)
        for i in 1:4
            mom[i]+=sum(p[i,j]*b[i,comp[j]]-w[i]*b[i,j]*b[i,comp[j]]/2 for j in 1:6)
            mom[i]+=theta*sum(c[i,j]*x[i,j] for j in 1:4)
        end
        ans=calibrated_return(theta,w,x,p,mom,b,c,score)
        @test ans==sum(score.*target)/sum(w)
        @test ans==calibrated_return(theta,7w,7x,7p,7mom,b,c,score)
        @test ans!=calibrated_return(theta,w,x,p,mom,b,c,abs.(score))
        @test ans!=calibrated_return(theta,w,x,p,mom,b,c,score.*(w.!=0))
    end
    # A scalar flat coordinate u, transverse z. Measured cap t=u+b*z+r*z^2/2.
    # Compare the complete critical fourth at fixed t with the derivative
    # subtractions in fixed-u coordinates. Repeated legs have 6 and 4 orders.
    for a in C[1,im,2-im], b in Q[1,-2,3//4], r in Q[1//3,2], g in Q[0,1//7]
        # Phase -z^2/2 + g z^3/6 + v z^4/24, m=(a+u)z + e z^2/2.
        e,v=Q(2,3),Q(3,5)
        truefixed=v*a^4-12r*a^3+3*(g*a^2+2*(e-2b)*a)^2
        qprime=2a*b
        qsecond=2b^2+2a*r
        tripprime=b*(3g*a^2+6*(e-2b)*a)
        viau=v*a^4-6qsecond*a^2-4tripprime*a+3*(g*a^2+2*e*a-qprime)^2
        @test viau==truefixed
        @test truefixed!=(v+1)*a^4-12r*a^3+3*(g*a^2+2*(e-2b)*a)^2
    end
    # A varying multiplier on the fluctuating cap. Direct contraction with
    # independent arbitrary first and second derivatives and measure drift.
    mul0(a,b)=(a[1]*b[1],a[1]*b[2]+a[2]*b[1],a[1]*b[3]+a[2]*b[2]+a[3]*b[1])
    M=Q[j^(2k) for k in 0:5,j in 0:5]
    pm=M \ Q[1,1,3,15,105,945]
    for d in Q[-1//5,1//3,2], b in Q[2,-1//4], drift in Q[-2,0,3],
        w0 in Q[-5,0,7], w1 in Q[0,11]
        a=1+d
        g,v,r,e=Q(1,7),Q(-2,3),Q(3,5),Q(-1,7)
        c3=g*a^3+3*(e-2b)*a^2
        dc3=3g*a^2+6*(e-2b)*a
        tree=v*a^4-12r*a^3+3*(g*a^2+2*(e-2b)*a)^2
        out=(zero(Q),zero(Q),zero(Q))
        for z in -5:5
            prob=pm[abs(z)+1]/(z==0 ? 1 : 2)
            linear=g*z^3/6+drift*z
            den=(one(Q),linear,v*z^4/24+linear^2/2+drift*z^2)
            change=r*z^2/2+drift
            gate=(w0,w1*b*z,w1*change+17*b^2*z^2)
            mark=(a*z,e*z^2/2+drift,drift*z)
            sq=mul0(mark,mark)
            q=(a^2,2a*b*z,b^2*z^2+2a*change)
            trip=(zero(Q),c3,dc3*b*z)
            value=mul0(sq,sq) .- 6 .* mul0(q,sq) .+ 3 .* mul0(q,q) .- 4 .* mul0(trip,mark)
            out=out .+ prob .* mul0(mul0(den,gate),value)
        end
        @test out==(0,0,w0*tree)
    end
    # Jets (first, second) of the reader iterates for a graph with
    # Z*y0(u) = u+c*u^2/2. Include directions invisible to Z.
    for initial in Q[-1,0,3], h0 in Q[-3,2], dir in Q[0,1//7,3], c in Q[-5,1]
        step(jet)=(dir,-c*jet[1]^2)
        @test step(step((initial,h0)))==(dir,-c*dir^2)
    end
    @test 405+28//3-86*499//100 < 0
    @test 85*31//2 < 1320
    @test 1320+4010+520-6000 < 0
    @test 1320+4010+231+260-6000 < 0
    @test 1320+4010+462-6000 < 0
    @test 1320+4010-2000+801+130-4500 < 0
    @test_throws ArgumentError dilation_weight(0,Q[])
    @test_throws DimensionMismatch calibrated_return(1,w,zeros(4,4),zeros(4,6),w,
                                                     zeros(4,6),zeros(4,3),score)
end

@testset "Local quadratic changes at the extrapolated reference" begin
    # The regular leg sees the tilt -D' p after constraining the cap.
    # The fourth below includes both varying marks and both motion blocks.
    # Components are bilinear complex scalars. The two flat velocities
    # disappear from a local change, but not from the original forces.
    splits0=(((1,2),(3,4)),((1,3),(2,4)),((1,4),(2,3)))
    for d in Q[0,2,-1//3], m in 1:12
        R=C(1,m)/7
        f(i,j)=C(i*m+j,i-j)/3
        p(i,j)=C(m+i*j,i+j)/5
        c(i,j)=C(i+j,m)/2
        e(i,j)=C(i*j,m-j)/7
        y=C[C(i-m,2i)/9 for i in 1:4]
        function both(alpha,beta)
            w=C[0,0,alpha,beta]
            increment(i,j)=w[i]*y[j]+w[j]*y[i]
            raw(i,j)=f(i,j)+increment(i,j)
            function full(s)
                (i,j),(k,l)=s
                raw(i,j)*R*raw(k,l)-p(i,j)*d*R*raw(k,l)-p(k,l)*d*R*raw(i,j)+
                   p(i,j)*(d^2*R+11)*p(k,l)+c(i,j)*13*c(k,l)-
                   e(i,j)*c(k,l)-e(k,l)*c(i,j)
            end
            function small(s)
                (i,j),(k,l)=s
                increment(i,j)*R*(f(k,l)-d*p(k,l))+increment(k,l)*R*(f(i,j)-d*p(i,j))+
                    increment(i,j)*R*increment(k,l)
            end
            sum(full,splits0),sum(small,splits0)
        end
        z=both(0,0)[1]
        a,b=both(1,0),both(0,1)
        joint=both(1,1)
        @test joint[1]-z==joint[2]
        @test a[1]-z==a[2]
        @test b[1]-z==b[2]
        @test joint[1]-a[1]-b[1]+z==2R*y[1]*y[2]
        if d!=0
            @test a[2]!=R*(y[4]*f(1,2)+y[1]*f(2,4)+y[2]*f(1,4))
        end
    end
    # Nonzero centered means: updating just the two-point calibration
    # leaves the old triple times the first correction of the fourth leg.
    for a in C[1,2im,1-3im], drift in Q[-1,2,7]
        # X4=theta*a*z^2/2, X1=X2=X3=z+theta*drift,
        # z standard real Gaussian, all three untouched pairs are one.
        before=a*3drift*(3-1)/2
        @test before!=0
        @test before-3a*drift==0
    end
    @test 15*7//4-42 == -63//4
    @test 45//2-42 < -63//4
    @test -14+1//2 == -27//2
    @test 28-15-27//2 == -1//2
    @test 28-2*15-27 == -29
    @test 20-14//3 < 26
end
end
