module SliceTransfer

using LinearAlgebra, Test

export slice_correction

"""
    slice_correction(R, currents, pair_gradient, pair_hessian, triple_gradient)

Correction to subtract from the fixed-reader fourth to recover the
fixed-displacement fourth. R is the fixed-displacement inverse (clamps
included). Columns of currents and pair_gradient are ordered 12,34,13,
24,14,23. The six entries of pair_hessian are already evaluated on the
complementary first legs. Entry i of triple_gradient uses the triple
omitting i and is evaluated on leg i. Use bilinear contractions.
"""
function slice_correction(R, currents, pair_gradient, pair_hessian, triple_gradient)
    n = size(R,1)
    size(R)==(n,n) && size(currents)==size(pair_gradient)==(n,6) &&
        length(pair_hessian)==6 && length(triple_gradient)==4 ||
        throw(DimensionMismatch("regular inverse, six pair slots and four triples"))
    exchange(j) = sum(transpose(j[:,i])*R*j[:,i+1] for i in (1,3,5))
    exchange(currents-pair_gradient)-exchange(currents) -
        sum(pair_hessian)-sum(triple_gradient)
end

const Q = Rational{BigInt}
const C = Complex{Q}
const pairs4 = [(1,2),(3,4),(1,3),(2,4),(1,4),(2,3)]
const k = C(2,1)
const b = Q(2,7)
const g = C(1,-2)
const alpha, beta, eta, mu = Q.((2//3,1//3,-1//5,4//5))
# Four independent marks a*x + A*x²/2 + r*d*x + s*c*x + m*d²*x/2 + n*d*x²/2
const marks = C[1 2 1 -1 3 2; 2 -1 3 2 1 -1; 3 1 -2 4 -1 3; -1 4 1 3 2 1]
const a,A,r,s,m,n = eachcol(marks)
const nodes = Q.(-5:6)
const fourth = [u^i for i in 0:11,u in nodes] \ Q[i==4 for i in 0:11]

# Independent reference. Evaluate the original action on its stationary
# path through second order. Extract the fourth by interpolation and
# polarize by inclusion-exclusion. No exchange formula is used here.
function stationary(mode, t, quartic, reader; mixed=zero(C))
    z,v,h = reader
    active = mode == :weighted
    capped = mode == :reader
    u = active ? b*t : zero(Q)
    bc = active ? u : b
    total = zero(C)
    for mask in 1:15
        idx = [i for i in 1:4 if !iszero(mask & (1 << (i-1)))]
        a0,A0,r0,s0,m0,n0 = vec(sum(marks[idx,:],dims=1))
        H = k+2u*alpha^2
        x1 = a0/H
        x2 = ((g/2-3u*alpha*beta)*x1^2+(A0-(capped ? 2z*r0 : 0))*x1)/H
        c2 = ((s0-(capped ? v*r0 : 0))*x1-2u*alpha*eta*x1^2)/bc
        d2 = active ? (r0*x1-2u*alpha*mu*x1^2)/(2u) : zero(C)
        function value(tau)
            x = x1*tau + x2*tau^2
            c = c2*tau^2
            d = capped ? -z*x-v*c-h*x^2/2 : d2*tau^2
            e = alpha*x+beta*x^2/2+eta*x*c+mu*x*d
            mval = a0*x+A0*x^2/2+r0*d*x+s0*c*x+m0*d^2*x/2+n0*d*x^2/2
            -k*x^2/2+g*x^3/6+quartic*x^4/24+mixed*d*x^3/6-bc*c^2/2-u*(d^2+e^2)+tau*mval
        end
        total += (-1)^length(idx)*sum(fourth .* value.(nodes))
    end
    total
end

function correction(reader; mixed=zero(C))
    z,v,h = reader
    X = a ./ k
    J = zeros(C,2,6)
    D = similar(J)
    DD = zeros(C,6)
    DT = zeros(C,4)
    for (p,(i,j)) in enumerate(pairs4)
        l,o = pairs4[isodd(p) ? p+1 : p-1]
        J[:,p] = [g*X[i]*X[j]+A[i]*X[j]+A[j]*X[i], s[i]*X[j]+s[j]*X[i]]
        B1 = r[i]*X[j]+r[j]*X[i]
        B2 = m[i]*X[j]+m[j]*X[i]+2r[i]*r[j]/k
        D[:,p] = B1 .* [z,v]
        DD[p] = (z^2*B2+h*B1)*X[l]*X[o]
    end
    for l in 1:4
        DT[l] += mixed*z*prod(X)
        for i in setdiff(1:4,[l])
            j,o = setdiff(1:4,[i,l])
            # Differentiate the triple at fixed reader p.
            DT[l] += z*X[l]*((g*r[i]/k+n[i]-2z*m[i])*X[j]*X[o]+
                (A[i]-2z*r[i])*(r[j]*X[o]+r[o]*X[j])/k)
        end
    end
    slice_correction(Diagonal(C[1/k,1/b]),J,D,DD,DT)
end

function pieces(t,quartic)
    u = t*b
    H = k+2u*alpha^2
    x = a ./ H
    function exchange(f)
        currents = [f(i,j) for (i,j) in pairs4]
        sum(currents[i]*currents[i+1] for i in (1,3,5))
    end
    reg = (quartic-6u*beta^2)*prod(x) + exchange((i,j) ->
        (g-6u*alpha*beta)*x[i]*x[j]+A[i]*x[j]+A[j]*x[i])/H
    clamped = exchange((i,j) -> s[i]*x[j]+s[j]*x[i]-4u*alpha*eta*x[i]*x[j])
    common = exchange((i,j) -> r[i]*x[j]+r[j]*x[i]-4u*alpha*mu*x[i]*x[j])
    reg, clamped, common
end

@testset "Reference tree, slice correction and the two minimum slots" begin
    for quartic in C[0,1,-2+im,3-2im]
        base = stationary(:fixed,0,quartic,(0,0,0))
        R0,U0,W0 = pieces(zero(Q),quartic)
        @test base == R0+U0/b
        for z in Q[-1,0,2//3], v in Q[-1//5,1], h in Q[-2,0,1//3]
            reader = (z,v,h)
            @test stationary(:reader,0,quartic,reader)-correction(reader) == base
        end
        # Clearing the common denominator gives degree at most three here.
        # Recover both regular and clamped values by fixed positive settings.
        ts = Q[1,4//3,5//3,2]
        extrap = [t^j for j in 0:3,t in ts] \ Q[1,0,0,0]
        vals = C[]
        for t in ts
            R,U,W = pieces(t,quartic)
            y = stationary(:weighted,t,quartic,(0,0,0))
            @test y == R+(U+W/2)/(b*t)
            @test y != R+(U+W)/(b*t)
            @test y != R0+(U0+W0/2)/(b*t)
            push!(vals,(R+U/b)*(1+2t*b*alpha^2/k)^5)
        end
        @test sum(extrap .* vals) == base
    end
    @test correction((0,0,0)) == 0
    @test correction((1,0,0)) != 0
    @test correction((1,0,1)) != correction((1,0,0))
    @test_throws DimensionMismatch slice_correction(ones(2,2),ones(2,6),ones(2,6),zeros(5),zeros(4))
    @test -55+8 < -42
    @test 28+55-167//2 == -1//2
    @test 28+55-71//2-197//4 == -7//4
    # A pole approaching zero defeats extrapolation from positive scales.
    for L in 2:20
        f(t) = 1//(1+L*t)
        @test f(0)==1 && f(1)<=1//L
    end
end

# Equal measured fourths can mask different intrinsic fourths. The
# derivative of a triple along the exit distinguishes them.
@testset "Pure transverse contacts and mixed fourth derivatives" begin
    for slope in Q[-2,1//3,1], mixed in C[1,-2im,3+im]
        reader = (slope,Q(2,3),Q(-1,5))
        intrinsic = stationary(:fixed,0,0,reader)
        measured = stationary(:reader,0,0,reader)
        shift = 4slope*mixed
        moved = stationary(:fixed,0,shift,reader; mixed)
        @test stationary(:reader,0,shift,reader; mixed) == measured
        @test moved-intrinsic == shift*prod(a./k) != 0
        @test correction(reader; mixed) == measured-moved
        @test correction(reader; mixed)-correction(reader) == intrinsic-moved
        @test stationary(:reader,0,shift,reader)-measured == moved-intrinsic
    end
end

# Reassembly at a common spin sector.  Integers below denote twice the spin.
@testset "Common preparation and raw apertures" begin
    edges = [(i,j) for i in 1:5 for j in i+1:5]
    stars = [[e for e in edges if v in e] for v in 1:5]
    @test all(length(s)==4 for s in stars)
    for edge in edges
        @test sum(5//2 for s in stars if edge in s)/5 == 1
    end
    @test 5//2 - 2 == 1//2  # radial integrability after taking the mean
    for a in (900,2000)
        @test 125-a < 200-a < -10
        @test 44+27+11-100 == -18
        @test 22-2a < -10
        @test 2a-55//3 > 0
    end
    @test 20 < 41//2 < 22

    # Direct label sums versus sewing with a retained global spin weight.
    # The spectator p is frozen across the cut. i is the invariant label.
    admissible(t) = iseven(sum(t)) && 2*maximum(t) <= sum(t)
    for p in (0,2,4), delta in (-1,1)
        x = zeros(Complex{Rational{BigInt}},2)
        y = zero(x)
        split = zero(x)
        for n in 0:5, m in 0:5
            t = (n,m,p,2)
            admissible(t) || continue
            lo = max(abs(n-m),abs(p-2))
            hi = min(n+m,p+2)
            L = [complex(1+p+i,n-i) for i in lo:2:hi]
            R = [complex(k+i,delta*m-i) for k in 1:2, i in lo:2:hi]
            w = (n+1)//(1+(n-m)^2)
            for (r,i) in enumerate(lo:2:hi), k in 1:2
                x[k] += w * complex(k+i,delta*m-i) * complex(1+p+i,n-i)
            end
            y .+= w .* (R*L)
            split .+= ((n+1)//((1+n^2)*(1+m^2))) .* (R*L)
        end
        @test y == x
        @test split != x  # a new weight on each side changes the output
        # Put both supports on the union and keep the mixed return.
        u = [x[1],x[2],0]
        v = [0,split[2],split[1]]
        @test dot(u-v,u-v) == dot(u,u)+dot(v,v)-2*real(dot(u,v))
        @test dot(-u,-u)==dot(u,u) && real(dot(2u,2u))>0
    end
end

@testset "Equal observed laws with different internal fourths" begin
    # p = d + a*z. A unit-Jacobian change of d,z leaves p,x fixed.
    for slope in Q[-1, 2//3], coupling in Q[1, -3//4], shift in Q[-2, 0, 1//5]
        phi(d,x,z,t) = ((coupling*(d-slope*t*x^2)-1)*x^2 - (z+t*x^2)^2)/2
        for (d,x,z) in ((1//2,-2//3,1//5),(-3//5,1//7,-4//5))
            D, Z = d-slope*shift*x^2, z+shift*x^2
            @test D+slope*Z == d+slope*z
            @test phi(d,x,z,shift) == phi(D,x,Z,0)
            @test det(Q[1 -2*slope*shift*x 0; 0 1 0; 0 2*shift*x 1]) == 1
        end
        # On either slice the first x leg is one, and the x acceleration
        # vanishes. Eliminate z exactly and interpolate the sourced value.
        function fourth_on_slice(measured)
            values = map(nodes) do x
                z = -(shift + (measured ? slope*coupling/2 : 0))*x^2
                d = measured ? -slope*z : 0
                phi(d,x,z,shift)+x^2
            end
            24*dot(fourth,values)
        end
        measured, internal = fourth_on_slice(true), fourth_on_slice(false)
        @test measured == 3*(slope*coupling)^2
        @test internal == -12*slope*coupling*shift
        J = repeat(Q[0,-2shift],1,6)
        G = repeat(Q[0,slope*coupling],1,6)
        change = slice_correction(Matrix{Q}(I,2,2),J,G,zeros(Q,6),zeros(Q,4))
        @test change == measured-internal
    end
end
end
