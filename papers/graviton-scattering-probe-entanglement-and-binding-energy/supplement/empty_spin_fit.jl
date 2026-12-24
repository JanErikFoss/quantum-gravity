module EmptySpinFit

using LinearAlgebra, Test

export empty_gram, certified_weight, certify_response, triple_targets, check_moment_fit, ordinary_contrast, exit_moments, nearest_design

"""
    empty_gram(V, empty, gate)

V has one row per observed exit and columns in a real polynomial basis.
The gate is between zero and one. Keep the original empty division.
Use rational entries for exact certificate checks.
"""
function empty_gram(V::AbstractMatrix{<:Real}, empty::AbstractVector{<:Real},
                    gate::AbstractVector{<:Real})
    size(V,1) == length(empty) == length(gate) || throw(DimensionMismatch("exit rows"))
    all(isfinite,V) && all(x -> isfinite(x) && x >= 0, empty) &&
        all(x -> 0 <= x <= 1, gate) || throw(ArgumentError("invalid empty weights or rows"))
    mass = sum(empty)
    isfinite(mass) && mass > 0 || throw(ArgumentError("empty division"))
    V' * Diagonal((gate .* empty) ./ mass) * V
end

"""
    certified_weight(V, empty, gate, N, origin, c, d, delta, limit)

Check the two linear-program certificates in Appendix AB and return
multipliers for the raw rows of calibrated_return. N contains real
evaluation functionals on the known polynomial domain. origin evaluates
the same basis at zero. The user supplies a feasible (c,d), including
any exact correction for a numerical residual. The check does not
certify the geometric domain or the norming property of N.
"""
function certified_weight(V,empty,gate,N,origin,c,d,delta,limit)
    G = empty_gram(V,empty,gate)
    size(N) == (length(d),length(c)) && length(origin) == size(V,2) == length(c) ||
        throw(DimensionMismatch("certificate"))
    all(x -> x isa Rational{BigInt} && isfinite(x), (delta,limit)) && delta >= 0 && limit >= 0 ||
        throw(ArgumentError("invalid tolerances"))
    for a in (V,empty,gate,N,origin,c,d)
        eltype(a) <: Rational{BigInt} || throw(ArgumentError("use exact Rational{BigInt} data"))
    end
    norm1 = sum(abs,d)
    norm1 <= delta && all(x -> abs(x) <= limit,N*c) ||
        throw(ArgumentError("certificate budget"))
    G*c + N'*d == origin || throw(ArgumentError("reproduction identity"))
    gate .* (V*c)
end

const Q = Rational{BigInt}

@testset "Empty count polynomial recovery" begin
    # Monomials 1,x,x². All empty mass on the gate is at ±a.
    # G is singular, so exact reproduction at the origin is impossible.
    # The signed residual uses three point evaluations on [-1,1].
    for j in 4:22
        a = Q(1,2^j)
        xs = Q[-a, a, 0, 1]
        V = hcat(one.(xs),xs,xs.^2)
        gate = Q[1,1,1,0]
        empty = Q[1,1,0,2]
        G = empty_gram(V,empty,gate)
        N = Q[1 -1 1; 1 0 0; 1 1 1]
        origin = Q[1,0,0]
        c = Q[2,0,0]
        d = Q[-a^2/2,a^2,-a^2/2]
        delta = 2a^2
        @test G*Q[-a^2,0,1] == zeros(Q,3)
        @test dot(origin,Q[-a^2,0,1]) != 0
        w = certified_weight(V,empty,gate,N,origin,c,d,delta,Q(2))
        @test w == Q[2,2,2,0] # Keep zero-empty rows.
        @test dot(empty,w) == sum(empty)
        for f in (Q[1,2,-3], Q[-4,7,9], Q[2,0,0])
            residual = dot(w .* empty,V*f)/sum(empty) - f[1]
            @test residual == -dot(d,N*f)
            @test abs(residual) <= delta*maximum(abs,N*f)
        end
        @test_throws ArgumentError certified_weight(V,empty,gate,N,origin,c,d,delta/2,Q(2))
        @test_throws ArgumentError certified_weight(V,empty,gate,N,origin,c,d,delta,Q(1))
        @test_throws ArgumentError certified_weight(V,empty,gate,N,origin,c,-d,delta,Q(2))
        @test_throws ArgumentError empty_gram(V,empty,Q[1,1,-1,0])
    end
    # Changing the empty weights changes the fit, but leaves the constant exact.
    V = Q[1 1; 1 2]
    o = Q[1,0]
    for n in 1:11
        m = Q[1,n]
        c = empty_gram(V,m,ones(Q,2)) \ o
        w = certified_weight(V,m,ones(Q,2),V,o,c,zeros(Q,2),Q(0),Q(30))
        @test w .* m / sum(m) == Q[2,-1]
    end
    # For beta densities f(x) proportional to x^k(1-x)^l, the score
    # S=1+x ∂log f satisfies E S²=-E[x∂S]. Check higher powers by moments.
    for k in 1:4, l in 10:13, m in 1:4
        moment(j) = prod(Q(k+i,l-i+1) for i in 1:j;init=one(Q))
        mixed(b,j) = sum(binomial(b,i)*big(k+1)^(b-i)*big(-l)^i*moment(i+j) for i in 0:b)
        @test mixed(2m,0) == (2m-1)*l*(mixed(2m-2,1)+mixed(2m-2,2))
    end
    @test 85*45//4 < 960
    @test 405-499//100*281+961+28//3 < 0
    @test 405-499//100*86+28//3 < 0
    @test -420+406+28//3 < 0
    @test 960-1500 < -420
    @test 2*960+420 < 2341
    @test 2341+406-3000+28//3 < 0
    @test 2341-2500+28//3 < 0
    @test maximum((4*80+4*160,231+2*80+4*160,462+4*160,801+80+3*160)) < 1400
end

# Compare realization on ordinary Gaussian variables with direct bivariate
# Wick recursion. Rectangular complex factors require a transpose, not an adjoint.
function gaussian_realization(U, a, b)
    T = eltype(U)
    raw(n) = isodd(n) ? zero(T) : T(prod(big(1):2:n-1; init=big(1)))
    function split(j, m, n)
        j == size(U,2) && return U[1,j]^m * U[2,j]^n * raw(m+n)
        sum(binomial(m,i)*binomial(n,k)*U[1,j]^i*U[2,j]^k*
            raw(i+k)*split(j+1,m-i,n-k) for i in 0:m for k in 0:n)
    end
    split(1,a,b)
end

function wick(R, m, n)
    isodd(m+n) && return zero(eltype(R))
    m+n == 0 && return one(eltype(R))
    m == 0 && return (n-1)*R[2,2]*wick(R,0,n-2)
    z = m >= 2 ? (m-1)*R[1,1]*wick(R,m-2,n) : zero(eltype(R))
    n == 0 ? z : z + n*R[1,2]*wick(R,m-1,n-1)
end

@testset "Signed polynomial comparison" begin
    U = Complex{Q}[1 2im 1-im; 1+im -1 2]
    R = U*transpose(U)
    @test R != U*adjoint(U)
    @test det(R) != 0
    for n in 0:12, i in 0:n
        @test gaussian_realization(U,i,n-i) == wick(R,i,n-i)
    end
    # Exponent margins in the fixed-displacement chart.
    ball, synthesis, radius = 47, 4, 180
    raw = ball+synthesis
    @test 70//2 + 21//2 < ball
    @test 20 + 3raw < radius
    @test 20 + raw + 11 < radius
    @test raw + 26 < 80
    @test 20 + 2*23 + 10 + raw < radius
    @test raw-radius < -75
    @test 26-75 < -45
    for (l,d,t) in ((4,0,0),(2,231,0),(0,462,0),(1,801,1))
        # t is the exterior power of theta. Only equal-parity terms survive.
        power(j) = 80l+d+(radius-2000)*j-2000t+4000
        @test power(4-t) <= -2579
        @test power(6-t) < power(4-t)
        @test power(4-t)+2341+28//3 < 0
    end
    @test 2*(radius-2000) < -3000
    @test -7000+4000 < -2500
end

# The cap solve uses the projected area residual. Normal components of
# a measurement need not fit the exact nonlinear image.
@testset "Clamped energy and projected exit reader" begin
    F = Q[1 2; -2 1; 1 1]
    Z = (transpose(F)*F) \ transpose(F)
    nullrow = Q[3,1,-1] # project once to obtain a transverse vector
    normal = (I-F*Z)*nullrow
    @test Z*F == I
    @test !iszero(normal) && iszero(Z*normal)
    r(x) = Q[x[1]*x[2], x[2]^2-x[1]^2, x[1]^2]
    dr(x,z) = r(x+z)-r(x)-r(z)
    y(x) = F*x+r(x)
    for j in 1:11
        x = Q[j,-2] ./ 400
        u = Q[j+1,3-j]
        v = Q[1-j,2j]
        a = y(x)+j*normal
        @test Z*(a-r(x)) == x
        @test Z*(a-y(x)) == zeros(Q,2)
        J = F+hcat(dr(x,Q[1,0]),dr(x,Q[0,1]))
        D = (Z*J) \ Z
        @test D*J == I
        @test iszero(D*normal)
        # Mixed second derivative of p(y(x)), including chart curvature.
        second(b,c) = -D*dr(D*b,D*c)
        @test iszero(second(J*u,J*v)+D*dr(u,v))
        # Compare the weighted point-column formula with a direct quadratic form.
        n = 2j+3
        K = Matrix(SymTridiagonal(fill(Q(2),n),fill(Q(-1),n-1)))
        source = Q[t==j+1 for t in 1:n]
        G = K \ source
        w = Q[1+abs(t-j-1) for t in 1:n]
        U = G .* w
        loss = -sum(K[t,k]*G[t]*G[k]*(w[t]-w[k])^2 for t in 1:n,k in 1:n)/2
        @test dot(U,K*U)-dot(G,K*(w.^2 .* G)) == loss
        @test dot(U,K*U) == G[j+1]+loss
        # Exact implicit clamped response with V = W - B(V,V).
        V = Q[j+1,-2j] ./ 500
        A = Q[1 2; -1 3]
        B = A*(V.^2)
        W = V+B
        T = I+2A*Diagonal(V)
        @test T\W-V == -(T\B)
        @test T\W-V+B == T\(2A*Diagonal(V)*B)
    end
    # A shrinking analytic radius and the current budget.
    @test 2*(499//100)+2*(3//1000)-10 < 0
    @test 5+499//100+3//1000-10 < 0
    @test 46+8+4+55//12 < 64
    @test 49+4+4 < 64
    @test 46+8+8 < 70
    @test 2*(38+2*64)+70 < 405
end

@testset "Inverse transport in a complex bilinear chart" begin
    for k in 1:9
        H = Complex{Q}[3+im 1 1; 1 5-im 0; 1 0 4+im]
        D = Complex{Q}[1 0 im; 1 2 0]
        A = Complex{Q}[k im; im 2k] ./ 100
        T = Complex{Q}[1 0 k*im; 0 1 2; 0 0 1]
        R = inv(H)
        M = D*R*transpose(D)
        moved = transpose(inv(T))*(H+transpose(D)*A*D)*inv(T)
        Rnew = T*(R-R*transpose(D)*A*((I+M*A)\(D*R)))*transpose(T)
        @test moved*Rnew == I
        @test Rnew != adjoint(Rnew)
        @test Rnew == transpose(Rnew)
        @test transpose(T)*[0,0,1] == [0,0,1]
    end
end

# Two interior directions react to a common link. The last component
# is the link and the first two slots are the moving vertex coordinates.
@testset "One local solve for the two transport identities" begin
    C = Complex{Q}
    J = Matrix{C}(I,5,5)[:,3:4]
    e = C[0 0 0 0 1]
    E0 = transpose(J)
    for t in Q[0,1//7,-2//3], k in 1:5
        a = C[k;-2]
        b = C[2;1]+t*a
        E = E0-b*e
        dE = -a*e
        P0 = C[3+im 1; 1 4-im]
        dP = C[im 1; 1 -im] ./ 8
        P = P0+t*dP
        H = transpose(E)*P*E + 2*transpose(e)*e
        S = transpose(dE)*P*E + transpose(E)*P*dE + transpose(E)*dP*E
        F = transpose(J)*H
        proj = I-J*E
        @test iszero(E*proj) && iszero(F*proj)
        @test !iszero(H*proj) # the link can carry a reaction
        M = vcat(H*J,E*J)
        R = -vcat(S,dE)*proj
        # Independent solve from the last two rows, then verify every row.
        A = M[end-1:end,:] \ R[end-1:end,:]
        @test M*A == R
        @test A == a*e
        K = J*A
        L = S+H*K+transpose(K)*H
        @test L == transpose(I-proj)*S*(I-proj)
        @test L == transpose(E)*dP*E
        @test iszero(dE+E*K)
        @test transpose(J)*S+F*K == dP*E
        # Adding t^2/2 times the square of the link leaves the fit and
        # all interior rows unchanged. The added derivative is invisible at 0.
        Hbad = H+t^2*transpose(e)*e
        Sbad = S+2t*transpose(e)*e
        @test Hbad*J == H*J && transpose(J)*Hbad == F
        @test (M*A == -vcat(Sbad,dE)*proj) == iszero(t)
        @test transpose(proj)*Sbad*proj == 2t*transpose(e)*e
        # Checking just the Hessian equation misses an erroneous alignment jet.
        @test !iszero((2dE+E*K)*proj)
    end
end

# At a shared exit, align the first tetrahedron. Three length rows on
# the remaining vertex leave a boost, which the common spin row detects.
@testset "Shared triangle, endpoint signs and stationary output pivot" begin
    Q = Rational{BigInt}
    Z = Complex{Q}
    g = Diagonal(Q[1,1,1,-1])
    for t in (1//5,-1//7,2//3), axis in 1:3
        S = Matrix{Q}(I,4,4)
        S[axis,axis] = S[4,4] = (1+t^2)/(1-t^2)
        S[axis,4] = S[4,axis] = 2t/(1-t^2)
        @test transpose(S)*g*S == g
        a,b,c,n = eachcol(S)
        v = 2a-b+3c
        lengths = transpose(hcat(v,v-a,v-b))*g
        @test iszero(lengths*n)
        @test !iszero(det(lengths*S[:,1:3]))
        for gamma in Q[0,37//100,-2]
            spin = -im*gamma*transpose(n)*g/3
            @test iszero(det(vcat(lengths,spin))) == iszero(gamma)
            @test (spin*(3n)) == im*gamma
        end
        # The common endpoint term is differentiated at a shared spin.
        # The two fixed endpoint derivatives need not coincide.
        common = transpose(v)*g
        ket, bra = common-transpose(a)*g, transpose(b)*g-common
        @test (ket+bra)*c == 0 && ket*c != 0
        @test (ket+bra)*a != 0 && (ket-bra)*c != 0
    end
    # Keep the mean u as a variable. The center tracks u, while the
    # half-difference vanishes for any regular cell coupling to that slot.
    for B in Q[1//4,1,3], sign in (-1,1), h in Z[0,3+im,-2im]
        pivot = Z[2B 0 0; 0 2B+h sign*2im; 0 sign*2im 0]
        cross = Z[-2B 0; 3im 1-im; 0 0]
        lift = -(pivot \ cross)
        @test det(pivot) == 8B
        @test lift[1:2,:] == Z[1 0; 0 0]
        @test iszero(Z[2B 0; 0 0]+transpose(cross)*lift)
    end
end

# Keep the raw and profile volume costs separate. Exponents are in P.
@testset "Broad count on the original real tube" begin
    mesh, aperture, step = 5, -10, -2000
    sigma, ramp, radius = 100+step, -1640, 360
    @test 2mesh+aperture == 0       # counting norm before the second fit
    @test 8+aperture < 0            # absorption at the physical cap
    @test sigma+5mesh+8 < 150+step < ramp
    @test ramp-step == radius
    @test 2*111-55//3 > 21
    @test 10-ramp < 27-step
    @test 2*22+27+11-100 == -18
    @test 20+2*21+27+step < -1000
    @test 2*40-55//3 > 21
    @test 20 < 41//2 < 21 < 23 < 24
    # Conditional completion on real shells, then averaging on the profiles.
    @test 20+140+20+2*21-2radius < -490
    @test 2*10 > 3+4+1
    @test 20+3*(365+4)+500+step < 0
    @test 20+46+10+365+4+500+step < 0
    @test max(70+4+60,35+21//2) < 365
    @test max(55//6+21//2,21//2) < 60
    @test 42//5 < 2*5 < 20
    @test 2*40-55//3 > 20
    # Dropping the profile tail before eliminating the raw block loses
    # the comparison. The two exponent gaps have opposite signs.
    @test 10-20 < 0 < 10-42//5
end

# At one field with four repeated labels the log has all three pairings.
# Expand the normalized raw moments in the transverse parameter through
# order two. Compare with the cumulants of the binary mixing variable.
@testset "Ordinary fourth after the signed reduction" begin
    for p in (1//4,1//2,2//3), q in -2:2, odd in (false,true), tilt in (false,true)
        B, C = 1+im, 3-im
        x, y = odd ? (q+im, 2q-im) : (0,0)
        d = tilt ? 1+q^2 : 0
        avg(u,v) = p*u+(1-p)*v
        # The two unnormalized empty weights are p*(1+d*t^2) and 1-p.
        shift(u,v) = p*d*u-p*d*avg(u,v)
        m1 = avg(x,y)
        m20, m22 = avg(B,C), avg(x^2,y^2)+shift(B,C)
        m3 = 3avg(x*B,y*C)
        m40, m42 = 3avg(B^2,C^2), 6avg(x^2*B,y^2*C)+3shift(B^2,C^2)
        V = m40-3m20^2
        H = m42-4m1*m3-6m20*m22+12m1^2*m20
        @test V == 3p*(1-p)*(B-C)^2
        @test H == p*(1-p)*(1-2p)*(3d*(B-C)^2+6(B-C)*(x-y)^2)
    end
    step = 180-2000
    @test 3step < -4500
    @test max(4step,-7000) == -7000
    @test 4*80+2*180 == 680
    @test 4*80+4000+28//3-7000 < -2670
    @test 680-4000 == -3320
end

"""
    certify_response(V, empty, gate, marked, N, c, dual, limit)

Verify the constrained least-squares optimum for one real component.
Use the raw signed column, with no per-row division. N bounds the real
and imaginary parts on the polynomial domain. Supply a signed dual for
the two faces of each constraint. The norming property is external.
"""
function certify_response(V, empty, gate, marked, N, c, dual, limit)
    size(V) == (length(marked), length(c)) &&
        size(N) == (length(dual), length(c)) || throw(DimensionMismatch("response fit"))
    limit isa Q && isfinite(limit) && limit > 0 || throw(ArgumentError("positive bound"))
    for a in (V, empty, gate, marked, N, c, dual)
        eltype(a) == Q && all(isfinite,a) || throw(ArgumentError("exact Rational{BigInt} only"))
    end
    G = empty_gram(V, empty, gate)
    rhs = transpose(V)*(gate .* marked)/sum(empty)
    values = N*c
    all(x -> abs(x) <= limit, values) || throw(ArgumentError("response budget"))
    dot(values,dual) == limit*sum(abs,dual) || throw(ArgumentError("inactive face"))
    G*c + transpose(N)*dual == rhs || throw(ArgumentError("response stationarity"))
    V*c
end

"""
    triple_targets(theta, singles, triples, pairfit)

Columns of triples are indexed by the omitted slot, as in calibrated_return.
singles and triples hold raw returns. pairfit contains fitted values in
order 12,34,13,24,14,23. Neither a gate nor a probability multiplies them.
"""
function triple_targets(theta, singles, triples, pairfit)
    theta isa Real && isfinite(theta) && theta > 0 || throw(ArgumentError("positive scale"))
    n = size(singles,1)
    size(singles)==size(triples)==(n,4) && size(pairfit)==(n,6) ||
        throw(DimensionMismatch("triple columns"))
    pairs = ((1,2),(3,4),(1,3),(2,4),(1,4),(2,3))
    function target(row, omitted)
        correction = sum(pairfit[row,s]*singles[row,10-omitted-i-j]
                         for (s,(i,j)) in enumerate(pairs) if i != omitted && j != omitted)
        (triples[row,omitted]-correction)/theta
    end
    [target(i,j) for i in 1:n, j in 1:4]
end

@testset "Response fits and derivatives on the measured graph" begin
    # The empty Gram is singular. The zero-empty signed row is essential.
    V = Q[1 0; 1 1; 1 0]
    N = Q[1 0; 1 1; 1 -1]
    for k in 1:7, s in (-1,1)
        a = Q(k,3)
        b = Q(k,5)
        empty, gate = Q[2,0,1], Q[1,1,0]
        marked = Q[2s*a,3s*b,7]
        c = Q[s*a,0]
        dual = Q[0,s*b,0]
        fitted = certify_response(V,empty,gate,marked,N,c,dual,a)
        @test fitted == fill(s*a,3)
        @test empty_gram(V,empty,gate) == Q[2//3 0; 0 0]
        @test_throws ArgumentError certify_response(V,empty,gate,marked,N,c,-dual,a)
        @test_throws ArgumentError certify_response(V,empty,gate,marked,N,c,zero(dual),a)
        @test_throws ArgumentError certify_response(V,empty,gate,marked,N,c,dual,a/2)
        # Independent enumeration of the three singletons for each triple.
        u = Complex{Q}[a b (1+im) (s-im)]
        p = reshape(Complex{Q}[im,s,3,-im,2s,1+im],1,6)
        truth = reshape(Complex{Q}[s,im*a,b,-1-im],1,4)
        raw = a*truth + transpose([p[2]*u[2]+p[4]*u[3]+p[6]*u[4],
                                   p[2]*u[1]+p[3]*u[4]+p[5]*u[3],
                                   p[1]*u[4]+p[4]*u[1]+p[5]*u[2],
                                   p[1]*u[3]+p[3]*u[2]+p[6]*u[1]])
        @test triple_targets(a,u,raw,p) == truth
        # Moving p=d+ax leaves an integration-by-parts term at order two.
        # Integral on the real line with unit Gaussian density in d.
        moment(j) = isodd(j) ? 0 : prod(1:2:j-1; init=1)
        @test k*(k-1)*moment(k-2) == moment(k+2)-moment(k)
        @test k*moment(k-1) == moment(k+1)
    end
    @test 20+3*81-270 < 0 && 26+81 < 110
    @test 90-499//100*701 < -3240
    @test 231-499//100*701 < -1490
    @test max(760-4000,(-7000+100)//2) == -3240
    @test max(380-3240,(-3220+240)//2) == -1490
    @test 2341+max(4000-6480,760-3240) == -139
    @test 961+380-1490 == -149
    @test 240+2*45-70*(100-45) < -3400
    @test 960+100-1490 < -400
    @test 100+45-499//100*86+8+70+167 < -38
    @test 100+2*45-499//100*86+16+128 < -94
    @test 240+45-499//100*86+8+64 < -71
end

"""
    check_moment_fit(G, rhs, N, c, dual, limit; weight=false)

Check one real component of the noisy certificate in Appendix AB.7.
Supply the measured moment matrix and the target column (evaluation
at zero for a weight). With weight=true return the residual budget.
Otherwise return an upper bound on the first-order gap. Compare it
to the budget in the paper. No positivity of G is imposed.
"""
function check_moment_fit(G, rhs, N, c, dual, limit; weight=false)
    n = length(c)
    size(G) == (n,n) && size(rhs) == size(c) == (n,) &&
        size(N) == (length(dual),n) && ndims(dual) == 1 ||
        throw(DimensionMismatch("moment certificate"))
    limit isa Q && isfinite(limit) && limit > 0 || throw(ArgumentError("positive bound"))
    for data in (G,rhs,N,c,dual)
        eltype(data) == Q && all(isfinite,data) ||
            throw(ArgumentError("finite Rational{BigInt} data required"))
    end
    issymmetric(G) || throw(ArgumentError("symmetric measured Gram required"))
    values = N*c
    all(x -> abs(x) <= limit, values) || throw(ArgumentError("fit outside constraints"))
    G*c + transpose(N)*dual == rhs || throw(ArgumentError("invalid residual"))
    cost = sum(abs,dual)
    weight ? cost : 2*(limit*cost-dot(dual,values))
end

@testset "Noisy signed moments with an indefinite measured Gram" begin
    # Exact gated measure at zero. A negative second moment models roundoff.
    N = Q[1 1; 1 -1; 1 0]
    G = Q[1 0; 0 0]
    R = Q(2)
    corners = (Q[R,0],Q[-R,0],Q[0,R],Q[0,-R])
    for k in 1:6, s in (-1,1)
        noise = Q(1,10^k)
        b = s*Q(k,7)
        H = G - Q[0 0; 0 noise]
        c = Q[1,b]
        d = Q[noise*b/2,-noise*b/2,0]
        rhs = Q[1,0]
        @test det(H) < 0 && det(G) == 0
        @test check_moment_fit(H,rhs,N,c,d,R; weight=true) == noise*abs(b)
        gap = check_moment_fit(H,rhs,N,c,d,R)
        @test gap == maximum(2*dot(H*c-rhs,c-z) for z in corners)
        @test gap == 2noise*abs(b)*(R-abs(b))
        @test_throws ArgumentError check_moment_fit(H,rhs,N,c,-d,R)
        @test_throws ArgumentError check_moment_fit(H,rhs,N,c,d,Q(1))
        # A stationary point may fail to minimize the measured loss.
        @test check_moment_fit(H,rhs,N,rhs,zero(d),R) == 0
        loss(A,z) = dot(z,A*z)-2*dot(rhs,z)
        @test loss(H,rhs) > loss(H,c)
        @test loss(G,rhs) == loss(G,c)
        # Uniform gradient error implies a bound on exact excess loss.
        for z in corners
            @test loss(G,c)-loss(G,z) <= gap + 4noise*R^2
        end
        # A nonoptimal dual is still a valid upper bound.
        @test check_moment_fit(H,rhs,N,c,d+Q[1,1,-2],R) > gap
        # On the unit disk the extremum of 1+bz is at z=sign(b).
        scale = Q(1,10^(k+2))
        @test dot(Q[1,s],c) == 1+abs(b)
        @test dot(scale*rhs,c)/scale == 1
    end
    @test_throws ArgumentError check_moment_fit(Q[1 0; 1 0],Q[1,0],N,Q[1,0],zeros(Q,3),R)
    @test_throws ArgumentError check_moment_fit(G,Q[1,0],N,Q[1,0],zeros(3),R)
    # Powers for moment degrees, gradient errors and final normalization.
    dB,dT,dw = 700,700,280
    @test [max(2dB,2dT,dw+2dB),max(dT+dB,dw+dT),dw+dB,dT,dw] ==
          [1680,1400,980,700,280]
    a0,a1,a2,a3,a4 = 6700,5400,6600,5300,6400
    @test 2341-a0 < -420
    @test 2*2341-a0 < 0
    pair = max(200-a0,100-a2)
    triple = max(480-a0,2240-a3,2340-a1)
    @test pair == -6500
    @test triple == -3060
    @test max(760-4000,pair//2) == -3240
    @test max(380-3240,(-3220+240)//2,triple//2) == -1490
    @test 2341+4010+max(200-a0,240-2000-a1,100-a2,-a4) == -49
    @test 4010+2341-a4 < 0
end

"""
    ordinary_contrast(theta, h2, empty, gate, single, pair, B, T)

Predict the ordinary scaled fourth up to a common additive term.
Subtract the score at a reference setting. Keep theta=1/sqrt(J) local
to each setting and h2=h^2 fixed. Supply raw row sums in common units
and the fitted values B,T on those rows. Columns are 12,34,13,24,14,23
for pairs and indexed by the omitted index for triples. Never divide
by a single row. The estimates require the same fits at all settings.
"""
function ordinary_contrast(theta,h2,empty,gate,single,pair,B,T)
    n = length(empty)
    size(empty) == size(gate) == (n,) && size(single) == size(T) == (n,4) &&
        size(pair) == size(B) == (n,6) || throw(DimensionMismatch("contrast columns"))
    all(x -> x isa Real && isfinite(x) && x > 0,(theta,h2)) ||
        throw(ArgumentError("positive scales required"))
    all(x -> x isa Real && isfinite(x) && x >= 0,empty) &&
        all(x -> x isa Real && 0 <= x <= 1,gate) &&
        all(a -> all(isfinite,a),(single,pair,B,T)) || throw(ArgumentError("invalid rows"))
    mass = sum(empty)
    isfinite(mass) && mass > 0 || throw(ArgumentError("empty division"))
    pairs = ((1,2),(3,4),(1,3),(2,4),(1,4),(2,3))
    mate = (2,1,4,3,6,5)
    one = vec(sum(single,dims=1))/mass
    two = vec(sum(pair,dims=1))/mass
    function triple(r,i)
        mixed = sum(B[r,a]*single[r,10-i-j-k]
                    for (a,(j,k)) in enumerate(pairs) if i != j && i != k)
        mixed + theta*empty[r]*T[r,i]
    end
    function fourth(r)
        sum(B[r,a]*pair[r,mate[a]] for a in 1:6) -
        empty[r]*sum(B[r,a]*B[r,a+1] for a in (1,3,5)) +
        theta*sum(T[r,i]*single[r,i] for i in 1:4)
    end
    t = [sum(gate[r]*triple(r,i) for r in 1:n)/mass for i in 1:4]
    f = sum(gate[r]*fourth(r) for r in 1:n)/mass
    k = f - sum(t .* one) - sum(two[a]*two[a+1] for a in (1,3,5)) +
        2*sum(two[mate[a]]*one[i]*one[j] for (a,(i,j)) in enumerate(pairs)) -
        6*prod(one)
    (; score=k/(theta^2*h2), triples=t, fourth=f)
end

@testset "Ordinary fourth contrasts with fixed response fits" begin
    # Disjoint bit masks implement commuting square-zero sources.
    function multiply(x,y)
        z = zero(x)
        for i in 0:15, j in 0:15
            iszero(i & j) && (z[1+i+j] += x[1+i]*y[1+j])
        end
        z
    end
    function series(x,logarithm)
        term = zero(x)
        term[1] = 1
        result = logarithm ? zero(x) : copy(term)
        for j in 1:4
            term = multiply(term,x)
            result += term*(logarithm ? (-1)^(j-1)//j : 1//factorial(j))
        end
        result
    end
    C = Complex{Q}
    singles = [1,2,4,8]
    pairs = [3,12,5,10,9,6]
    triples = 15 .- singles
    h2 = Q(1,7)
    B = C[1 im 2 3 -im 2; im 3 1 4 2 -1]
    T = C[1 im 0 -2; 1+im -3 4 2im]
    F = C[5+im,1-3im]
    for p in (Q(1,5),Q(1,2),Q(2,3)), q in -2:2
        weights = Q[p,1-p]
        diffs = C[]
        for theta in (Q(1,3),Q(1,6),Q(1,12))
            moments = zeros(C,2,16)
            for r in 1:2
                k = zeros(C,16)
                k[1 .+ singles] = theta*C[1+q*im,2r,3-q,im*r+q]
                k[1 .+ pairs] = B[r,:] + theta^2*C[r+q,1,im,q^2,-r,2]
                k[1 .+ triples] = theta*T[r,:]
                k[16] = theta^2*F[r]
                moments[r,:] = weights[r]*series(k,false)
            end
            u = vec(sum(moments,dims=1))
            u[1] -= 1
            s = moments[:,1 .+ singles]
            b = moments[:,1 .+ pairs]
            fit = ordinary_contrast(theta,h2,weights,ones(Q,2),s,b,B,T)
            raw = series(u,true)[16]/(theta^2*h2)
            push!(diffs,raw-fit.score)
            u[1 .+ triples] = fit.triples
            u[16] = fit.fourth
            @test fit.score == series(u,true)[16]/(theta^2*h2)
            @test ordinary_contrast(theta,h2,3weights,ones(Q,2),3s,3b,B,T) == fit
        end
        # All omitted terms are a constant plus theta^2 times a constant.
        @test 4diffs[2]-diffs[1] == 3*sum(weights .* F)/h2
        @test 4diffs[3]-diffs[2] == 3*sum(weights .* F)/h2
    end
    s = zeros(C,2,4)
    b = zeros(C,2,6)
    b[2,2] = 2
    fit(g) = ordinary_contrast(Q(1),h2,Q[2,0],g,s,b,B,T)
    @test fit(Q[0,1]).fourth == B[2,1]
    @test fit(Q[0,1//2]).fourth == B[2,1]/2
    @test fit(Q[0,0]).fourth == 0
    @test_throws ArgumentError fit(Q[1,2])
    @test_throws DimensionMismatch fit(Q[1])
    @test_throws ArgumentError ordinary_contrast(Q(1),h2,zeros(Q,2),ones(Q,2),s,b,B,T)
    # Omitting one variable removes any dependence on the parity coupling.
    for omitted in 0:3, i in 0:15
        j = xor(i,1<<omitted)
        @test iseven(count_ones(i)) != iseven(count_ones(j))
    end
    a0,a1,a2,a3 = 4220,3160,4120,3060
    @test max(90-499//100*421,(200-a0)//2,(100-a2)//2) == -2010
    @test max(231-499//100*129,(480-a0)//2,(2240-a3)//2,(2340-a1)//2) == -410
    @test max(760-2010,4000-2*2010,380-410,10-2010) == -20
    @test 4010+max(200-a0,100-a2,240-2000-a1) == -10
    @test 2010+380+max(100-a1,240-2000-a0,-a3) < -10
    @test 4010+max(90-a2,470-2000-a1,90+380-2000-a1) <= -20
    @test 10+380-410 == -20
    @test [2*420,420+128,420,128] == [840,548,420,128]
end

"""
    exit_moments(V, gate, signal, reference, meter, order)

Return the gated moments for one marked subset in Appendix AB.7. Columns
of V are polynomial tests at the exits. Each entry of signal estimates a
joint reference-column entry at that exit, without conditioning on it.
Normalize each quadrature by all copies at its setting. Use the same
ungated all-zero probability reference for every subset. For order zero
use the joint all-zero frequencies as signal. Enter zero test values off
the gate if the reader is undefined there.
"""
function exit_moments(V::AbstractMatrix, gate::AbstractVector, signal::AbstractVector,
                      reference::Real, meter::Real, order::Integer)
    size(V,1) == length(gate) == length(signal) || throw(DimensionMismatch("exit rows"))
    0 < reference <= 1 && isfinite(meter) && meter > 0 && 0 <= order <= 4 ||
        throw(ArgumentError("reference probability, meter or order"))
    all(isfinite,V) && all(isfinite,signal) && all(x -> x isa Real && 0 <= x <= 1,gate) ||
        throw(ArgumentError("invalid exit data"))
    scale = meter isa Integer ? big(meter) : meter
    factor = scale isa Integer && reference isa Integer ? scale^order//reference : scale^order/reference
    (transpose(V)*(gate .* signal)) .* factor
end

@testset "Joint exit records and uniform polynomial tests" begin
    Qr = Rational{BigInt}
    Cr = Complex{Qr}
    # Three histories at each exit, including one with zero reference.
    w = Cr[1 -1+im 2im; im 1 -im; 1 -1 0]
    gate = Qr[1//3,1,1//2]
    V = Cr[1 im; 1 1-im; 1 -2]
    for meter in Qr[13,17]
        x = Cr[1 im -2; 3 -im 1] ./ meter
        a = Cr[3//5 0 (4//5)*im; -(4//5)*im 3//5 -9//41]
        b = Qr[4//5 1 3//5; 3//5 4//5 40//41]
        arm(j,r,h) = r == 0 ? one(Cr) : r == 1 ? a[j,h] : b[j,h]
        # Keep both spare levels in Z, dropping only the common scalar 1/2.
        Y = hcat((w * [prod(x[i,h] for i in 1:2 if !iszero(t & (1<<(i-1))); init=one(Cr)) *
                       arm(1,r,h)*arm(2,s,h) for h in 1:3]
                  for s in 0:2 for r in 0:2 for t in 0:3)...)
        Z = sum(abs2,Y)
        ref = Y[:,1]
        freq = abs2.(ref) / Z
        q = sum(freq)
        @test 0 < q < 1 && iszero(freq[3])
        @test sum(gate .* freq) < q
        @test exit_moments(V,gate,freq,q,meter,0)[1] == sum(gate .* freq)/q
        @test sum(abs2,Y[:,[1+(t&7)+12*(t>>3) for t in 0:15]]) < Z
        for mask in 1:15
            column = Y[:,1+(mask&7)+12*(mask>>3)]
            # Difference of probabilities times the eigenvalue 1/2.
            readout(phase) = (abs2.(ref .+ phase*column) .- abs2.(ref .- phase*column))/(4Z)
            signal = readout(1) + im*readout(-im)
            @test signal == conj.(ref).*column/Z
            @test iszero(signal[3])
            m = vcat(x,a) .* meter
            bare = w * [prod(m[i,h] for i in 1:4 if !iszero(mask & (1<<(i-1)))) for h in 1:3]
            exact = [sum(V[r,j]*gate[r]*conj(ref[r])*bare[r] for r in 1:3)/sum(abs2,ref)
                     for j in axes(V,2)]
            @test exit_moments(V,gate,signal,q,meter,count_ones(mask)) == exact
        end
    end
    @test_throws ArgumentError exit_moments(V,gate,zeros(Cr,3),0,1,1)
    @test_throws ArgumentError exit_moments(V,gate,zeros(Cr,3),1,1,5)
    @test_throws DimensionMismatch exit_moments(V,gate[1:2],zeros(Cr,3),1,1,0)

    # Linear tests on two collinear coordinates have rank one. Enumerate
    # sampling exactly, including correlations between value and outcome.
    p = Qr[1//2,1//4,1//4]
    y = Qr[-1,1,1]
    Z = Cr[1,im,-im]
    @test !iszero(y) && iszero(det(transpose(hcat(y,2y))*hcat(y,2y)))
    mu = sum(p .* Z .* y)
    for n in 1:4
        error = sum(prod(p[i] for i in draw)*abs2(sum(Z[i]*y[i] for i in draw)/n-mu)
                    for draw in Iterators.product(ntuple(_ -> 1:3,n)...))
        @test error == (1-abs2(mu))/n
        @test error <= 1//n
    end
    # Fixed degrees and r = O(P^15). Powers for N=P^2030 in the text.
    degrees = [1680,1400,980,700,280]
    powers = [6700,5400,6600,5300,6400]
    costs = 2 .* (powers .+ 2030 .* (0:4)) .+ (15-2*499//100) .* degrees
    @test maximum(costs) == 152228//5
    @test maximum(costs) < 30446
end

@testset "Empty and pair measurements at one and two scales" begin
    # An asymmetric law with complex bilinear products, imperfect fits
    # and a quadratic rounding correction. No single or triple data.
    C = Complex{Q}
    w = Q[1,2,4]/7
    B = C[1 im 2 3 -im 2; im 3 1 4 2 -1; 2 1-im im 1 -1 1+im]
    E = C[1 im -2 1 1 -3; -1 2 1-im 3 1 2; im 1 -1 2 -im 1]
    avg(X) = vec(transpose(w)*X)
    product(x,y) = sum(x[k]*y[k+1] for k in (1,3,5))
    pooled(X) = sum(w[i]*product(X[i,:],X[i,:]) for i in 1:3)
    V = pooled(B)-product(avg(B),avg(B))
    @test !isreal(V) && !iszero(pooled(E))
    missing = zeros(C,3,4)
    for d in (Q(0),Q(1,100),Q(-1,20))
        F = B+d*E
        base = V-d^2*pooled(E)
        function model(J,q)
            # Perturb the already normalized rows. The exact empty
            # denominator below changes at both scales and every rim.
            t = 1/J
            a = (1+q^2)*Q[1,-3,2]/19
            K = ((1+im)*q+2q^2)*E
            empty = w+t*a
            pairs = w.*B+t*K
            mass = 17+q+J
            # theta=1, h2=1 leaves the unscaled V2 numerator.
            num = ordinary_contrast(Q(1),Q(1),mass*empty,ones(Q,3),
                                    missing,mass*pairs,F,missing).score
            u = avg(B)
            v = vec(sum(K,dims=1))
            lin = sum(product(F[i,:],K[i,:])+product(K[i,:],F[i,:])-
                      a[i]*product(F[i,:],F[i,:]) for i in 1:3) -
                  product(u,v)-product(v,u)
            @test num == base+t*lin-t^2*product(v,v)
            (;num,lin,tail=-t^2*product(v,v))
        end
        function balanced(J,a)
            var = Q(1,3)
            weights = [(var+a^2+a)/2,1-var-a^2,(var+a^2-a)/2]
            rows = [model(J,a+k) for k in -1:1]
            [sum(weights.*getproperty.(rows,l)) for l in (:num,:lin,:tail)]
        end
        for J in Q[49,144], a in Q[-1//2,-1//7,0,1//3,1//2]
            b = a > 0 ? Q(-1,5) : Q(2,5)
            x = balanced(J,a)
            y = balanced(2J,b)
            @test y[2] == x[2]
            @test 2y[1]-x[1] == base+2y[3]-x[3]
            @test model(J,a).lin != model(2J,b).lin
        end
    end
    @test 2*2010 == 4020
    @test max(360+2*100,520+100,520+90) == 620
    @test 620-4000 == -3380 < 680-4000
    @test 4010+max(200-4220,100-4120,-4020) == -10
end

"""
    nearest_design(N, scales, offsets, tol)

Check one square interpolation matrix for AA.3. Each row of offsets
approximates the certified nearest errors (one per type) to within tol.
Use rational inputs. The first row of transform isolates N*V/h².
Column order of the design is J/N, 1, linear terms, then q_i*q_j
for i ≤ j with i outermost. gain bounds the true inverse infinity norm.
"""
function nearest_design(N::Integer, scales::AbstractVector{<:Integer},
                        offsets::AbstractMatrix{<:Union{Integer,Rational}},
                        tol::Union{Integer,Rational})
    n,r = size(offsets)
    length(scales)==n==1+binomial(r+2,2) || throw(DimensionMismatch("quadratic design"))
    base = big(N)
    base >= 1 && all(j -> base <= j <= 2base, scales) && 0 <= tol <= 1 ||
        throw(ArgumentError("scale or error tolerance"))
    q = Q.(offsets)
    all(x -> abs(x) <= 1//2, q) || throw(ArgumentError("nearest error outside cube"))
    rows = hcat(BigInt.(scales) .// base, ones(Q,n), q,
                (q[:,i].*q[:,j] for i in 1:r for j in i:r)...)
    iszero(det(rows)) && throw(ArgumentError("singular design"))
    transform = inv(rows)
    c = maximum(sum(abs, transform; dims=2))
    margin = 1 - c*(n-2)*Q(tol)
    margin > 0 || throw(ArgumentError("refine the offsets or change scales"))
    (; transform, gain=c/margin)
end

@testset "Nearest rounding on a fixed area palette" begin
    # A four-colour example with every triple present. In the modular
    # prescription, the requested triangle alone has a simple area zero.
    primes = BigInt[101,103,107,109]
    moduli = primes.^2
    period = prod(moduli)
    ref = BigInt[0 0 0 0; 1 0 0 0; 0 1 0 0; 0 0 1 0]
    residues = zero(ref)
    for (i,p) in enumerate(primes)
        m = p^2
        a = period ÷ m
        row = BigInt[0 0 0 0; 1 0 0 0; 0 1 0 1+p; 2 3 4 0]
        residues[vcat(setdiff(1:4,i),i),:] .+= a*invmod(a,m).*row
    end
    den = 10000period+1
    points = ref + mod.(residues-ref,period) .// den
    @test maximum(abs,points-ref) < 1//10000
    lor(x,y) = sum(x[1:3].*y[1:3])-x[4]*y[4]
    function area2(i)
        a,b,c = setdiff(1:4,i)
        x = points[b,:]-points[a,:]
        y = points[c,:]-points[a,:]
        (lor(x,x)*lor(y,y)-lor(x,y)^2)/4
    end
    for i in 1:4
        t = area2(i)
        @test t > 0
        for (j,p) in enumerate(primes)
            @test !iszero(denominator(t)%p)
            @test iszero(numerator(t)%p) == (i==j)
            @test !iszero(numerator(t)%p^2)
        end
    end

    # Use two actual area ratios above. Certify nearest spins by squaring.
    N = big(10)^24+11
    js = vcat(N .+ [0,1,2,3,4,5],2N)
    function offsets(bits)
        D = big(2)^bits
        [begin
            y = J^2*area2(i)
            a = isqrt(fld(numerator(y)*D^2,denominator(y)))//D
            k = round(BigInt,a)
            @test (2k-1)^2 < 4y < (2k+1)^2
            k-a
        end for J in js, i in 1:2]
    end
    q = offsets(100)
    z = offsets(160)
    tol = Q(1,big(2)^100)
    @test maximum(abs,q-z) < tol
    fit = nearest_design(N,js,q,tol)
    x = js .// N
    @test fit.transform*x == Q[1,0,0,0,0,0,0]
    @test fit.gain >= 1
    for v in (q,z)
        a,b = eachcol(v)
        for m in (1,7,big(10)^9)
            slope = m^2*(3+2im)
            scores = slope*x .+ m .* (4 .+ a .- im.*b .+ a.^2 .+ (2-im).*a.*b .- b.^2)
            c = fit.transform*scores
            oracle = [slope,4m,m,-im*m,m,(2-im)*m,-m]
            err = v === q ? zero(Q) : 15m*fit.gain*tol
            @test maximum(abs2,c-oracle) <= err^2
        end
    end
    @test_throws ArgumentError nearest_design(N,js,hcat(q[:,1],q[:,1]),tol)
    @test_throws ArgumentError nearest_design(N,js,hcat(-x/5,q[:,1]),tol)
    @test_throws ArgumentError nearest_design(N,js,q,1)
    @test_throws ArgumentError nearest_design(N,js,q .+ 1,tol)
    @test_throws DimensionMismatch nearest_design(N,js[2:end],q,tol)
end
end
