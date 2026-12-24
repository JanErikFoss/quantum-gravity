# Reproducing the finite checks

These controls accompany *Graviton Scattering, Probe Entanglement and Binding Energy in Lorentzian EPRL Spin Foams*. They test finite identities, signs, distances, model examples and powers in the estimates. They do not evaluate the growing signed integral, establish uniform estimates or certify a joint geometric family.

The proofs in Appendices G–V are analytical. The original archive predates them. For Appendices G–Q, use the nineteen entries below in the loop under Replay (9,514 assertions). The [review guide](review.md) gives the independent mathematical checks.

- For boundary and binding terms run `direct_exterior`, `joint_delay`, `earlier_shell`, `stack_tides`, `shell_vacuum` and `tidal_pair`.
- For the two frequency sheets and covariance run `soft_fluctuations`, `soft_preparation`, `soft_quadratures`, `tidal_transfer`, `tidal_window` and `radiative_test`.
- For the two reciprocal tests run `driven_legs`, `forced_motion` and `selected_scattering` (2,782 assertions). The first checks the weak force powers, the second checks the moving lift and the third checks the original exchange algebra. The Appendix P block below checks the new exponents.
- For the launch and low-frequency extension run `soft_dynamics` and `soft_scattering` (865 assertions).
- For Appendix Q add `incident_scattering` and `collar_change` (429 assertions). These two and the preceding five wave programs give 4,076 archived assertions. The P and Q blocks below add 107 checks.

For Appendix R use the same loop with these thirteen entries (6,461 assertions, with some overlap with the list above). Run `terminal_slope`, `terminal_depth`, `remote_wave`, `remote_launch`, `active_pivot`, `active_channels`, `return_packets`, `signed_return`, `derivative_trace`, `soft_scattering`, `selected_scattering`, `band_loss`, `end_loss`.

<details>
<summary>Check the exit flux, paired signs, affine moments and cut powers in Appendix R (59 assertions)</summary>

Run this block in Julia 1.12.3. The matrices are finite examples with positive imaginary part. The two negative controls drop a transmitted test or give the histories identical signs. Each leaves a common nonzero mode. The normal equation for the spin foam and its uniform estimates require the proof on pages 93–102.

```julia
using LinearAlgebra, Test
@testset "Exit flux, both histories and cut powers" begin
    # Three diagonal entries followed by xy, xz, yz. The normal is z.
    I6 = Matrix{Int}(I, 6, 6)
    tr = [1,1,1,0,0,0]
    G = Diagonal([1,1,1,2,2,2]) - tr*tr'
    T = hcat([1,-1,0,0,0,0], I6[:,4])
    N = I6[:,3:3]
    U = hcat(T,N)
    @test G*U == hcat(T[:,1],2*T[:,2],[-1,-1,0,0,0,0])
    @test N'*G*N == zeros(Int,1,1)
    for k in 1:6
        w = [1,k,-1,0,k+1,2]
        S = Complex{Rational{BigInt}}.(im*(I6 + w*w') + k*tr*tr')
        B = U - N*((N'*S*U) ./ only(N'*S*N))
        Z = transpose(T)*S*B[:,1:2]
        @test iszero(N'*S*B)
        @test imag(Z) == B[:,1:2]'*imag(S)*B[:,1:2]
        A = Matrix{Int}(I,2,2)
        @test !iszero(det([A -A; Z -conj(Z)]))
        @test iszero([A -A]*[A; A])
        @test iszero([A -A; Z -Z]*[A; A])
    end
    # Telescoping. Affine tail with a finite initial defect.
    for a in -2:2, b in (-1,1)
        u(t) = t < 0 ? 0 : a+b*t+(t==1 ? 3 : 0)
        d(t) = u(t+1)-2*u(t)+u(t-1)
        @test sum(d(t) for t in -1:6) == b
        @test sum(t*d(t) for t in -1:6) == -a
    end
    # Twice the power of L, so each equality is exact.
    h, M, eta, weak, screen = -28, 30, -27, -110, -13
    @test eta-M÷2 == -42
    @test -40+screen < -42
    @test 72+screen <= 60
    @test weak+3M÷2+18 < -42
    @test 2eta-M == -84
    @test 2*(-84)-weak-2h == -2
    @test 2*(-80)-weak-2h == 6
end
```

</details>

<details>
<summary>Check the moving quadratic, projection and release powers in Appendix Q (75 assertions)</summary>

Run this block in Julia 1.12.3. The first example varies a rank-one quadratic along a trial tangent as in (Q.5). The second has a nonzero projection correction. Omitting that term changes the result. The powers use the enlarged velocity bound of Appendix P.

```julia
using LinearAlgebra, Test
@testset "Moving quadratic and release" begin
    # G = lambda * n * transpose(n), n = (-s-c*s^2,1).
    # b(s) = (a,e+s*a), D(s) = (0,(1+2c*s)*a).
    for c in (-3,2), a in (2,-1), e in (-2,3), s in (-1//3,0//1,2//5)
        t = s+c*s^2
        lam = 1+s+s^2
        u = e-c*s^2*a
        G = lam * [-t,1] * transpose([-t,1])
        b = [a,e+s*a]
        @test transpose(b)*G*b == lam*u^2
        @test (1+2s)*u^2 - 4c*s*a*lam*u ==
              2*transpose([0,-2c*s*a])*G*b + (1+2s)*u^2
        if s == 0
            @test 2*(e^2-2c*a*e) == 2e^2 - 2*transpose([0,2c*a])*G*b
        end
    end
    # A tilted section. Test the nonzero projection defect by ordinary transpose.
    for k in (-2,1,3)
        E = [1 0; 0 1; k 1]
        H = Diagonal([2,3,0])
        R = E*Diagonal([1//2,1//3])*transpose(E)
        C, r = [2,5,-1], [1,k,4]
        P = I-R*H
        d = C-H*r
        @test H*R*H == H
        @test transpose(C)*P*r != 0
        @test 2*transpose(C)*R*C - (4*dot(C,r)-2*dot(r,H*r)) ==
              2*transpose(d)*R*d - 4*transpose(C)*P*r
    end
    # Powers of L in units of 1/800. Hinv denotes 1/h.
    Hinv, eta, A, X, F, M, b = 11200, -10800, -963, 11600, -32400, 12000, -44000
    @test 2Hinv+2A+X+F == -326
    @test 2Hinv+2A+2eta == -1126
    @test Hinv+2eta+7600 == -2800
    @test Hinv+A+eta == -563
    @test Hinv+2M÷5+X+F == -4800
    @test b+7200+3200 == -33600
    @test -Hinv-M-10400-200 == -33800
    @test 2eta-M == -33600
    @test 2eta+Hinv-b÷2 == 11600
    @test 2*(2eta-M)+2Hinv-b == -800
end
```

</details>

<details>
<summary>Check the reciprocal identity and the exponents in Appendix P (32 assertions)</summary>

Run this block in Julia 1.12.3. Powers are scaled by 800. The third coordinate in the example represents a motion. The last assertion checks that Hermitian substitution would change the complex test.

```julia
using LinearAlgebra, Test
@testset begin
    # Powers in units of 1/800
    H, S, eta, K, Z, G, F = 11200, 18000, -10800, -4800, 6000, 3837, -32400
    A = K+G
    @test H-S+A+12000+K == H+A+eta == H+Z+G+2eta == -563
    @test H+A+F+S == -4163
    @test H+Z+G+11600+F == 237
    @test H+12000+Z+400+F == -2800
    rate = K+Z-1600+24
    @test rate == -376
    @test S-H+rate == 6424
    @test -44000+S+6424+H == -8376
    @test 2rate == -752
    for k in 1:6
        C = Complex{Rational{BigInt}}
        Z0 = C[1 0; 0 1; k 1]
        W = C[1 0; 0 1; 0 0]
        H0 = W*C[3+im im; im 2-im]*transpose(W)
        R = Z0*inv(transpose(Z0)*H0*Z0)*transpose(Z0)
        P = Z0*transpose(W)
        B = C[1 0 0]
        a = vec(transpose(B)) + C[1,2im,-3]/125
        j = C[1+im,k-im,im]
        @test H0*R*a == transpose(P)*a
        @test transpose(P)*transpose(B) == transpose(B)
        @test transpose(a)*R*j == transpose(j)*R*a
        @test dot(a,R*j) != transpose(j)*R*a
    end
end
```

</details>

## A late shell on the same return in Appendix R.7

Run this block with Julia 1.12.3. The first tests use 192-bit floating point at the extremal slopes of the sphere. The last tests use exact arithmetic on two conjugate histories. Both compact tests are needed. A purely imaginary same-copy term survives even with zero opposite-copy contraction. For the underlying cut, flux and sign controls also run `earlier_shell`, `forced_motion`, `soft_fluctuations`, `tidal_transfer`, `late_tides`, `driven_readout`, `stack_tides` and `shell_vacuum` under Replay.

~~~julia
using LinearAlgebra, Test

@testset "Late shells and the centered output" begin
    # Extremal p/M at fixed t/D, with and without a thickened shell.
    setprecision(BigFloat, 192) do
        slope = sqrt(big(3)) / 6
        left = (1//6 - 1//32) / (29 - slope)
        right = (1//6) / (29 + slope)
        levels(t, width) = (1//6 - 29t) .+ (-1, 1) .* slope .* (t + width)
        @test left < 1//200 < right
        @test levels(left, 1//1000000)[2] > 1//32
        @test levels(right, 1//1000000)[1] < 0
        for t in (48//10000, 1//200, 56//10000)
            lo, hi = levels(t, 1//1000000)
            @test 0 < lo < hi < 1//32
            @test (2t + 1//210) / (1 - 1//100) < 19//1000
        end
    end

    # Three powers at fixed r and at the lower endpoint, ignoring logs.
    for a in (0, 2//5)
        errors = (-14 + 1//2 - 3a/2, -14 - a, -55//2 + 14 + (1+a)/2)
        @test maximum(errors) == -13 + a/2
        @test maximum(errors) + 15//2 < 0
    end

    # Exact conjugate histories. t measures leakage into the common output.
    for a in (-3, -1, 1, 3), b in (0//1, 1//100), t in (0//1, 1//81, 1//10)
        R = Rational{BigInt}[b+t -t; -t b+t]
        H = R + im * Diagonal([a, -a])
        m = [1, 0]
        x = H \ m
        p2 = real(dot(x, R*x))
        @test p2 == real(x[1])
        @test x[2] == t / (a^2 + b*(b+2t))
        @test 0 <= real(x[2]) <= p2 <= (b+t)/a^2
        for (u, sign) in (([1//a, 0], 1), ([0, 1//a], -1))
            target = sign == 1 ? m : reverse(m)
            @test H*u - sign*im*target == R*u
            @test transpose(u)*H*x == dot(m, u)
            @test abs2(transpose(u)*R*x) <= dot(u, R*u)*p2
        end
        if t == b == 0
            @test x[2] == 0 && x[1] == -im*(1//a)
        end
    end
end
~~~

## Covariance at the grid scale in Appendix R.8

The first block checks the two profile equations and the normalization in (R.10)–(R.12). Julia 1.12.3 gives 170 assertions. The linear solve uses arbitrary precision rational arithmetic and includes a case where each one-history matrix is singular. It compares two different real retarded contacts with the same antisymmetric part. The second test uses Float64 to evaluate the curvature columns directly. A five-point Fourier sum models one pair of opposite momenta. The factor for the physical three-dimensional grid comes from spatial Parseval.

~~~julia
using LinearAlgebra, Test

# Columns are the centered contractions against all real output tests.
# Solve for both profile lists and the output at once, even if one
# history by itself has a singular coefficient matrix.
function profile_response(B, J, retarded)
    n, m = size(B)
    P = B' * J * B
    plus  = (1//4)*I + im*P
    minus = (1//4)*I - im*P
    zero_block = zeros(eltype(B), m, m)
    rows = [plus zero_block im*B'
            zero_block minus -im*B'
            B -B zeros(eltype(B), n, n)]
    @test retarded' - retarded == 2J
    data = [(B'*retarded' - B'*retarded)
            zeros(eltype(B), m, n)
            -im*Matrix{eltype(B)}(I,n,n)]
    sol = rows \ data
    @test rows*sol == data
    return sol[2m+1:end, :]
end

function curvature_column(p, h)
    vec([(p[i]*p[k]*h[j,l] - p[i]*p[l]*h[j,k] -
          p[j]*p[k]*h[i,l] + p[j]*p[l]*h[i,k])/2
         for i=1:4, j=1:4, k=1:4, l=1:4])
end

@testset "Both frequency sheets at the value grid" begin
    T = Rational{BigInt}
    J = T[0 -1; 1 0]
    for B in (T[1//2 0; 0 1//2], T[1 0 0; 0 2 0], T[1 0; 0 1//4],
              T[1 0 1; 1 1 2], T[1 2 0 1; 2 0 1 2]/7)
        C = 4 * B * B'
        response = profile_response(B, J, T[1 2; 0 3])
        @test response == (inv(C) + J'*C*J)/2 - im*J
        @test response == response'
        excess = real(response) - I
        @test excess + J'*excess*J == ((C-I)*inv(C)*(C-I) + J'*(C-I)*inv(C)*(C-I)*J)/2
        @test (iszero(excess) == (C == I))
        if det(C) == 1
            @test real(response) == inv(C)
        end
        @test imag(response) == -J
        @test real(det(response)) >= 0
        @test response == profile_response(B, J, T[-1 3; 1 2])
        @test iszero(det(response)) == (det(C) == 1)
    end
    # A normalized real harmonic at k and its opposite. Use all tensor
    # entries with equal weight, equivalent to an orthonormal basis.
    for angle in (0.0, 0.37, 1.2), k in (0.125, 1.0, 3.0), s in (-1, 1)
        u = [cos(angle), sin(angle), 0, 0]
        v = [0, 0, 1, 0]
        a = [-sin(angle), cos(angle), 0, 0]
        t = [0, 0, 0, 1]
        h = ((u*u' - v*v')/sqrt(2), (u*v' + v*u')/sqrt(2))
        D = [hcat((curvature_column(k*(r*a - s*t), H) for H in h)...) for r in (1,-1)]
        @test D[1]'*D[1] ≈ 4k^4*I
        @test norm(D[1]'*D[2]) < 1e-12*k^4
        for gamma in (0.37, 2.0), spacing in (0.2, 0.75)
            rho = 2/(gamma*k)
            cols = [vcat(cospi(2j/5)*D[1]', -sinpi(2j/5)*D[1]',
                         cospi(2j/5)*D[2]',  sinpi(2j/5)*D[2]') for j in 0:4]
            G = sqrt(rho / (5spacing^3)) * hcat(cols...)
            @test 4G*G' ≈ (16k^3/(spacing^3*gamma))*I
        end
    end
end
~~~

### Broad tests

Run this block in Julia 1.12.3 for 294 checks. Spatial Parseval uses floating point and the factors in the scale estimate use exact rationals. The last control shows how an extra order-one pair would change the estimate. The existence and strength of a transmitted test on the actual spin sum require the proof in R.8.

~~~julia
using LinearAlgebra, Test

@testset "Variance at the value grid" begin
    # A three-dimensional grid of spacing proportional to 1/mu.
    # Spatial Parseval for two distinct harmonics and an alias control.
    for n in (7, 9, 11)
        sites = [(i,j,k) for i in 0:n-1 for j in 0:n-1 for k in 0:n-1]
        modes = [(1,1,0), (-1,0,1)]
        signals = [sum(c * cispi(2*sum(q .* x)/n)
                       for (q,c) in zip(modes, (2+3im, 1-im))) for x in sites]
        @test sum(abs2, signals) / n^3 ≈ 15
        shifted = [cispi(2*(x[1]+n*x[3])/n) for x in sites]
        @test norm(shifted - [cispi(2*x[1]/n) for x in sites]) < 1e-12
    end

    # k^4 from squared curvature, k^(-1) from the shell density,
    # mu^(-6) from the grid normalization and mu^3 from Parseval.
    for mu in (1//big(11), 1//big(47)), j in 1:12
        delta = 1//big(2)^j
        k = delta*mu
        gain2 = (k^2/mu^3)^2 * mu^3/k
        @test gain2 == delta^3
        @test (mu^3/k^3)^2 * (k/mu)^3 == inv(gain2)
        # Least loss under a fixed difference on one resolved mode.
        # If the common component is not controlled, only a lower bound follows.
        for common in (0, 1, 1+2im)
            plus, minus = common+1//2, common-1//2
            loss = (abs2(plus)+abs2(minus))/(4gain2)
            @test abs2(plus-minus) == 1
            @test (loss == 1/(8gain2)) == iszero(common)
            @test loss >= delta^(-3)/8
        end
        # Restore one independent annular pair with order-one gain.
        @test 1/(8*(1+gain2)) <= 1//8
    end
end
~~~

### Can mixing soft and hard profiles remove the excess?

Run this block independently in Julia 1.12.3 with `--startup-file=no --check-bounds=yes --threads=1 -O1` for 405 assertions in exact rational arithmetic. The soft synthesis has squared gain proportional to k³ for k = r⁻². The grid and hard pair may couple through the real and imaginary parts of the precision. The checks compare the measured diagonal with real loss and test the lower bound on every real direction by all principal minors. The last example weakens the real precision in the soft pair in proportion to k³. It recovers unit covariance in this finite system, outside the uniform lower bound of X.2. It provides no estimate for the actual prepared spin sum.

~~~julia
using LinearAlgebra, Test

# Soft and hard two-dimensional real screens, with a redundant profile.
# B, J and Q act on the incoming profiles as in the R.8 control.
function check_loss(B, J, Q, lower)
    n, m = size(B)
    T = eltype(B)
    P = B' * J * B
    S = real(Q)
    Z = zeros(T, m, m)
    rows = [Q+im*P Z im*B'
            Z conj(Q)-im*P -im*B'
            B -B zeros(T,n,n)]
    rhs = [2B'*J
           zeros(T,m,n)
           -im*Matrix{T}(I,n,n)]
    sol = rows \ rhs
    @test rows * sol == rhs
    a, b, K = sol[1:m,:], sol[m+1:2m,:], sol[2m+1:end,:]
    @test K == K'
    @test imag(K) == -J
    @test real(K) == real(a'*S*a + b'*S*b)
    # Test all real directions by the principal minor criterion in
    # four dimensions, including semidefinite limits.
    floor = real(K) - 2lower * inv(4B*B')
    for mask in 1:(2^n-1)
        inds = [j for j in 1:n if !iszero(mask & (1 << (j-1)))]
        @test det(floor[inds,inds]) >= 0
    end
    return real(K)
end

@testset "Mixed profile costs and the soft variance bound" begin
    T = Rational{BigInt}
    J = T[0 -1 0 0; 1 0 0 0; 0 0 0 -1; 0 0 1 0]
    v = T[1, 2, -1, 0, 1]
    W = T[0 1 2 0 1; 1 0 -2 1 2; 2 -2 1 1 0; 0 1 1 -1 2; 1 2 0 2 -1]
    for r in (1, 2, 4, 16, 64)
        t = inv(T(r)^3)
        S = Diagonal(T[t, t, 1, 1])
        B = hcat(S, zeros(T,4))/2
        for z in (-1, 0, 1)
            Q = Matrix{T}(I,5,5)/4 + (z^2*(v*v') + im*z*W)/8
            K = check_loss(B, J, Q, 1//4)
            @test K[1,1]*t^2 <= 8
            if z == 0
                @test K == (S^2 + inv(S)^2)/2
            end
        end
        # Let the precision on the two soft coordinates tend to zero.
        Q = Diagonal(T[t^2, t^2, 1, 1, 1])/4
        @test check_loss(B, J, Q, t^2/4) == I
    end
end
~~~

## Recovering vacuum covariance at the grid scale in Appendix R.9

Run this block on its own with Julia 1.12.3, `--startup-file=no --threads=1 -O1 --check-bounds=yes`. The 271 assertions use arbitrary precision rationals. The cutoff values sample the algebra in the three regions of (R.13). The finite screen uses a convenient dimensionless gain and unit multiplier. It checks both history equations at soft, transition and higher frequencies. The four-site calculation distinguishes compression of a covariance from compression of its inverse. These checks cannot establish the uniform Fourier estimates, signed comparison or interaction limits.

~~~julia
using LinearAlgebra, Test

# Rational samples of the two cutoffs, with a0 = 4 and m = 1.
# Only endpoint values and the range enter these algebra tests.
function grid_gain(t, k)
    w = k <= 1 ? 0 : k >= 2 ? 1 : 3//5
    z = t*k
    psi = z <= 1 ? 1 : z >= 2 ? 0 : 2//5
    q = iszero(k) ? 0 : (1-psi)/k^3
    f = 1/t^3 + (1-w^2)*(t^3*psi + q)/4
    return w, psi, f
end

@testset "Grid precision through the transition" begin
    T = Rational{BigInt}
    J = T[0 -1; 1 0]
    I2 = Matrix{T}(I,2,2)
    for t in T[2,4,16,64]
        for k in T[1/(4t), 1/t, 3/(2t), 25/(16t), 2/t, 1, 3//2, 25//16, 2, 4]
            w, psi, f = grid_gain(t, k)
            @test t^-3 <= f <= t^3
            c = w^2 + 4k^3*f
            e = (c-1)^2/(2c)
            if t*k >= 2
                @test c == 1 + 4k^3/t^3
                @test e <= 8k^6/t^6
            else
                @test c == 1 + psi*((t*k)^3-1) + 4k^3/t^3
                @test e*(t*k)^3 <= 64
            end
            # Same wave and grid maps on two real screen coordinates.
            # Use a rational grid column pair with squared length k^3
            # whenever k is a square. Otherwise test the scalar form.
            @test (c+inv(c))/2 == 1+e
            s = isqrt(numerator(k)) // isqrt(denominator(k))
            s^2 == k || continue
            B = hcat((T(w)/2)*I2, s^3*I2)
            Q = Diagonal(T[1,1,inv(f),inv(f)])/4
            @test B*inv(Q)*B' == c*I2
            P = B'*J*B
            Z = zeros(T,4,4)
            H = [Q+im*P Z im*B'
                 Z Q-im*P -im*B'
                 B -B zeros(T,2,2)]
            b = [2B'*J; zeros(T,4,2); -im*I2]
            sol = H \ b
            @test eltype(sol) == Complex{T}
            @test H*sol == b
            @test sol[9:10,:] == (1+e)*I2-im*J
        end
        # Four sites with real even multiplier. Keep only sites 1,2,4.
        U = T[1 1 1 1; 1 0 -1 0; 1 -1 1 -1; 0 1 0 -1]
        vals = [grid_gain(t,k)[3] for k in T[0,1,2,1]]
        G = inv(U)*Diagonal(vals)*U
        keep = [1,2,4]
        A = G[keep,keep]
        Q = inv(4A)
        @test eltype(Q) == T
        @test issymmetric(Q)
        @test inv(Q) == 4A
        @test Q != inv(4G)[keep,keep]
        @test inv(Q)*T[2,0,3] == (4G*T[2,0,0,3])[keep]
    end
    # Strict power margins after arbitrary fixed logarithmic losses.
    @test 1 + 37//5 == 42//5 < 199//20 < 10
    @test 2*(165+4) < 339
    @test 3 + 3 + 9 - 20*3//2 < -6
end
~~~

## Precision and phase in Appendices R.10–R.12

Save this block as `grid_precision.jl` and run `julia --startup-file=no --history-file=no --threads=1 --check-bounds=yes -O1 grid_precision.jl` with Julia 1.12.3. The 909 rational checks for pages 107–109 test the Ricci map, both radiative polarizations, signed elimination, the variance and the real cost after minimizing over wave coefficients. In a finite model with the retarded contact already canceled, deleting the Ricci components before solving gives the wrong variance. The two-column checks test the sign of the skew pairing, the squared distance to its saturation value, a bound on grid work and excess variance summed over both quadratures with a nondiagonal real precision. The coupled example checks the real triangular change, the preserved wave block and the residual radiation. Removing just the cross term restores the excess on the wave plateau. The final example recovers the vacuum at decreasing scales. These controls test the algebra. The uniform estimates on translated currents and the necessity for all fixed shapes require the proofs in R.10–R.12.

~~~julia
using LinearAlgebra, Test

function screen_solve(B, Q, J)
    n, m = size(B)
    T = eltype(B)
    I0 = Matrix{T}(I, n, n)
    W = im*(B'*J*B)
    Z = zeros(T, m, m)
    rows = [Q+W Z im*B'
            Z conj(Q)-W -im*B'
            B -B zeros(T,n,n)]
    data = [2B'*J; zeros(T,m,n); -im*I0]
    x = rows \ data
    @test eltype(x) == Complex{T}
    @test rows*x == data
    return x[1:m,:], x[m+1:2m,:], x[2m+1:end,:]
end

function curvature_product(A, H)
    [A[i,k]*H[j,l] - A[i,l]*H[j,k] - A[j,k]*H[i,l] + A[j,l]*H[i,k]
     for i in 1:4, j in 1:4, k in 1:4, l in 1:4]
end

@testset "Real margin and Ricci components" begin
    T = Rational{BigInt}
    eta = Diagonal(T[1,1,1,-1])
    ric(R) = [sum(eta[i,i]*R[i,j,i,l] for i in 1:4) for j in 1:4, l in 1:4]
    # Ten independent Ricci components and their preimages in four dimensions.
    for j in 1:4, l in j:4
        H = zeros(T,4,4)
        H[j,l] = H[l,j] = 1
        Y = (H - tr(eta*H)*eta/6)/2
        @test ric(curvature_product(eta,Y)) == H
    end
    for (a,b) in ((1,0),(3//5,4//5)), s in (-1,1)
        p = T[a,b,0,-s]
        u, v = T[-b,a,0,0], T[0,0,1,0]
        for H in (u*u'-v*v', u*v'+v*u')
            R = curvature_product(p*p', H)
            @test !iszero(R) && iszero(ric(R))
        end
    end

    J = T[0 -1; 1 0]
    I2 = Matrix{T}(I,2,2)
    Z = zeros(T,2,2)
    for r in T[2,4,32], w in T[0,3//5,1], U in (I2/r, T[1 2; 2 -1]/r, T[1 1; 1 1]/r)
        beta = r^-6
        # One wave pair, two active directions and two Ricci directions.
        B = hcat((w/2)*I2, I2/r^3, Z)
        Q = [I2/4 Z Z; Z beta*I2 im*U; Z im*U beta*I2]
        a, b, K = screen_solve(B,Q,J)
        @test iszero((Q*a)[5:6,:])
        @test iszero((conj(Q)*b)[5:6,:])
        @test !iszero(a[5:6,:]) || !iszero(b[5:6,:])
        D = beta*I2 + U^2/beta
        E = [I2/4 Z; Z D]
        aa, bb, K0 = screen_solve(B[:,1:4],E,J)
        @test a[1:4,:] == aa && b[1:4,:] == bb
        @test K == K0
        C = w^2*I2 + inv(D)/r^6
        @test K == (inv(C)+J'*C*J)/2-im*J
        @test real(K) == real(a'*real(Q)*a + b'*real(Q)*b)
        # Real and imaginary profile equations and the saturation defect.
        S = real(Q)
        A, F = real(a+b), -imag(a-b)
        @test S*A + imag(Q)*F == B'*J
        @test A[1:2,:] == 2w*J
        @test B*F == I2
        @test A'*S*F - F'*S*A == -2J
        @test A'*S*A + F'*S*F == 2real(K)
        defect = A*J + F
        defect2 = F*J - A
        @test defect'*S*defect + defect2'*S*defect2 ==
              2*(real(K)+J'*real(K)*J-2I2)
        # Bound the squared norm of the grid row by its real loss.
        # The Frobenius norm bounds the matrix norm of U.
        Ag, Fg = A[3:6,:], F[3:6,:]
        budget = beta + sum(abs2,U)/beta
        slack = budget*beta*(Ag'*Ag + Fg'*Fg) - I2/r^6
        @test issymmetric(slack) && minimum(diag(slack)) >= 0 && det(slack) >= 0
        # Dropping the Ricci coupling before eliminating it gives a wrong answer.
        @test K != ((w^2+1)+inv(w^2+1))*I2/2-im*J
    end

    # A real off-diagonal block can do what real grid weights alone cannot.
    # d = z^2 is the squared grid gain. h^3 = d*f is the regularized gain.
    R = T[3 -4; 4 3]/5
    for z in T[1//4,1,3], h in T[3//5,12//13,1],
        (w,c) in ((0,1),(3//5,4//5),(4//5,3//5),(1,0))
        Bw, Bg = w*R/2, z*I2/2
        B = hcat(Bw,Bg)
        F = 4Bw'*Bg/(1+c)
        f = h^3/z^2
        A = [I2 F; Z I2]
        Q = A'*[I2/4 Z; Z I2/(4f)]*A
        @test Bg-Bw*F == c*Bg
        @test Q[1:2,1:2] == I2/4
        @test Q[3:4,3:4] - 4Q[3:4,1:2]*Q[1:2,3:4] == I2/(4f)
        C = w^2 + c^2*h^3
        @test B*inv(Q)*B' == C*I2
        _, _, K = screen_solve(B,Q,J)
        @test K == (C+1/C)*I2/2-im*J
        @test (K == I2-im*J) == (w == 1 || h == 1)
        # Removing just the cross block reintroduces excess on the plateau.
        if w == 1
            _, _, bad = screen_solve(B,[I2/4 Z; Z Q[3:4,3:4]],J)
            @test tr(real(bad)) > 2
        end
    end

    # Non-diagonal real grid precision on the wave plateau.
    for r in T[2,4,32], Sg in (I2, T[2 1; 1 3], T[2 1; 1 1])
        B = hcat(I2/2, I2)
        Q = [I2/4 Z; Z r*Sg]
        a, b, K = screen_solve(B,Q,J)
        C = I2 + inv(r*Sg)
        @test 2real(K) == inv(C)+J'*C*J
        @test tr(real(K)) > 2
        @test tr(real(K))-2 == tr((C-I2)*inv(C)*(C-I2))/2
    end

    for r in T[2,4,32]
        # A soft pair with squared normalized gain sigma^3. Recover
        # exactly the vacuum by taking beta/sigma^3 to zero.
        sigma = r^-2
        beta = sigma^3/(4*(1+r^2))
        U = r*beta*I2
        B = hcat(I2/(2r^3), Z)
        Q = [beta*I2 im*U; im*U beta*I2]
        a, b, K = screen_solve(B,Q,J)
        @test K == I2-im*J
        @test beta*I2 + U^2/beta == (sigma^3/4)*I2
        @test beta*(sum(abs2,a[:,1])+sum(abs2,b[:,1])) == 1
        # Even though the principal grid block is I, the cost after
        # minimization over wave coefficients can approach zero.
        S = [(1+beta)*I2 I2; I2 I2]
        @test inv(inv(S)[3:4,3:4]) == beta*I2/(1+beta)
    end
end
~~~

## Wave checks for Appendices S–U

The proofs use the signed sum and its estimates. The programs check identities, examples and margins in those estimates. They cannot establish uniform control of the growing mesh or identify a physical gauge symmetry.

Extract [wave-controls.zip](wave-controls.zip) separately, preserving the two sibling folders. SHA-256 is `e74189fbc1da897849ec24eb5eafc9126e581b6fd77fef1ef51f23bd851b0594`. From its `113-bulk-tensors` directory run the following with Julia 1.12.3 and its standard libraries.

~~~sh
julia --startup-file=no --threads=1 -O1 --check-bounds=yes past_clamp_check.jl
julia --startup-file=no --threads=1 -O1 --check-bounds=yes counting_grid_check.jl
julia --startup-file=no --threads=1 -O1 --check-bounds=yes response_release_check.jl
~~~

| Program | Assertions | Main checks |
| --- | ---: | --- |
| `past_clamp` | 2,430 | One-sided clamping, frame estimates and geometry |
| `counting_grid` | 586 | Spin lattice, phases and boundary sectors |
| `response_release` | 198 | Mixed response, detector losses, projected weights and the free terminal direction |

The first two programs and their six dependencies are from research commit `a80b15e5a8a451da20765c2e3a32c063aecac62a`. The third is included here in full. Its adverse tests distinguish a cancellation on the pair from cancellation on each history. They also exhibit a motion left uncontrolled by the clamped projection.

For the related prior checks, use the original [controls.zip](controls.zip) and the loop under Replay with the following replacement list.

~~~julia
programs = [
    "driven_legs",
    "forced_motion",
    "driven_compatibility",
    "collision_einstein",
    "driven_tides",
    "radiative_test",
    "radiative_slice",
    "entrance_readout",
    "soft_preparation",
    "soft_dynamics",
    "soft_quadratures",
    "tidal_transfer",
    "driven_readout",
    "tidal_window",
    "triangle_current",
    "laboratory_release",
    "detector_split",
    "end_loss",
    "band_loss",
    "selected_scattering",
    "harmonic_tides",
    "motion_slice",
]
~~~

The 22 original programs passed 12,184 assertions. The three additional programs passed 3,214. These counts from 23 December 2026 include repeated test sets called by different entry points and overlap the earlier checks. Do not add the counts to the full archive total.

## Common preparation checks for Appendix V

In an empty Julia 1.12.3 session with standard libraries, paste the block below or save it as `common_preparation_check.jl` and run `julia --startup-file=no --threads=1 -O1 --check-bounds=yes common_preparation_check.jl`. All 286 assertions passed on 23 December 2026.

The first test uses two copies with a shared end, unequal spin weights and an exactly singular uncharged matrix. It compares the correct transpose identity with a conjugated product, tests a load that excites the zero modes and drops the projection on a trial. The second checks the radial integral on homogeneous terms. The last checks the powers for projection, loss and the cubic. The mesh estimates and the sign of the continuum response require the analytical argument.

~~~julia
using LinearAlgebra, Test

@testset "A common preparation for the probe and binding measurements" begin
    R = Rational{BigInt}
    # V has two clamped columns and one common terminal extension.
    # S also admits independent terminal traces. A charge on S
    # need not be diagonal on the regular section of the pair.
    for d in 2:6
        u = R[1,1,0]
        v = R[1,-1,1]
        o = zero(u)
        V = [[u;o] [o;u] [v;v]]
        S = [[u;o] [o;u] [v;o] [o;v]]
        D = Diagonal(repeat(R[1,d,d+2],2))
        proj(B) = B*((B'*D*B)\(B'*D))
        Q = I-proj(V)
        C = D*proj(S)
        @test Q*Q == Q
        @test Q'*D == D*Q
        @test !iszero(C*Q)
        @test iszero((D-C)*V)
        K = transpose(Q)*Diagonal(Complex{R}[2+im,3-im,1+im,2-im,3+im,1-im])*Q
        @test iszero(K*V)
        charge = R[1,-1,-2,0,0,0]
        @test iszero(V'*charge)
        load = R[2,1,0,1,0,1]
        b0 = 1//big(8)
        H0 = K+b0*D
        x0 = H0\charge
        for b in (b0,b0/4), z in R[0,1//3,1]
            Dz = C+z*(D-C)
            H = K+b*Dz
            x = H\charge
            @test Q*x == x
            @test H*(x-x0) == (b0*D-b*Dz)*x0
            @test transpose(x)*(b0*D-b*Dz)*x0 == transpose(charge)*(x-x0)
            @test (b == b0 && z == 1) == iszero(dot(x,(b0*D-b*Dz)*x0)-transpose(charge)*(x-x0))
            trial = Complex{R}[1,2,3,4,1,im]
            dual = H\(Q'*load)
            @test transpose(load)*(Q*trial-im*x) == transpose(dual)*(H*trial-im*charge)
            @test !iszero(transpose(load)*(trial-im*x)-transpose(dual)*(H*trial-im*charge))
            @test !iszero(H\load-Q*(H\load))
        end
    end

    # The two integrations by parts give F'' + 2F'/s
    # for the current paired with a dilated metric F(s).
    for n in 1:16
        @test (n*(n-1)+2*n)*(1//n-1//(n+1)) == 1
        @test n*(n-1)*(1//n-1//(n+1)) != 1
    end

    h,r,m,d,e = -14//1,-2//5,15//1,1//1,-72//5
    eta = max(h+d/2+3*r/2, h+r, -55//2-h+(d-r)/2)
    @test eta isa Rational
    @test eta == -64//5
    @test eta+3*m/2 == 97//10
    @test e+eta+3*m/2 == -47//10
    @test -3*(e+m)/2 == -9//10
    @test 2*e+3*m < 27
    @test 2*e+12*(r-2)+56 < 0
    f = max(3*e,-55-e)
    @test f == -203//5
    @test f+3*m == 22//5
    @test f+2*m == -53//5
    @test 2*(f+2*m)+f+3*m-e == -12//5
    @test -55 - 3*e + 24//5 == -7
    @test e+f+3*m == -10
    @test -e+24//5-e+f == -7
end
~~~

To repeat the 5,293 related assertions in the original archive, use the loop under Replay with this list. The count overlaps the reference replay.

~~~julia
programs = [
    "tidal_material", "direct_exterior", "elastic_adm",
    "joint_delay", "tidal_transfer", "tidal_window",
    "critical_radiation", "filtered_lapse", "exterior_virial",
    "reversed_phase", "phase_probes", "static_third",
]
~~~

## Independent tests, preparation changes and feedback in Appendices F, Q and W–AA

From this supplement directory run

```sh
julia --startup-file=no --threads=1 -O1 --check-bounds=yes response_checks.jl
```

Julia 1.12.3 with the standard library gives 5,013 exact checks. The first two groups exercise the stationary cancellation, the failure of matching linear legs alone and the spin-power margins. The third computes the mixed Ricci tensor directly from the connections, checks its contracted Bianchi identity and tests the four electric components against the three possible quadratic changes. The fourth checks harmonic primitives through degree twelve in a planar family. The next checks exercise the dilation weights, the open phase convention, tilted entrance roots, power bounds and the clamped-window covariance. The cube example checks the second moment in the formal contraction. The counted window in the proof is smooth. The next 82 tests for X.3 compare the centered square for two finite laws with the same covariance and different fourth moments. They check all nine block exponents, the inverse basis change at the exit and the transpose in the complex Schur complement of X.6. The discrete laws test the algebra only. The next 193 checks cover the profile Hessian with unequal ket and bra preparations, the determinant ratio for a delay, cancellation between quadratures, a finite translate sum and a resonance. The next 68 test the mixed occupation formula against an enlarged Gaussian inverse for unequal lists, and the separation of multiple delays. The next 72 compute the connected quadratic delay contraction on a two-history Hessian with anisotropic loss and check the speed formula and its bounds for both signs. The next 645 check the covariance phases, a clock with aliased energies, energy lowering with additional degrees of freedom, and the Gaussian average of the finite-mode number test. The next 131 check the signed Gaussian mixed difference, the distributed pulse weights, a nonresonant rotation and a rank obstruction with a counterexample at singular gain. Another 114 check the one-sided and two-sided displacement determinants, the order-two correction after pooling, the integer rim comparison and its power margins. The next 524 check independent rim shifts, including complex quadratic terms and the diagonal estimate. The following 11 give a two-outcome example where a change of efficiency approaching zero changes the scaled fourth by a constant. Another 108 check an exact spacelike star and its planar failure, the sorted extension to both poles, the periodic nearest errors of a rational list and a moving-area counterexample. Another 33 check the shear for an observed spin row, its determinant and the separation powers. The next 34 check both lists of delay weights and a pair of coherent-state kernels with the same empty-arm overlaps. The next 84 reproduce the rational checks of the vacuum row, singular outcomes and polar decoder bound in Appendix F.5 (R3006 at research revision `5e6d6059307a699a58b4f0b6cd8913a9bfa5850c`). Another 313 test the coherent reference and the ten-strength position measurement (R3011 at research revision `0f9885c971f1da2118630866df387b3a50259037`). The first 120 compare a 36-dimensional tag and probe matrix with insertions on interfering histories, including a nearly cancelled reference. Of those, 193 check the improved degree bound and interpolation. The archived R2437 tests retain the earlier sufficient eleven-node rule. A further 60 test the exterior polynomial of Appendix Q.4 on complex oblique sections, including the three exchange copies and a counterexample to an equal-weight cancellation (R3017 at `f5b8377f915e841b01682661007e8d3e89857520`). The next 424 test pooling with a shared terminal centre in Appendix X.5 (R3021 at `0220167311d1d73900898d4f11371809c0d9ff3d`). Compare the mixed coefficient before and after taking separate logarithms. The quadrature is exact for the first two moments. The Hessian test uses the integrated boundary terms. Another 264 test the compact terminal window in X.6 (R3024 at `b1ea0a66bb4de4a1bd1a8b5e16fc4d1be559f137`). Check the complex determinant after eliminating the common variables. For the rates, midpoint and trapezoid bounds on the integral of 1/x from 1 to 2 give 2/3 < log 2 < 3/4. Another 228 check the physical exit-spin residues in AA.1 (R3027 at `818f9dc671b147d96b25d67f5421e8075c59fb0d`). Insert the character on the ket only. The shared circle cancels in the product of the two step phases. The last 458 check the curved displacement coordinates for the broad count, the triangular Fourier density and the power margins of AA.1 (R3031 at `53d29086175606397395ebd3fc90822285548b1f`). Compare differentiation at fixed transverse coordinates with differentiation at fixed ambient spin. The earlier 33 checks retain the independent Gaussian comparison of R2941. The final 153 checks test the spacelike control. They split off independent noise, reconstruct a perturbed multiplier from positive products, test the diagonal filtering identity and exhibit entangling phases approaching a noiseless boundary point. They give no mesh threshold. The last 338 assertions cover the exterior tests in AC.6–AC.7, described below. These tests cover finite identities. The signed asymptotics and the comparison with a physical clock require the analytical arguments. The proofs and the hypotheses for using them appear in the manuscript.

## Calibration and exterior tests in Appendices AB and AC

Run from this directory with Julia 1.12.3 and its standard libraries. Expand [exterior-controls.zip](exterior-controls.zip) into a fresh directory, preserving paths. In PowerShell the complete additional replay is

~~~powershell
julia --startup-file=no --threads=1 -O1 --check-bounds=yes calibration_checks.jl
julia --startup-file=no --threads=1 -O1 --check-bounds=yes empty_spin_fit.jl
julia --startup-file=no --threads=1 -O1 --check-bounds=yes slice_transfer.jl
Expand-Archive -LiteralPath exterior-controls.zip -DestinationPath exterior
Set-Location exterior/experiments/113-bulk-tensors
julia --startup-file=no --threads=1 -O1 --check-bounds=yes length_cut_check.jl
julia --startup-file=no --threads=1 -O1 --check-bounds=yes exterior_separation_check.jl
julia --startup-file=no --threads=1 -O1 --check-bounds=yes stationary_exterior_jets_check.jl
julia --startup-file=no --threads=1 -O1 --check-bounds=yes exterior_filter_check.jl
julia --startup-file=no --threads=1 -O1 --check-bounds=yes placement_boundary_check.jl
~~~

All eight passed on 24 December 2026. The five programs in the archive share their geometry, labeling and finite-field routines. The archive contains all 30 source files needed for these entry points. No saved solutions or data downloads are needed.

| Program | Assertions | What to inspect |
| --- | ---: | --- |
| `calibration_checks.jl` | 796 | Radial extrapolation and subtraction of lower responses (604), changes of local quadratic probes at the reference (192) |
| `empty_spin_fit.jl` | 2,151 | Empty fit (350), signed errors (114), cap reader and clamped energy (107), inverse transport (36), local equations (180), matched exit (153), real tube and volume costs (19), ordinary fourth (125), response fits (124), noisy certificates (203), ordinary fourth contrasts (198), joint exit sampling (112), pair measurements across scales (335), nearest rim tests (95) |
| `slice_transfer.jl` | 352 | Stationary paths and change of constraint (154), mixed fourth derivatives (45), common preparation and aperture tests (45), hidden shift (108) |
| `length_cut_check.jl` | 284 | Fixed exterior area derivatives, residuals with and without the old edge, signed covariance and the constrained quadratic response |
| `exterior_separation_check.jl` | 83 | First derivatives of the exterior phase matrix and rank of the degree-twelve minor evaluation |
| `stationary_exterior_jets_check.jl` | 100 | Second derivatives, stationary quadrics and the lifted Jacobian, including control with repeated columns |
| `exterior_filter_check.jl` | 163 | Scaled exterior derivatives, Gaussian contractions and examples with tied phase values |
| `placement_boundary_check.jl` | 289 | Packet matrix bound, near-singular private mode, changed precision and suppression of divergent boundary weights |

**Independent shifts in AA.3.** In `response_checks.jl`, call `rim_prediction(x, q, a, b, lower, upper, shifted)`. Use x = J/J₀ in [1, 2]. Give the target errors q and nearest errors a, b at the two endpoints, each in integer spin units. Use the same unrounded data throughout. Supply the two endpoint values of the scaled connected fourth and a vector of lower endpoint values with a single extra unit at each face in turn. Normalize every setting separately. The prediction uses n + 2 settings, without averaging over integer errors. It requires Input 8 and the uniform quadratic estimate on page 160. To test uniformity sum the absolute changes across the n shifts. A maximum tending to zero can miss a simultaneous change. Independent numerical errors of at most ε in each response can cost O(nε) in this test.

**Nearest rim tests in AA.3.** The final test set in `empty_spin_fit.jl` uses exact rationals throughout. It checks four triangles with shared vertices and one prime for each squared area, then uses two of their areas to exercise the scale test. Supply `nearest_design(N, scales, offsets, tol)` with N = J₀, one row per integer scale and one column per rim type. Each entry is the nearest integer minus its target. Certify each integer first, for example by squaring the two endpoints of the rounding interval when the target is a positive square root. Supply rational approximations clipped to the half-unit cube with absolute errors at most `tol`. For r types use 1 + (r+1)(r+2)/2 distinct scales. Include N and 2N and try additional scales near N as on page 159. A singular matrix or inadequate precision gives an error. Check that the returned inverse bound `gain` stays bounded as the mesh grows.

Multiply `transform` by the column of separately normalized scaled fourths. The first entry estimates J₀V/h². The other entries estimate the coefficients of H/h² in the order constant, linear, then products with i ≤ j in lexicographic order. For the first entry alone one may use the empty and pair scores of AB.8 under its additional estimates and with the same six fits at every scale. Keep the scale column exact. For a finite check of the inverse error, each nonconstant monomial changes by at most `tol` on this cube, so the maximum absolute row sum of the perturbation is at most the number of nonconstant monomials times `tol`. The geometric series gives the reported bound. The tests do not certify an actual family of spin sums or their convergence.

The [empty count fit](empty_spin_fit.jl) uses research revision `64bc3d9758a6abb69dd2844ab48daf7c98af0add` (R2986, R2991, R2993, R2995, R3000 and R3002). Its second test set compares the representation by real Gaussian variables against direct Wick recursion with a complex symmetric covariance. The next two sets check the projected cap inverse on inconsistent readings, the sign of the weighted energy identity and the low-rank inverse formula in complex coordinates. The fifth set solves the alignment equations independently and checks every Hessian row on a coupled system. A changed link stiffness passes at the center and fails away from it. The sixth set varies the triangle frame and the Immirzi parameter, checks cancellation at the shared endpoint and eliminates the center, half-difference and phase. The local transport proof in Appendix AB.5 requires the regular family throughout. The seventh set checks the scales of the two fits, real tube, conditional completion and profile tail in Appendix AB.6. The eighth compares the ordinary fourth from normalized raw moments to the binary mixture formula with complex data, including the empty tilt and the product of two odd corrections. It also checks the exponents for Appendix AA.2 (R3034 at `b6483ab070deb54945cb4d5dd2697c9fdff99d87`). The tests cover finite algebra. For the linear feasibility test in Appendix AB.3, form `G = empty_gram(V, empty, gate)` with one polynomial basis row per spin reading. Check a proposed solution using `certified_weight(V, empty, gate, N, origin, c, d, delta, limit)`. Use exact `Rational{BigInt}` inputs for these controls. Pass the resulting vector as the last argument of `calibrated_return`, retaining rows with zero empty mass. The example demonstrates why exact interpolation can fail even though an approximate certificate exists. The file checks proposed certificates. A physical application still needs the geometric domain, a set of evaluations controlling the polynomial norm, and the required spin moments.

The ninth test set covers the lower marked fits of AB.7 (R3038 at `995bced819576f7897457aef214a11d398aeecea`). Use `certify_response(V, empty, gate, marked, N, c, dual, limit)` on each real or imaginary column with exact rational entries. The constraint is `abs.(N*c) .<= limit` and `dual` is the vector of upper multipliers minus lower multipliers. The routine checks feasibility, stationarity and complementary slackness. Supply raw signed returns at every row, even when its empty mass is zero. Combine the two real fits as one complex polynomial. Pass the six pair columns in order 12, 34, 13, 24, 14, 23 to `triple_targets(theta, singles, triples, pairfit)`. Triple column i omits i. Apply the same fit to each output column. Pass the fitted values to `calibrated_return` and differentiate the polynomials composed with the reader for the correction in AB.4. The tests also cover a moving coordinate and the derivative estimates. No optimizer or physical count data are supplied.

The tenth test set covers deterministic moment errors (R3042 at `b968fb6150c9560a613ab3a9a8b610dab9fe0d4d`). Work after the common ungated division. For each real component use `check_moment_fit(G, rhs, N, c, dual, limit)` with exact rational arrays. Supply the measured symmetric matrix, the measured target column, the constraint rows, the proposed coefficients and the signed dual in that order. The last input bounds the absolute value of each row applied to the coefficients. For the empty weight set `weight=true`, use evaluation at zero as the target and check the returned cost against twice the budget in AB.3. For the responses add the two component bounds and check the first-order tolerances on page 181. The tests include a stationary point that fails to minimize the measured loss. They do not verify the moment errors or the norming property. The sharp final amplification concerns unrestricted errors in a moment functional. The independent-copy guarantee below uses the additional controls of Appendix F.1.

The [common preparation tests](slice_transfer.jl) in Appendix X.4 use research revision `61c843d68ba4bdfb5021c105fc010e46214f451a` (R2997). Compare a direct invariant sum with the contraction retaining the full weight, then replace that weight by two independent factors. The norm test keeps the mixed terms on the union of the two supports. The checks of star multiplicities and scale exponents leave the signed estimates to the proof.

The eleventh set tests the ordinary fourth in AB.8 (R3046 at `5b9601231a4e4c8a10ece375233fa722457c5a2c`). At one reference setting fit pairs of degree 420 and triples of degree 128 as above. For the deterministic tolerances use the first-order gaps and moment accuracies in AB.8. Evaluate these same polynomials on each setting's reader. Pass the resulting columns to `ordinary_contrast(theta, h2, empty, gate, single, pair, B, T)`, with θ equal to the current inverse square root of J and h2 equal to h². The raw rows before gating and division must all use one normalization. Index pairs as 12, 34, 13, 24, 14, 23 and triples by the omitted index. The function returns the predicted triple and fourth moments along with `score`, the scaled log coefficient computed from them. Use the difference of two scores to predict the difference of ordinary responses. To recover an absolute value add that difference to the measured reference response. The fitted score by itself omits an integrated fourth. The independent exponential and log checks use exact complex rationals. Neither a physical value of the score nor the shared real-cycle estimates follow from them.

For the centered test on page 183 run the fifth and sixth sets in `radial_pair.jl` below. In one setting build the real evaluation matrix `X` in the measured coordinates p, with exit outcomes as rows. Use degree m, or just the linear coordinates for m = 1. In `RadialPairCheck.centered_data(X,e,Y)`, supply the nonnegative empty weights and the six complex pair weights in order 12, 34, 13, 24, 14, 23. Include the gate once in each weight, with the same ungated empty division. Keep pair rows even at zero empty mass. The two outputs are the centered Gram matrix and the six right sides. Equivalently form those matrices from moments through degrees 2m and m by the formula on page 183. For a contrast, center within each setting first. Form the signed combination of the resulting matrices using identical basis order and weights for both. Never center a pooled signed law.

Fit a column f per pair with real and imaginary parts separately constrained as in AB.7. Minimize the real loss f*Gf − 2 Re(f*D) over that box in evaluation coordinates. Test its first variation with the dual upper bound on page 181 for each component, substituting the centered matrices. At finite accuracy include the sum of the two gaps per pair. A signed Gram can be indefinite. A stationary point with the stated certificate suffices. Evaluate `RadialPairCheck.pair_score(G,D,F)` with the six fitted columns. This uses transpose, including the cross terms, and returns an estimate for V before amplification. The example solves a singular fit exactly. It supplies neither a general optimizer nor a physical count. At degree 399, for instance, uniform final matrix errors of order P⁻⁴²²⁰ on unit empty products and P⁻⁴¹²⁰ on unit centered pair tests, and gaps of order P⁻⁴⁰²⁰, contribute O(P⁻⁴⁰²⁰) before scaling. Include rounding and the error in the centering division in these budgets. The moment count is prohibitive. The single-setting power test is asymptotic and cannot certify agreement.

The original uncentered comparison on page 182 remains available with the broader assumptions there. For the balanced comparison (AA.5) alone, use the same function with zero arrays of shape `(length(empty),4)` for both `single` and `T`. Keep the six pair fits fixed. At each of the two scales average the returned `score` with the probabilities on page 158 **after** normalizing each setting separately. Subtract the lower-scale average from the higher-scale average. This estimates J₀V/h². At one setting multiply `score` by h²/J to obtain V₂. Its error bound is absolute and a small result cannot certify convergence. For arbitrary differences retain the full procedure above. The thirteenth set tests the balanced comparison with a perturbed fit, changing empty normalization, an asymmetric law and complex pairs.

The twelfth set tests joint exit and register observations (R3096 at `6dd9abeac830ebea8e712c36766e6644d38ddcfd`). In `exit_moments(V, gate, signal, reference, meter, order)`, each row is an exit and each column of `V` evaluates one polynomial. The joint register entry on each row is measured in units of the full trace. For a nonempty subset, take half the difference of the two joint projection frequencies in its reference plane for each quadrature, with the sign convention in the test. Divide each frequency by the total copies at that setting, including zero readings and outcomes outside the plane. For the empty subset use the joint all-zero frequencies. In both cases `reference` is the sum of those all-zero frequencies before gating. If it is zero, report a failed estimate. The function uses the gate once, even for a product, and returns linear complex moments. The checks compare with direct amplitudes for all 15 nonempty subsets.

The bound on page 181 assumes ideal independent normalized copies. For degree limit m, define D as the sum of binom(r+j−1,j) P^(−9.98j) from j=0 to m. For order ℓ, n copies at each setting give expected squared supremum error at most (m+1)D/n per unscaled quadrature before division. For failure probability η, take n at least C/η times the maximum of P^(2aℓ) N^(2ℓ) D over the five orders, with C larger than one plus the sum of (m+1) over the reference projector and the 30 quadrature settings. This also controls the common denominator for large P. For N=P^2030 and r of order P^15 the largest power is 30445.6. This bound is impractical. It excludes state preparation, execution errors and the cost of solving the polynomial fits.

The [change of constraint](slice_transfer.jl) in Appendix AB.4 uses research revision `b3f0dbc459bcc30cd34c34406dcbcfe32b815d29` (R2989 and R3004). Use `SliceTransfer.slice_correction(R, currents, pair_gradient, pair_hessian, triple_gradient)` at fixed common displacement. For the exit reader in AB.4 you may restrict R and both sets of columns to the regular section. The reader gradient kills clamped motions, so their exchange cancels in the correction. Keep the full inverse for arbitrary readers. The [direct comparison](#direct-comparison-at-zero-terminal-cost) checks this distinction. The positive-cost tests in the earlier file check a separate interpolation argument. Order the six pair columns as 12, 34, 13, 24, 14, 23. Evaluate each pair Hessian on the remaining legs and enter the triple gradient omitting i on leg i. Subtract the result from the normalized signed count divided by θ², then divide by h². The independent path calculation uses complex rationals. Vary the transverse quartic alone to see it cancel from the correction. Vary it together with the mixed term to keep the measured fourth constant while the target changes. Appendix AB.7 gives a second route to the response derivatives, including the derivative of the triple. The remaining central cubic input matters. The final 108 tests use a volume preserving change of variables that fixes all observed data in an example but changes that input (R3039 at `a8bc9be5c668c4d625e273439acbd426cb85154d`). Check both stationary fourths independently by interpolation. The example has no claim to be a spin foam.

The [calibration file](calibration_checks.jl) extracts the two relevant test sets from `broad_pair_check.jl` and helpers from `empty_exit_recovery.jl` at research revision `10da8fb54c5474c9e2474818bb170d8b3b1e1093` (R2958 and R2961). The archive preserves sources from `experiments/113-bulk-tensors` at research revision `5c6aa6a78fd3576881f7fa73594f5c69fddcd322` (R2980–R2984). Both are supplied here independently of that checkout.

For Appendix AC start with `shell_cut.jl` and `transverse_cut.jl` for the cut and the seven controls. Follow `length_cut.jl` for the quotient by length variations. Use `exterior_separation.jl` and `stationary_exterior_jets.jl` for the fifteen exterior phases, in the order used by the tests. Use `exterior_filter.jl` for the continuous support test. Its polynomial examples check the action of the operator. The required support inequality for a physical placement integral is open. The last test uses `placement_boundary.jl` to distinguish the projected inverse from the weight of the full determinant. The modular calculations work at both signs of 37/100 and prime 1000003. They test algebraic nonvanishing on the indicated chart under valid specialization. They do not determine a real integration cycle, choose determinant phases or exclude other placements. The calibration tests check finite identities. The uniform signed estimates and common preparation hypotheses in AB.4 require analytical control.

## The ordinary fourth from the empty exit law in AB.9

Paste this block into a fresh Julia 1.12.3 session with `julia --startup-file=no --check-bounds=yes -t1 -O1`. The first 308 assertions compare exact Gaussian integration with reconstruction at a noisy exit. Use this as an algebra test. The example has three possible centers and a complex mark. It has no spin foam geometry. The test uses the quartic model data explicitly.

For each center u observe y = u + t x + t² q with x a standard normal in the leading law. The raw density ratio is 1 + t f + t² g. In the paper's notation `B` is the leading Wick product, `T` the order-two numerator, `A` the order-one numerator and `C` the correction after allowing the leading product to fluctuate. Each raw moment uses the same empty normalization. Recompute the marks at u for the direct integral. In the reconstructed columns use only y and the supplied model formulas. Omitting the derivative terms shifts the connected answer at every tested rim.

To assemble the estimate from supplied data run `empty_fourth(J, h2, weights, gate, B, A, C)`. Give one nonnegative weight per outcome, for instance its count, and one gate value in [0,1]. Use all outcomes in the denominator. Give three matrices with one row per outcome and fifteen columns. Index columns by nonempty mask with bits 1, 2, 4 and 8 in insertion order. Use zeros on unused slots and outside the gate.

- On even masks supply the Wick products in `B` and the difference of the two order-two terms in `C`, before multiplying by 1/J. Apply the empty operator to the varying product. Use the same extension at every step.
- On odd masks supply the order-one term in `A`, before multiplying by the inverse square root of J.
- Pass J and h², including the external normalizations in the derivative data as in AB.9. Use `Rational{BigInt}` and its complex extension for exact inputs. Machine precision can lose the answer when large terms cancel.

The returned `value` is the scaled connected estimate. The other fields split its numerator into J times `leading`, plus `correction`, plus `residual` divided by J. This is exact algebra on the supplied data. The measured law itself depends on J. Neither of the first two fields individually estimates the corresponding term of (AA.4) at interaction precision. The code does not solve the moving geometric equations or generate counts.

The integration rows are exact through degree 18 in x. The direct numerator reaches degree 10 in t. Substituting y for u can raise the degree to 16 before expansion. Using an interpolation rule of degree 10 there can corrupt the quadratic coefficient. The test uses signed interpolation weights only to integrate polynomials. The bounds in AB.9 concern independent samples from the positive empty law.

**Changes without the quartic input.** For page 185 use `empty_changes(J,h2,weights,gate,B,A,delta; reader)`. The first 308 checks concern the absolute reading. Another 32 check the calculation of differences. The two reconstructions use the same leading Wick products.

1. Take the observed empty distribution at scale J and actual error q. Choose a target rim error r. Build `B` as above. Supply `A` at r, including the odd term already present at zero error.
2. Each change matrix has **sixteen** columns indexed by mask plus one, starting with the empty slot. Put zeros on odd masks. In `delta` subtract the order-two numerator at formal zero error from the one at r, before multiplying by 1/J. For the first column use the change of the empty numerator. Use the same measured coordinates in all columns.
3. To compare two rims at one scale, omit `reader` and subtract the returned `rim` fields. The linear coefficient in direction r is half the difference for r and −r. No physical sample at either target or at zero error is required. Predict actual measurements only for admissible settings.
4. To isolate the scale term also supply `reader`. Its even columns are the changes of the order-two **empty operator acting on each varying Wick product** from zero error to the observed q. The first column uses the constant one. Subtract the returned `scale` fields at 2J₀ and J₀ to estimate J₀V/h². For a comparison between any scales in the interval multiply that estimate by their signed difference divided by J₀. Add the corresponding `rim` difference. Keep the same unrounded model and charts at both scales.
5. Form differences before evaluating unknown terms. The derivative orders are three for the phase, two for the marks and one for the density and the displacement of the exit reading. The code centers each change using its own empty column and the full ungated denominator. Higher derivatives of the exit reader cancel. Neither output determines the absolute interaction.

The new example uses an independent positive quadrature through degree ten, sufficient for the expansion through order two. The direct calculation varies a withheld quartic term in the weight and a cubic mark derivative. Both affect the common offset. The controls also drop the movement of the observed exit and the empty correction separately to test the failure of each shortcut.

~~~julia
using Test, LinearAlgebra

"""Assemble the AB.9 estimator. Use exact rational inputs for exact arithmetic."""
function empty_fourth(J,h2,weights,gate,B,A,C)
    n = length(weights)
    size(weights) == size(gate) == (n,) &&
        all(M -> size(M) == (n,15), (B,A,C)) || throw(DimensionMismatch("exit rows"))
    all(x -> x isa Real && isfinite(x) && x > 0, (J,h2)) &&
        all(x -> x isa Real && isfinite(x) && x >= 0, weights) &&
        all(x -> x isa Real && 0 <= x <= 1, gate) &&
        all(M -> all(isfinite,M), (B,A,C)) || throw(ArgumentError("invalid inputs"))
    z = sum(weights)
    isfinite(z) && z > 0 || throw(ArgumentError("zero or infinite empty mass"))
    for k in 1:15
        for M in (isodd(count_ones(k)) ? (B,C) : (A,))
            all(iszero,view(M,:,k)) || throw(ArgumentError("wrong parity"))
        end
    end
    # Column k uses the nonempty bit mask k. The empty slot is exactly one.
    pool(M) = (transpose(M)*(weights .* gate))/z
    b,a,c = pool(B),pool(A),pool(C)
    singles = (1,2,4,8)
    pairs = (3,5,9)
    leading = b[15] - sum(b[k]*b[15-k] for k in pairs)
    correction = c[15] - sum(a[k]*a[15-k] for k in singles) -
                 sum(c[k]*b[15-k]+b[k]*c[15-k] for k in pairs)
    residual = -sum(c[k]*c[15-k] for k in pairs) - 6*prod(a[k] for k in singles)
    for i in singles, j in singles
        i < j || continue
        correction += 2*b[15-i-j]*a[i]*a[j]
        residual += 2*c[15-i-j]*a[i]*a[j]
    end
    value = (J*leading + correction + residual/J)/h2
    (; leading, correction, residual, value)
end

"""Recover differences in AB.9. Both delta matrices start with the empty slot."""
function empty_changes(J,h2,weights,gate,B,A,delta; reader=nothing)
    function normalized_change(rows)
        size(rows)==(length(weights),16) || throw(DimensionMismatch("empty + 15 masks"))
        all(isfinite,rows) || throw(ArgumentError("nonfinite change"))
        rho=sum(weights .* gate .* rows[:,1])/sum(weights)
        rows[:,2:end] - rho*B
    end
    # Validate the base inputs, including the ungated denominator.
    base=empty_fourth(J,h2,weights,gate,B,A,zero(B))
    y=empty_fourth(J,h2,weights,gate,B,A,normalized_change(delta))
    x=if isnothing(reader)
        nothing
    else
        drift=empty_fourth(J,h2,weights,gate,B,zero(A),normalized_change(reader))
        (J*base.leading-drift.correction)/h2
    end
    (; scale=x, rim=y.correction/h2)
end

@testset "Ordinary fourth from the empty exit law and model derivatives" begin
    Q = Rational{BigInt}
    # Exact normal moments. Integer-node quadrature is just an algebra check.
    normal(n) = isodd(n) ? zero(Q) : Q(prod(big.(1:2:n-1); init=big(1)))
    nodes = Q.(-9:9)
    weights = [x^j for j in 0:18, x in nodes] \ normal.(0:18)
    @test all(sum(weights .* nodes.^j) == normal(j) for j in 0:18)
    # A Gaussian times an even polynomial can preserve constants and kill low moments.
    coeff = [normal(2i+2j) for i in 0:3, j in 0:3] \ Q[1,0,0,0]
    for k in 0:7
        @test sum(coeff[j+1]*normal(k+2j) for j in 0:3) == (k == 0)
    end
    # Extract t^0, t^1 and t^2 from independent full polynomial evaluations.
    ts = Q.(-8:8)
    rows = inv([t^j for t in ts, j in 0:16])[1:3, :]
    centers = ((Q(-1),Q(1//4)), (Q(0),Q(1//2)), (Q(2),Q(1//4)))
    slots(mask) = [j for j in 1:4 if !iszero(mask & (1 << (j-1)))]
    a(j,u) = j+u+(j==3 ? im : 0)
    c(j) = (-1)^j*(j+1)
    b(j) = 2-j
    f(x,u,q) = (1+q)*x+(2+u)*x^3
    g(x,u,q) = f(x,u,q)^2/4+(u+3)*x^4+x^2+q^2
    mark(j,t,x,u,q) = a(j,u)*x+t*c(j)*(x^2+q)+t^2*b(j)*(x^3-q*x)
    product(I,u) = prod((a(j,u) for j in I); init=one(Q))
    B(I,u) = normal(length(I))*product(I,u)
    # Independent Wick contractions at the true center.
    function inputs(I,u,q)
        l = length(I)
        e(n) = normal(n)
        F(n) = (1+q)*e(n+1)+(2+u)*e(n+3)
        G(n) = ((1+q)^2*e(n+2)+2*(1+q)*(2+u)*e(n+4)+(2+u)^2*e(n+6))/4 +
               (u+3)*e(n+4)+e(n+2)+q^2*e(n)
        A = product(I,u)*F(l)
        T = product(I,u)*G(l)
        bias = zero(Complex{Q})
        for i in I
            p = product(setdiff(I,[i]),u)
            A += p*c(i)*(e(l+1)+q*e(l-1))
            T += p*(b(i)*(e(l+2)-q*e(l))+c(i)*(F(l+1)+q*F(l-1)))
            bias += e(l)*p*(q+F(1))  # drift and the cross with the odd weight
            for j in I
                j > i || continue
                r = product(setdiff(I,[i,j]),u)
                T += r*c(i)*c(j)*(e(l+2)+2*q*e(l)+q^2*e(l-2))
                bias += e(l)*r  # half the second derivative
            end
        end
        (; A, T, drift=bias, C=T-B(I,u)*G(0)-bias)
    end
    # Connected coefficient through order two after common empty division.
    function connected(raw)
        den = raw[0][3]
        m = Dict(k => (x,y,z-x*den) for (k,(x,y,z)) in raw)
        value = m[15][3]
        for i in (1,2,4,8)
            value -= m[i][2]*m[15-i][2]
            for j in (1,2,4,8)
                i < j || continue
                value += 2*m[i][2]*m[j][2]*m[15-i-j][1]
                value -= m[i+j][3]*m[15-i-j][1]
            end
        end
        value
    end
    for q in Q[-1,0,1//3,1]
        direct, fixed, naive = (Dict{Int,Vector{Complex{Q}}}() for _ in 1:3)
        for k in 0:15
            I = slots(k)
            vals = zeros(Complex{Q}, length(ts), 3)
            for (u,p) in centers
                r = inputs(I,u,q)
                @test isodd(length(I)) ? iszero(r.T) : iszero(r.A)
                for (s,t) in enumerate(ts), (x,mass) in zip(nodes,weights)
                    w = p*mass*(1+t*f(x,u,q)+t^2*g(x,u,q))
                    y = u+t*x+t^2*q
                    vals[s,1] += w*prod((mark(j,t,x,u,q) for j in I); init=one(Q))
                    z = inputs(I,y,q)
                    vals[s,2] += w*(isodd(length(I)) ? t*z.A : B(I,y)+t^2*z.C)
                    vals[s,3] += w*t^2*z.drift
                end
            end
            direct[k] = rows*vals[:,1]
            fixed[k] = rows*vals[:,2]
            naive[k] = fixed[k]+rows*vals[:,3]
            @test direct[k] == fixed[k]
        end
        @test connected(direct) == connected(fixed)
        @test connected(direct) != connected(naive)
    end
    # Independent log expansion at exact square scales, including a partial gate.
    weights = Q[2,3,1]
    gate = Q[1,1//2,0]
    M = zeros(Complex{Q},3,15)
    N,D = copy(M),copy(M)
    for (r,(u,_)) in enumerate(centers), k in 1:15
        I = slots(k)
        data = inputs(I,u,Q(1//3))
        N[r,k] = data.A
        M[r,k] = B(I,u)
        D[r,k] = data.C
    end
    function rawlog(v)
        term = copy(v)
        result = term[16]
        for d in 2:4
            term = [sum(term[i+1]*v[k-i+1] for i in 0:k if (i & k) == i) for k in 0:15]
            result += (-1)^(d-1)*term[16]/d
        end
        result
    end
    h2 = Q(1//7)
    for d in (1,3,17,big(10)^72), g in (gate,one.(gate),zero.(gate))
        t = inv(Q(d))
        J = Q(d)^2
        v = [sum(weights .* g .* (M[:,k]+t*N[:,k]+t^2*D[:,k]))/sum(weights) for k in 1:15]
        answer = empty_fourth(J,h2,weights,g,M,N,D)
        @test answer.value == J*rawlog([zero(eltype(v)); v])/h2
        @test answer == empty_fourth(J,h2,3weights,g,M,N,D)
    end
    @test_throws DimensionMismatch empty_fourth(1,h2,weights,gate,M,N,D[:,1:14])
    @test_throws ArgumentError empty_fourth(1,h2,zero(weights),gate,M,N,D)
    @test_throws ArgumentError empty_fourth(1,h2,weights,2gate,M,N,D)
    @test_throws ArgumentError empty_fourth(1,h2,weights,gate,N,M,D)
    @test_throws ArgumentError empty_fourth(0,h2,weights,gate,M,N,D)
    @test 69-7*1000 < -6900
    @test 77-180 < -46 && 11-46 < -30
    @test 4*(80-1820) <= -6900
    @test 3*(80-1820) <= -5100
    @test 320+4010-5100 <= -700
    @test 320+4010-4350 == -20

    # Two observed scales and arbitrary target rims. The positive
    # quadrature is exact through degree ten, sufficient at order two.
    nodes2=Q.(-5:5)
    mass=[x^j for j in 0:10, x in nodes2] \ normal.(0:10)
    @test minimum(mass)>0
    rr=[(u,x,p*w) for (u,p) in centers for (x,w) in zip(nodes2,mass)]
    gate2=ones(Q,length(rr))
    function sample(t,q,hidden)
        [p*(1+t*f(x,u,q)+t^2*(g(x,u,q)+hidden*u*x^4)) for (u,x,p) in rr]
    end
    # The direct fourth uses all mark derivatives, including the
    # deliberately withheld cubic derivative of the first mark.
    function full(t,q,hidden)
        w=sample(t,q,hidden)
        z=zeros(Complex{Q},16)
        for (i,(u,x,_)) in enumerate(rr), k in 1:15
            z[k+1]+=w[i]*prod(mark(j,t,x,u,q)+(j==1 ? hidden*t^2*x^3 : 0)
                              for j in slots(k))
        end
        rawlog(z/sum(w))/(t^2*h2)
    end
    # Only differences in the second coefficients are needed.
    function measure(t,q,r,hidden)
        w=sample(t,q,hidden)
        y=[u+t*x+t^2*q for (u,x,_) in rr]
        p=[B(slots(k),s) for s in y,k in 1:15]
        a1=[inputs(slots(k),s,r).A for s in y,k in 1:15]
        T=[inputs(slots(k),s,r).T-inputs(slots(k),s,zero(Q)).T
           for s in y,k in 0:15]
        # Delta of the empty operator on B. Variance of the linear
        # reader shift cancels. Only the derivative of B remains.
        reader=[begin
            I=slots(k)
            g0=inputs(Int[],s,q).T-inputs(Int[],s,zero(Q)).T
            dB=sum((product(setdiff(I,[j]),s) for j in I);init=zero(Complex{Q}))
            g0*B(I,s)+2q*normal(length(I))*dB
        end for s in y,k in 0:15]
        J=inv(t^2)
        v=empty_changes(J,h2,w,gate2,p,a1,T; reader)
        no=empty_changes(J,h2,w,gate2,p,a1,T)
        @test isnothing(no.scale) && no.rim==v.rim
        @test v==empty_changes(J,h2,9w,gate2,p,a1,T; reader)
        naive=empty_fourth(J,h2,w,gate2,p,a1,zero(p))
        bare=empty_fourth(J,h2,w,gate2,p,a1,T[:,2:end])
        (;v..., unshifted=J*naive.leading/h2, unnormalized=bare.correction/h2)
    end
    q1,q2,r1,r2=Q(-1//3),Q(1//4),Q(1//2),Q(-1//2)
    offsets=Complex{Q}[]
    for hidden in Q[0,2]
        t=inv(Q(10)^10)
        s=5t/7
        m=measure(t,q1,r1,hidden)
        n=measure(t,q1,r2,hidden)
        p=measure(s,q2,r1,hidden)
        d1,d2,d3=full(t,r1,hidden),full(t,r2,hidden),full(s,r2,hidden)
        small(x)=abs2(x)<Q(1//10^8)^2
        @test m.scale==n.scale
        @test small(m.rim-n.rim-(d1-d2))
        @test small(p.rim-m.rim)
        @test small(p.scale-n.scale-(d3-d2))
        @test small(p.scale-m.scale+n.rim-m.rim-(d3-d1))
        @test !small(p.unshifted-n.unshifted-(d3-d2))
        @test !small(m.unnormalized-n.unnormalized-(d1-d2))
        push!(offsets,d1-m.scale-m.rim)
    end
    @test abs2(offsets[1]-offsets[2])>1
    Z=zeros(Complex{Q},3,16)
    @test_throws DimensionMismatch empty_changes(1,h2,weights,gate,M,N,D)
    @test_throws DimensionMismatch empty_changes(1,h2,weights,gate,M,N,Z;reader=D)
    @test_throws ArgumentError empty_changes(1,h2,zero(weights),gate,M,N,Z)
    @test_throws ArgumentError empty_changes(1,h2,weights,gate,M,N,fill(Inf,3,16))
end
~~~

## Reference leakage in AB.7 and placement in AC.1

Save the following two blocks together as `readout_checks.jl` and run `julia --startup-file=no --threads=1 -O1 --check-bounds=yes readout_checks.jl`. They use Julia 1.12.3 and its standard libraries.

The first 142 checks use the channel in AB.7 on two joint exit blocks. A signed test with reference average 1/2 keeps the weight factor visible. The tests separate repeated leakage from a change between settings. They use exact rational arithmetic, with 16 signal and reference labels and one spare. No drift bound or detector model for a physical experiment is inferred.

~~~julia
using Test, LinearAlgebra

@testset "A repeated register error and sign reversal" begin
    Q = Rational{BigInt}
    C = Complex{Q}
    # Compress to the 16 signal labels (including the reference) and a spare.
    n = 17
    Ireg = Matrix{C}(I,n,n)
    signal = [j+1 for j in 1:15]
    arms = [C[1+im,2,0,1,k,0,0,2im,0,0,im,2,0,1,0,k-im,1] for k in 1:2]
    blocks = [x*x' for x in arms]
    function observe(blocks, leak, radius, mask)
        @test sum(abs2,leak) == radius^2
        K = copy(Ireg)
        K[signal,1] += leak
        K /= 1+radius
        D = copy(Ireg)
        for j in 1:15
            if !iszero(mask & j)
                D[j+1,j+1] = -1
            end
        end
        out = map(blocks) do B
            Y = K*D*B*D'*K'
            Y[end,end] += tr((Ireg-K'*K)*D*B*D')
            @test tr(Y) == tr(B)
            @test Y[1,1] == B[1,1]/(1+radius)^2
            Y
        end
        # One signed test with the same ungated denominator.
        (2out[1][:,1] - out[2][:,1])/sum(B[1,1] for B in out)
    end
    zerovec = zeros(C,15)
    clean = observe(blocks,zerovec,Q(0),0)
    @test clean[1] == 1//2
    S, h2, theta = Q(37), Q(1,13), Q(1,31)
    c = C(3,-4)
    for delta in (theta^2*h2/S^4, Q(1,10))
        a = copy(zerovec)
        a[15] = c*delta
        biased = observe(blocks,a,5delta,0)
        @test biased[1:15] == clean[1:15]
        @test (biased[16]-clean[16])*S^4/(theta^2*h2) == clean[1]*c*delta*S^4/(theta^2*h2)
        a[15],a[7] = 3delta,4im*delta
        biased = observe(blocks,a,5delta,0)
        rev = [observe(blocks,a,5delta,1<<j) for j in 0:3]
        for j in 1:15
            @test biased[j+1] == clean[j+1]+clean[1]*a[j]
            reverse = rev[trailing_zeros(j)+1]
            @test (biased[j+1]-reverse[j+1])/2 == clean[j+1]
        end
        drift = observe(blocks,-a,5delta,1)
        @test (biased[16]-drift[16])/2 == clean[16]+clean[1]*a[15]
    end
end
~~~

The next 28 checks reproduce the determinant on page 190 and invert the squared readings, including a null test vector. The determinant proves generic rank, so the witness need not satisfy the spacelike inequalities. The inverse assumes fixed developed coordinates. The nine length constraints also apply without a common embedding. The calculation does not test the signed limit in Input 10.

~~~julia
using LinearAlgebra, Test

@testset "Fourteen readings of a developed placement" begin
    Q = Rational{BigInt}
    e = [Matrix{Q}(I,4,4)[:,j] for j in 1:4]
    G = Diagonal(Q[1,1,1,-1])
    ip(x,y) = dot(x,G*y)
    P, pole = zero(e[1]), e[1]
    x = [e[2],e[3],e[4],e[4]-e[3],e[1]+e[2]-e[4]]
    edges = Tuple[]
    for j in 1:5
        push!(edges,(P,x[j]),(pole,x[j]))
        j<5 && push!(edges,(x[j],x[j+1]))
    end
    function square(a,b,w,t)
        d, u = b-a, w-t*a
        ip(d,d)*ip(u,u)-ip(d,u)^2
    end
    function row(a,b)
        d = b-a
        [ [d[i]*d[j] for i=1:4 for j=i:4]; 2*(ip(d,a)*d-ip(d,d)*a) ]
    end
    A = reduce(vcat,[row(a,b)' for (a,b) in edges])
    @test det(A) == -16
    for w in (e[1], e[2]+e[4], Q[-3,7,2,1]), t in Q[0,1//113,1]
        readings(z) = [square(a,b,z,t) for (a,b) in edges]
        z = A \ (readings(w)-readings(zero(w)))
        @test G*z[11:14] == t*w
        B = zeros(Q,4,4)
        for (k,(i,j)) in enumerate((i,j) for i=1:4 for j=i:4)
            B[i,j] = B[j,i] = z[k]/(1+(i!=j))
        end
        @test tr(G*B)*G/3-G*B*G == w*w'
        @test (readings(w)==readings(-w)) == iszero(t)
    end
end
~~~

## The Gaussian sign in Appendix AB.6

Save this block as `paired_density_sign.jl` and run `julia --startup-file=no --threads=1 -O1 --check-bounds=yes paired_density_sign.jl` using Julia 1.12.3. No external files are needed. These 46 exact checks match research R3087 at `d3b911c129a857b950137e08517cd2f4c0a69ccc`. They include a singular real loss, a shared variable, the profile Schur complement, the coordinate Jacobian and an example where the determinant gives the wrong sign if its scalar square root is used without checking the branch.

~~~julia
# Exact controls for the real chart and the damped Gaussian in AB.6.
using Test, LinearAlgebra
const Rat = Rational{BigInt}
eye(n) = Matrix{Rat}(I,n,n)
positive(M) = issymmetric(M) && all(det(M[1:k,1:k])>0 for k in axes(M,1))

@testset "History exchange and the common reading" begin
    A = Rat[1 0 0; 0 0 0; 0 0 2]
    D = Rat[3 0; 0 0]
    B = Rat[1 -2; 0 1; 3 1]
    J = Diagonal([1,1,1,-1,-1])
    Q = [A im*B; im*transpose(B) D]
    @test J*Q*J == conj(Q)
    @test iszero(det(real(Q))) && isreal(det(Q)) && real(det(Q))>0
    # One exchange-even variable is shared. The two profiles are
    # in their sum and difference coordinates. Coupling is bilinear.
    R = im*Rat[0 1; 0 -1; 0 1; 1 0; 1 0]
    S = Diagonal([1,-1])
    G = eye(2)/4
    @test J*R*S == conj(R)
    for h in Rat[1,1//8,1//1024,0]
        M = Q + h*eye(5)
        if h>0
            E = D + h*eye(2)
            C = A + h*eye(3) + B*inv(E)*transpose(B)
            @test positive(C) && positive(E)
            @test det(M) == det(E)*det(C)
        end
        T = G - transpose(R)*inv(M)*R
        @test S*T*S == conj(T)
        @test positive(real(T))
        @test det([M R; transpose(R) G]) == det(M)*det(T)
        @test isreal(det(T)) && real(det(T))>0
        @test T != G - R'*inv(M)*R
    end

    # Three null directions, two clamped and one common.
    K = [zeros(Rat,3,5); eye(5)]
    for s in Rat[0,1//100,-1//100]
        Z = s*Rat[1 0 1; 2 0 0; 0 0 1; 0 1 0; 0 -2 0]
        N = [eye(3); Z]
        L = [eye(3) transpose(Z)]
        W = N*inv(L*N)
        V = K - W*L*K
        P = [-Z eye(5)]
        H = transpose(P)*Q*P
        @test iszero(H*N)
        @test L*W == eye(3) && iszero(L*V)
        @test transpose(V)*H*V == Q
        @test det([W V]) == det([N K])/det(L*N)
        @test det([W V]) > 0
    end
    # det(iI_4)=1, but the damped inverse root tends to -1.
    @test det(im*eye(4)) == 1
    @test inv((zero(Rat)+im)^2) == -1
end
~~~

## Ordered rotations on a link in Appendix AH

Save the block as `link_face_order.jl` and run `julia --startup-file=no --threads=1 -O1 --check-bounds=yes link_face_order.jl` with Julia 1.12.3. No data files are needed. The program matches research R3080 at `697d41593f2efa7ab22d75cac4ba39d101c52142`. The first 607 checks include 91 rooted choices on three disks and one sphere, the failure of connectivity on a second sphere, a forbidden reordering and endpoint terms in the signed boosts. The remaining 120 expand the polar decomposition in exact rational complex arithmetic. Zero Immirzi parameter here tests only the curvature coefficient.

~~~julia
# Julia 1.12.3. Edge words are written in traversal order.
using Test
back(w) = -reverse(w)
function reducepath(w)
    stack = Int[]
    for e in w
        !isempty(stack) && last(stack) == -e ? pop!(stack) : push!(stack, e)
    end
    stack
end

# Each triangle supplies three distinct sides. Keep parallel cap sides.
function medial(triangles)
    nodes = Dict{Tuple{Int,Int},Int}()
    mid(i,j) = get!(nodes, minmax(i,j), length(nodes)+1)
    edges, owner = Tuple{Int,Int}[], Int[]
    for (a,b,c) in triangles, (i,j,k) in ((a,b,c),(b,c,a),(c,a,b))
        push!(edges,(mid(i,j),mid(j,k)))
        push!(owner,j)
    end
    tail(e) = edges[abs(e)][e>0 ? 1 : 2]
    head(e) = tail(-e)
    function cycle(w)
        s = Dict(tail(e)=>e for e in w)
        path = [first(w)]
        while length(path)<length(w)
            push!(path,s[head(last(path))])
        end
        @assert sort(path)==sort(w) && head(last(path))==tail(first(path))
        path
    end
    faces = [collect(i:i+2) for i in 1:3:length(edges)]
    cap = Int[]
    for j in unique(owner)
        w = -findall(==(j),owner)
        start = setdiff(tail.(w),head.(w))
        if !isempty(start)
            push!(edges,(only(setdiff(head.(w),tail.(w))),only(start)))
            push!(w,length(edges))
            push!(cap,-length(edges))
        end
        push!(faces,cycle(w))
    end
    isempty(cap) || push!(faces,cycle(cap))
    @assert length(nodes)-length(edges)+length(faces)==2
    edges,faces,!isempty(cap)
end

function audit(edges,faces,keep,root)
    known = Set(abs(e) for i in keep for e in faces[i])
    tail(e) = edges[abs(e)][e>0 ? 1 : 2]
    head(e) = tail(-e)
    paths = Dict(tail(first(faces[root]))=>Int[])
    tree = Set{Int}()
    for (pass,sides) in enumerate((sort!(collect(known)),eachindex(edges)))
        while true
            n = length(paths)
            for i in sides, e in (i,-i)
                haskey(paths,tail(e)) && !haskey(paths,head(e)) || continue
                paths[head(e)] = [paths[tail(e)]; e]
                push!(tree,i)
            end
            length(paths)==n && break
        end
        if pass==1 && !all(e->haskey(paths,tail(e)) && haskey(paths,head(e)),known)
            return false
        end
    end
    face = Dict(e=>i for (i,w) in pairs(faces) for e in w)
    pre, loops = Int[], Dict{Int,Vector{Int}}()
    function visit(i,enter)
        @assert i ∉ pre
        push!(pre,i)
        w = faces[i]
        if enter!=0
            w = circshift(w,-findfirst(==(enter),w))
        end
        p = paths[tail(first(w))]
        loops[i] = [p; w; back(p)]
        for e in w
            (abs(e) in tree || e==enter) && continue
            visit(face[-e],-e)
        end
    end
    visit(root,0)
    @test length(pre)==length(faces)
    @test isempty(reducepath(vcat([loops[i] for i in reverse(pre)]...)))
    @test all(abs(e) in known for i in keep for e in loops[i])
    true
end

@testset "Ordered circuits" begin
    sphere = [(1,2,3),(1,4,2),(2,4,3),(3,4,1)]
    fan = [(1,i,i+1) for i in 2:3]
    # Keep the exterior even when every central triangle is omitted.
    disk = [(5,i,mod1(i+1,4)) for i in 1:4]
    for ts in (sphere,disk,fan,sphere[1:1])
        edges,faces,cap = medial(ts)
        for mask in 0:(2^length(ts)-1)
            keep = [i for i in eachindex(ts) if isodd(mask>>(i-1))]
            cap && push!(keep,length(faces))
            for root in keep
                @test audit(edges,faces,keep,root)
            end
        end
    end
    oct = [(p==5 ? (p,i,mod1(i+1,4)) : (p,mod1(i+1,4),i))
           for p in 5:6 for i in 1:4]
    e,f,_ = medial(oct)
    @test !audit(e,f,[1,7],1)  # disconnected retained graph
    # Changing the order of based circuits can spoil the identity in SO(3).
    A = [1 0 0; 0 0 -1; 0 1 0]
    B = [0 0 1; 0 1 0; -1 0 0]
    H = (transpose(B)*A, B, transpose(A))
    @test H[3]*H[2]*H[1] == A*transpose(A)
    @test H[3]*H[1]*H[2] != A*transpose(A)
    # Open fans, including a change at either endpoint.
    for n in 1:6, mask in 1:(2^n-1)
        b = [0; [Int(isodd(mask>>(i-1))) for i in 1:n]; 0]
        r = [i^3+i for i in 1:n+1]
        @test sum(b[2:end-1].*diff(r)) == -sum(diff(b).*r)
        @test any(!iszero,diff(b))
    end
end

# Expand the polar factor from Q'*Q, keeping terms through degree two.
const P1 = [0 1; 1 0]
const P2 = [0 -im; im 0]
const P3 = [1 0; 0 -1]
K(x) = (x[1]*P1+x[2]*P2)*(Int128(1)//2)
function compact(x,y,g)
    X,Y = K(x),K(y)
    d,h = X-Y, (X^2+Y^2)*(Int128(1)//2)-Y*X
    m,n = d'+d, h'+h+d'*d
    b,c = m*(Int128(1)//2), (n-m^2*(Int128(1)//2))*(Int128(1)//2)
    a = im*g-1  # Q exp((i g - 1) B)
    (d+a*b, h+a*(c+d*b)+(a*b)^2*(Int128(1)//2))
end
area(x,y) = x[1]*y[2]-x[2]*y[1]
function velocity(p,q,t,u)
    [(t*q[2]-u*p[2])//area(p,q), (u*p[1]-t*q[1])//area(p,q)]
end
function circuit(p,q,r,t,u,v,g)
    x = velocity(p,q,t,u)
    y = velocity(q,r,u,v)
    z = velocity(r,p,v,t)
    a,b = compact(x,y,g)
    c,d = compact(y,z,g)
    e,f = compact(z,x,g)
    @test iszero(a+c+e)
    second = b+d+f+c*a+e*(a+c)
    @test second == (1+g^2)*im*P3*area(y-x,z-x)*(1//4)
    second
end
@testset "Mixed height coefficient" begin
    for g in (0//1,37//100,-37//100,2//1), r in ([1,2],[-2,3],[4,-1])
        p,q = [2,1],[-1,2]
        jet(t,u) = circuit(p,q,r,t,u,3,g)
        mixed = jet(1,1)-jet(0,1)-jet(1,0)+jet(0,0)
        @test mixed == (1+g^2)*im*P3*(1//(2*area(p,q)))
        @test !iszero(mixed)
    end
end
~~~

## Upper edge stars in the manuscript order in Section U.2

Extract [controls.zip](controls.zip) as under Replay. In the extracted `113-bulk-tensors` directory save this block as `lexical_sweep_check.jl` and run `julia --startup-file=no --threads=1 -O1 --check-bounds=yes lexical_sweep_check.jl` with Julia 1.12.3. The 3,673 checks match research R3077 at `5821ed8fd3b250986138638cdb0134f90ed83932`. The program uses the archive’s grid constructor, sorting the nominal spatial vertices in the order of Section 2. The [review guide](review.md) explains why subdivision sizes one through five cover the required incidences and which geometric questions remain separate.

~~~julia
# Run in 113-bulk-tensors beside the archived 111-flat-refinement directory.
using Test
include("../111-flat-refinement/flat_mesh_check.jl")

# Original mesh construction with the *spatial* parent vertices relabelled.
function sweep(m, rank)
    faces = [Tuple(sort(rank[collect(f)])) for f in last(FlatMesh.polyhedron())]
    cells, ids = FlatMesh.simplices(m,faces; withids=true)
    x = Vector{NTuple{14,Int}}(undef,length(ids))
    for (v,i) in ids
        x[i] = v
    end
    weight(j) = j == 13 ? 0 : j == 14 ? 13 : 13-j
    h = [-sum(weight(j)*v[j] for j in 1:14) for v in x]
    chains = [sort(collect(c); by=i -> h[i]) for c in cells]
    @test length(Set(cells)) == length(cells) == 20*m^4
    @test all(c -> allunique(h[c]), chains)
    # Reducing all positive entries of the top vertex to one preserves its star.
    targets = Set((c[4],c[5]) for c in chains if maximum(x[c[5]]) == 1)
    fans = Dict(edge => Int[] for edge in targets)
    for (i,c) in enumerate(chains), j in 1:4, k in j+1:5
        pair = (c[j],c[k])
        haskey(fans,pair) && push!(fans[pair],i)
    end
    capped = 0
    for ((a,b),star) in fans
        @test x[b][13] > 0
        # Each tetrahedron through the edge gives an adjacency or past contact.
        neighbors = Dict(i => Int[] for i in [0;star])
        sides = Dict{NTuple{4,Int},Vector{Int}}()
        for i in star, t in FlatMesh.subs(cells[i])
            a in t && b in t && push!(get!(sides,t,Int[]),i)
        end
        @test all(v -> 1 <= length(v) <= 2, values(sides))
        @test all((length(v) == 1) == all(j -> x[j][14] == 0,t) for (t,v) in sides)
        for owners in values(sides)
            i = first(owners)
            j = length(owners) == 1 ? 0 : last(owners)
            push!(neighbors[i],j)
            push!(neighbors[j],i)
        end
        upper = Set(i for i in star if h[last(chains[i])] > h[b])
        if !isempty(neighbors[0])
            capped += 1
            push!(upper,0)
        end
        @test !isempty(upper)
        @test all(i -> i in upper || any(in(upper),neighbors[i]),star)
        queue = [first(upper)]
        seen = Set(queue)
        while !isempty(queue)
            for i in neighbors[pop!(queue)]
                if i in upper && !(i in seen)
                    push!(seen,i)
                    push!(queue,i)
                end
            end
        end
        @test seen == upper
    end
    (length(targets),capped)
end

@testset "Upper cells in the manuscript order" begin
    points = Tuple.(first(FlatMesh.polyhedron()))
    rank = invperm(sortperm(points))
    @test sort(points)[rank] == points
    @test rank != 1:12
    println("lexicographic ranks ",rank)
    counts = [sweep(m,rank) for m in 1:5]
    println("reduced stars and stars meeting the past ",counts)
    @test counts == [(10,10),(83,63),(215,113),(222,60),(80,0)]
end
~~~

## Real spin differences in Section X.4

Save as `spin_germ_return.jl` and run `julia --startup-file=no --threads=1 -O1 --check-bounds=yes spin_germ_return.jl` with Julia 1.12.3. The 342 checks match research R3075 at `1c6f2ae9018dc4081ecae0ae6a5462ea444c2dee`. They test whole steps including the ends of a finite list, the shifted product rule, a cancellation example and the exponents in the proof. The [review guide](review.md) explains the example and which estimates require proof on the real spin sum.

~~~julia
# Julia 1.12.3, standard library. Exact signed sums on translated grids.
using Test
const Cq = Complex{Rational{BigInt}}
# Backward differences on the zero extension of a finite array.
back(a) = [a; zero(eltype(a))] - [zero(eltype(a)); a]
diffk(a,k) = foldl((v,_) -> back(v), 1:k; init=a)
at(a,m) = 0 <= m < length(a) ? a[m+1] : zero(eltype(a))
transform(a,z) = sum(a[i]*z^(i-1) for i in eachindex(a))
@testset "Real lattice before completion" begin
    for parity in (0,1), k in 0:9
        # j=m+parity/2. The character here advances by z at each whole step.
        a = Cq[(2m+parity)^2+im*m for m in 0:6]
        b = Cq[(1-m)^3-im*parity for m in 0:6]
        v = diffk(a.*b,k)
        for z in Cq[-1,im,-im,(3+4im)//5]
            @test transform(v,z) == (1-z)^k*transform(a.*b,z)
        end
        for m in 0:6+k
            @test at(v,m) == sum(binomial(k,r)*at(diffk(a,r),m)*
                at(diffk(b,k-r),m-r) for r in 0:k)
        end
    end
    # A unit phase on an equal and opposite pair, outside the local chart.
    for n in (1,2,5,20,100,512)
        beta = big(1)//(big(2)^n)
        t = beta/2
        phase = (1+im*t)^2/(1+t^2)
        @test abs2(phase) == 1
        @test (beta+(phase-conj(phase))/2)/beta == 1+im/(1+t^2)
        @test imag(phase)/beta > 9//10
    end
    for a in (900,2000)
        @test 44+27-a-(100-11-a) == -18
        @test 22-2a < 126-a < 200-a < -300
        @test 20 < 41//2 < 22
        @test (15-55//3)/2 < 0
        @test 10+(55+1//2)/6 < 20
        @test 20+3*85-280 < 0
        @test -3*(a-280)+2a+28//3 < -50
    end
end
~~~

## Reflecting one patch before synthesis in Appendix AG

Save as `profile_reflection.jl`. Run `julia --startup-file=no --threads=1 -O1 --check-bounds=yes profile_reflection.jl` with Julia 1.12.3. The 346 checks match research R3072 at `47ebc30ba162112b179269e5ffa40c3a9a1588ad`. They exercise the complex coefficient convention on two real quadratures, the spectral threshold and both combinations of readings. They include three failure cases. The proof for all smooth tests uses the analytical synthesis estimate.

~~~julia
# Julia 1.12.3. Standard libraries, exact complex rational arithmetic.
using Test, LinearAlgebra
const F = Complex{Rational{BigInt}}

# Four frequency patches, with a non-real first row and unequal attenuation.
U = F[1 im -1 -im; 1 1 1 1; 1 -im -1 im; 1 -1 1 -1]/2
B = Diagonal([4//5,1,1,1])*U
M = B'*Diagonal([1,0,0,0])*B
P = (25//16)*M
S = I-2P
O = [real(S) imag(S); -imag(S) real(S)]
c(j) = B'[:,j]
q(j) = [c(j); im*c(j)]
w = (im*q(1), im*q(2), -im*conj(q(3)), -im*conj(q(4)))

# An imaginary quartic on real data, complexified by its coefficients.
function gamma(v,n)
    sum(1:4) do k
        u = F[(k+2j+n)^3-k*j*n for j in 1:8]
        im*24*prod(transpose(u)*x for x in v)
    end
end
@testset "Reflecting one packet before synthesis" begin
    @test U*U' == I
    @test M*M != M
    @test P*P == P == P'
    @test M*P == (16//25)*P
    @test (I-2M)'*(I-2M) != I
    @test O'*O == I
    @test O*O == I
    @test !iszero(imag(S))
    for j in 1:4
        @test O*q(j) == (j==1 ? -1 : 1)*q(j)
        @test O*conj(q(j)) == conj(O*q(j))
    end
    for n in 1:12
        g = gamma(w,n)
        f = gamma(map(x -> O*x,w),n)
        @test !iszero(g)
        @test g+f == 0
        tree = F(3,n)
        late = F(1,-2)
        a,b = tree+g+late, tree+f+late
        @test (a+b)/2 == tree+late
        @test a-(g-f)/2 == tree+late
        @test a-(g-f)/2 != tree
        @test gamma(map(x -> -x,w),n) == g
    end
    # Both scalar spectral inequalities, including the cutoff tie.
    for t in 0:1//128:1
        r = t >= 1//2 ? -1 : 1
        @test abs(r+1) <= 4*(1-t)
        @test abs(r-1) <= 4*t
    end
end
~~~

## Calibrating the incoming state in Appendix AG

Save as `quadratic_calibration.jl` and run `julia --startup-file=no --threads=1 -O1 --check-bounds=yes quadratic_calibration.jl` on Julia 1.12.3. The 754 exact assertions reproduce R3131 at research revision `ff008952d5668fe61843db90c1bf938bc291dcce`. The original 497 cover the quadratic reconstruction. Another 257 check a cubic and a quartic together with a change of the inverse. Test the contraction with several representatives of the same singular system. The zero-strength case is a control used to check the result, never a required setting of the reconstruction. The test computes the nominal coefficient directly from a stationary equation and reconstructs it from the changed derivatives. It includes a singular phase, an invertible change invisible in a smaller measurement and two failure controls for the exchange. The simple examples test the algebra. The rank and signed estimates for the growing model require the analytical proof.

~~~julia
# Julia 1.12.3, standard libraries only. All contractions are bilinear.
using LinearAlgebra, Test
const C = Complex{Rational{BigInt}}
bil(x,y) = transpose(x)*y
const pairings = ((1,2,3,4),(1,3,2,4),(1,4,2,3))

# The variable x has stationary exponent -x'Hx/2 + sum(x_i^3/6 + x_i^4/24)
# with source m'x. Here x is a column, and ' in this comment is transpose.
# Boundary coordinates are w = W*x + a*(W*x).^2/2 + c*(W*x).^3/6.
function test_tree(H,W,D,M,a,c)
    G = inv(H)
    G1 = inv(H-transpose(W)*D*W)
    G2 = inv(H-2transpose(W)*D*W)
    # Independent covariance observations. Include an extra measured row.
    V = [W; C[1 0 1 0 0]]
    B(X) = V*X*transpose(W)
    left(b) = (adjoint(b)*b) \ adjoint(b)
    recovered = left(B(G1))*V*(G2-G1)*transpose(V)*transpose(left(B(G2)))
    @test recovered == D
    S = W*G1*transpose(W)
    T = recovered*inv(I+S*recovered)
    @test T == transpose(T)
    @test G == G1-G1*transpose(W)*T*W*G1
    r = T*W*G1*M
    Y = G1*(M-transpose(W)*r)
    @test Y == G*M
    @test r == D*W*Y

    @test transpose(Y)*(H-transpose(W)*D*W)*Y+transpose(r)*W*Y == transpose(M)*G*M

    # Direct derivatives on the changed model, including the higher
    # derivatives of w in both the phase and the corrected marks.
    z = W*Y
    pair(i,j) = a*z[:,i].*z[:,j]
    triple(i,j,k) = c*z[:,i].*z[:,j].*z[:,k]
    function current(i,j)
        b = D*pair(i,j) + a*(z[:,i].*(D*z[:,j])+z[:,j].*(D*z[:,i]))
        b -= a*(r[:,i].*z[:,j]+r[:,j].*z[:,i])
        Y[:,i].*Y[:,j]+transpose(W)*b
    end
    third(i,j) = W*G1*current(i,j)+pair(i,j)
    Q = sum(prod(Y,dims=2))
    for i in 1:4
        t = triple(setdiff(1:4,i)...)
        Q += bil(t,D*z[:,i])-bil(t,r[:,i])
    end
    changed = Q + sum(bil(pair(i,j),D*pair(k,l))+bil(current(i,j),G1*current(k,l))
                      for (i,j,k,l) in pairings)
    correction = sum(bil(third(i,j),T*third(k,l)) for (i,j,k,l) in pairings)

    # Independent nominal calculation. Solve Hx=m+x^2/2+x^3/6 through
    # the multilinear coefficient of the first three sources and read the fourth.
    x = [H\M[:,i] for i in 1:3]
    rhs = x[1].*x[2].*x[3]
    for (i,j,k) in ((1,2,3),(1,3,2),(2,3,1))
        rhs += (H\(x[i].*x[j])).*x[k]
    end
    nominal = bil(M[:,4],H\rhs)
    @test changed-correction == nominal
    if !iszero(D)
        @test !iszero(correction)
        @test changed+correction != nominal
        if a != 0
            incomplete(i,j) = W*G1*current(i,j)
            @test sum(bil(incomplete(i,j),T*incomplete(k,l))
                      for (i,j,k,l) in pairings) != correction
        end
    end
end

@testset "Quadratic entrance calibration" begin
    W = C[1 0 0 0 0; 0 1 0 0 0; 0 0 1 0 0; 0 0 0 1 0]
    M = C[1 2 0 im; im 0 1 2; 0 im 2 1; 0 2 1 -1; 1 0 im 1]
    for k in 1:3
        H = 3I+im*C[k 1 0 0 1;1 2 0 0 0;0 0 -k -1 -1;0 0 -1 -2 0;1 0 -1 0 0]
        for A in (zeros(Int,2,2), [1 2;2 4], [3 -1;-1 -2]), a in 0:1, c in -1:1
            D = im*k*kron([1 0;0 -1],A)
            test_tree(H,W,D,M,a,c)
        end
    end
    # Bare leg agreement need not imply agreement of exchange.
    H = [2 0;0 1]
    G1 = inv(C.(H-im*[0 0;0 1]))
    @test G1[:,1] == inv(H)[:,1]
    @test G1[2,2] != inv(H)[2,2]
    # A singular projected covariance can conceal an invertible response.
    Hs = C[1 im; im 0]
    @test inv(Hs)[1,1] == 0
    @test !iszero(inv(Hs)[:,1])

    for k in 1:4
        A = C[im*k 0; 0 0]
        first = inv(Hs-A)
        second = inv(Hs-2A)
        @test first[1,1] == second[1,1] == 0
        @test (second-first)[2,2] == first[2,1]*A[1,1]*second[1,2]
        @test !iszero((second-first)[2,2])
    end

    # Coarse powers in P. Errors refer to norms after assembling inputs.
    phase = -730+2*33
    inverse = phase+2*8
    leg = inverse+12
    @test phase == -664 && inverse == -648 && leg == -636
    for a in (900,2000)
        R = a-280
        eps = -2a-28//3
        @test -2R < -730
        @test -3R < -a-400
        @test -3R < eps
        @test leg-2R < eps
        @test inverse-2R < eps
        @test -a-400-R+8 < eps
    end
end

# Two nonzero settings with a singular boundary covariance. The new cubic
# changes the source of every internal line. A fourth derivative is linear in s.
@testset "Two strengths of one analytic phase" begin
    W = C[1 0 0; 0 1 0]
    H = C[2+im 0 im; 0 3-im 2im; im 2im 0]
    M = C[1 0 1 im; 2 1 im 1; 1 im 0 2]
    S0 = W*(H\transpose(W))
    @test iszero(det(S0))
    @test S0*[1,2] == zeros(2)
    for a in (-1,0,1), b in (0,1,3), c in (-2,1)
        D = im*C[a 1; 1 a]
        function reading(s)
            G = inv(H-s*transpose(W)*D*W)
            S = W*G*transpose(W)
            T = (s*D)*inv(I+S*(s*D))
            R = T*W*G*M
            y = G*(M-transpose(W)*R)
            z = W*y
            current(i,j) = y[:,i].*y[:,j]+s*im*b*transpose(W)*(z[:,i].*z[:,j])
            d(i,j) = W*G*current(i,j)
            # For a third response the boundary direction must also be corrected.
            L = [(I-S*T)*d(i,j) for i in 1:4, j in 1:4]
            q = sum(prod(y,dims=2))+s*im*c*sum(prod(z,dims=2))
            p = q+sum(bil(current(i,j),G*current(k,l))-bil(d(i,j),T*d(k,l))
                      for (i,j,k,l) in pairings)
            @test S-S*T*S == S0
            p,L
        end
        p0,l0 = reading(0)
        p1,l1 = reading(1)
        p2,l2 = reading(2)
        @test 2l1-l2 == l0
        diff = l2-l1
        # Use any solution. Perturb by an arbitrary null direction.
        for v in (-1,0,2)
            fit(i,j) = C[diff[i,j][1]/S0[1,1],0]+v*C[1,2]
            @test all(S0*fit(i,j) == diff[i,j] for i in 1:4 for j in 1:4)
            q2 = sum(bil(fit(i,j),S0*fit(k,l)) for (i,j,k,l) in pairings)
            @test 2p1-p2+2q2 == p0
            @test iszero(q2) == iszero(b)
        end
    end
    # A small singular value can destroy a fitted coefficient without
    # destroying its contracted prediction. Keep a radius constraint.
    for n in 2:10
        S = Diagonal([1//1,1//n^4])
        z = [1,n]
        approx = [1,-n]
        @test sum(abs,z-approx) == 2n
        @test abs(bil(z,S*approx)-bil(z,S*z)) == 2//n^2
    end
    @test -648+2*8 < -600
    @test -400+2*8 < -300
    @test 9-300+28//3 < 0
end
~~~

## Real controls for the phase correction in Appendix AG.9

Save as `collar_readout.jl` and run `julia --startup-file=no --threads=1 -O1 --check-bounds=yes collar_readout.jl` with Julia 1.12.3. The 338 exact tests use one incoming slot, two nearby spins, one remote spin and a private variable. The incoming covariance is singular. The extra local combination recovers the unknown quadratic change even though the weak spin term reaches the distant slot. Its force must be bounded before subtracting a displacement. The example illustrates the rank argument. It does not check the cell equations of the physical mesh.

For each real component of a requested derivative, use `phase_contrast(rho, order, t)`. Supply a function of the sign tuple returning the three-by-three density matrix in reference, ket and bra order. The three arms have equal amplitudes. Reverse the signs of the bra terms before conjugation. The reference must use the same strength of the unknown phase. Program the real or imaginary part of each corrected mark before recombining with factors of i for the imaginary choices. At each strength use t = P⁻⁶⁰ for orders two and three and t = 1 for order four. Pass the reconstructed derivatives to the formulas on pages 220–222. The controls needed for the last two orders depend on the second derivatives measured first.

The 255 other checks cover the signed differences, error powers and a normalized positive matrix with known mixed responses. The trace varies before normalization. The example uses 512-bit arithmetic and an exact polynomial exponent with phases that wind. Taking the logarithm of each entry separately can lose the branch. A second example crosses the principal strip even after forming the product. The final phase disturbance changes every entry by at most ε. It leaves a unit imaginary error after scaling if all four signs enter the phase and cancels if a sign is absent. These examples test extraction from supplied overlaps and give no bound on the cost of producing them.

~~~julia
# Julia 1.12.3, standard libraries only.
using LinearAlgebra, Test

"""One real component of a connected response from three-arm density matrices.
rho(signs) supplies one normalized matrix in reference, ket, bra order.
The bra program reverses the requested signs before conjugation.
"""
function phase_contrast(rho, order, t)
    order in 2:4 || throw(ArgumentError("order must be two, three or four"))
    isfinite(t) && t > 0 || throw(ArgumentError("positive step required"))
    ratio = one(complex(t))
    for signs in Iterators.product(ntuple(_ -> (-1,1), order)...)
        M = rho(signs)
        size(M) == (3,3) || throw(DimensionMismatch("three arms required"))
        mass = real(M[1,1])
        isfinite(mass) && mass > 0 || throw(ArgumentError("invalid reference"))
        z = M[2,3] / mass
        isfinite(z) && !iszero(z) || throw(ArgumentError("invalid coherence"))
        ratio *= prod(signs) == 1 ? z : inv(z)
    end
    log(ratio) / (2im*t)^order
end

@testset "A past layer with a singular incoming block" begin
    Q = Rational{BigInt}
    C = Complex{Q}
    outer(x,y) = x * transpose(y)
    # One incoming spin, two nearby spins, a distant spin and a private row.
    w,j,k,r,p = eachcol(Matrix{Q}(I,5,5))
    u,d = (4j+3k)/5,(3j-4k)/5
    v = transpose(hcat(w,d))
    L = r + u + (4//5)*p
    @test iszero(v*L)
    @test v*transpose(v) == I
    left(X) = (X'*X) \ X'
    for a in Q[-3,-1//3,0,2], b in Q[1//500,1//7,1], c in Q[1,5]
        H = 2outer(w,w) + c*outer(r-u,r-u) + outer(p-j,p-j) +
            im*(outer(w,d)+outer(d,w))
        @test iszero(H*L)
        charge = b*outer(u+r,u+r)
        @test !iszero(charge[2,4])
        delta = im*a
        G(s) = inv(H + charge - s*delta*outer(w,w))
        x = G(1)*w
        @test iszero(transpose(w)*x)
        @test iszero((H + charge - delta*outer(w,w))*x-w)
        B(s) = v*G(s)*hcat(w)
        @test B(1) == B(2)
        @test !iszero(B(1))
        y = v*(G(2)-G(1))*transpose(v)
        @test only(left(B(1))*y*transpose(left(B(2)))) == delta
        @test iszero(y[1,1])
        # A restricted lift can have arbitrarily large continuation.
        for h in Q[-10^5,1,10^5]
            @test v*(x+h*L) == v*x
            @test H*(x+h*L) == H*x
        end
    end
end

@testset "Centered signs, control ratios and precision" begin
    for l in 2:4
        tuples = collect(Iterators.product(ntuple(_ -> (-1,1),l)...))
        for powers in Iterators.product(ntuple(_ -> 0:4,l)...)
            sum(powers) <= 4 || continue
            f = sum(prod(z)*prod(z .^ powers) for z in tuples)
            @test f == (all(isodd,powers) ? 2^l : 0)
        end
        for a in (900,2000)
            r = a-280
            @test 2*60-2r+15 <= -730
            @test 3*60-3r+15 <= -a-400
            @test 3*60-2a+15 <= -a-400
            @test 2*60-2a+15 <= -730
            @test 3r > 2a+28//3
        end
    end
    @test 47 + 2*30 - 2*60 == -13
    setprecision(512) do
        t0 = BigFloat(2)^(-60)
        # A positive rank-one control Gram matrix. Neither diagonal nor trace
        # is fixed between sign choices. Large single phases wind many times.
        function read(l,t,c,signs)
            x = t .* signs
            val = (im^l)*prod(x)*c
            a = exp(val/2 + 11im*sum(signs) + signs[1]/BigFloat(7))
            b = exp(conj(val)/2 + 8im*signs[end] - signs[end]/BigFloat(5))
            vec = [one(a),a,b]
            vec*vec' / sum(abs2,vec)
        end
        for l in 2:4
            t = l == 4 ? one(BigFloat) : t0
            direct = zero(Complex{BigFloat})
            measured = zero(direct)
            for choices in Iterators.product(ntuple(_ -> 0:1,l)...)
                c = complex(BigFloat(1+sum(choices))/80,BigFloat(1-choices[1])/30)
                f = s -> read(l,t,c,s)
                result = phase_contrast(f,l,t)
                @test abs(c-result) < BigFloat(2)^(-300)
                direct += im^sum(choices)*c
                measured += im^sum(choices)*result
            end
            @test abs(direct-measured) < BigFloat(2)^(-290)
        end
        # A ket-arm phase of order epsilon can survive the scaled estimator.
        small = BigFloat(2)^(-100)
        for k in 1:4
            function disturbed(signs)
                ideal = read(4,one(BigFloat),0,signs)
                kick = exp(im*small*prod(signs[1:k]))
                U = Diagonal([one(kick),kick,one(kick)])
                M = U*ideal*U'
                @test maximum(abs,M-ideal) <= small
                M
            end
            bias = phase_contrast(disturbed,4,one(BigFloat))/small
            @test abs(bias - (k == 4 ? im : 0)) < BigFloat(2)^(-340)
        end
        # A ratio outside the principal strip aliases an imaginary fourth.
        alias = phase_contrast(s -> read(4,one(BigFloat),im/BigFloat(3),s),4,one(BigFloat))
        @test abs(alias-im*(1/BigFloat(3)-big(pi)/8)) < BigFloat(2)^(-300)
        @test_throws ArgumentError phase_contrast(s -> zeros(3,3),4,t0)
        @test_throws ArgumentError phase_contrast(identity,1,t0)
        @test_throws ArgumentError phase_contrast(identity,2,zero(t0))
        @test_throws DimensionMismatch phase_contrast(s -> ones(2,2),2,t0)
    end
end
~~~

## One phase strength with movable arguments in Appendix AG.10

Save as `phase_offsets.jl` and run `julia --startup-file=no --threads=1 -O1 --check-bounds=yes phase_offsets.jl` with Julia 1.12.3. The first 726 assertions use exact complex rationals. A stationary solver works directly in square-free variables with a nonlinear incoming coordinate map and nonlinear readings. It computes mixed derivatives from one envelope derivative. Compare against independent solves with the phase absent. The cases include a singular incoming covariance, a missing contraction if only the first offsets are applied, and a fixed quartic with raw bias 3i/2. Removing one of its four legs makes the test blind. The final 14 assertions check sign cancellation, an alias from rounding the combined offset and the error powers. These controls cannot establish the ability to move the phase arguments separately.

~~~julia
# One strength of the extra phase, with offsets on its own arguments.
# The coefficient of a square-free monomial is a mixed derivative.
using Test, LinearAlgebra
const Q = Complex{Rational{BigInt}}
const axes4 = [Q[i == j for i in 1:4] for j in 1:4]
const axes2 = [Q[i == j for i in 1:2] for j in 1:2]
const t0, w0 = zeros(Q,4), zeros(Q,2)
const tdir = [(t,w0,w0) for t in axes4]
const qdir = [(t0,w,w0) for w in axes2]
const ddir = [(t0,w0,w) for w in axes2]
const splits = ((1,2,3,4),(1,3,2,4),(1,4,2,3))

# Subset convolution. The first entry corresponds to the empty set.
function mul(u,v)
    r = zero(u)
    for k in 0:length(r)-1
        j = k
        while true
            r[k+1] += u[j+1]*v[1+(k⊻j)]
            j == 0 && break
            j = (j-1)&k
        end
    end
    r
end

# Stationary value with nonlinear marks, a nonlinear pair w and an
# extra phase polynomial in w+d. The bare action is independent of d.
function tree(H,A,c,g,dirs...)
    n = 1 << length(dirs)
    function src(b,i)
        y = zeros(Q,n)
        for (k,dir) in enumerate(dirs)
            y[1+(1<<(k-1))] = dir[b][i]
        end
        y
    end
    t = [src(1,j) for j in 1:4]
    q = [src(2,j) for j in 1:2]
    d = [src(3,j) for j in 1:2]
    x,y,z = ntuple(_ -> zeros(Q,n),3)
    K = copy(H)
    K[1:2,1:2] -= im*A
    G = inv(K)
    for k in 1:n
        w = (x+mul(x,y),y+mul(x,z))
        u,v = w[1]+d[1],w[2]+d[2]
        p = im*(A[1,1]*u+A[1,2]*v+2c*mul(u,v)+4g*mul(mul(u,u),u))
        r = im*(A[2,1]*u+A[2,2]*v+c*mul(u,u))
        if k == n
            marks = (x+mul(y,z),y+x,x+z+mul(x,x),x+y+im*z)
            # Envelope derivative along the first direction, taking
            # the coefficient of the other variables only.
            a,b,e = first(dirs)
            return sum(a[i]*marks[i][n-1] for i in 1:4) +
                   sum(b[i]*w[i][n-1] for i in 1:2) + e[1]*p[n-1]+e[2]*r[n-1]
        end
        # Bare interactions x²z + xy² + y³z. Solve each coefficient
        # once, since every proper subset precedes it in integer order.
        p += q[1]
        r += q[2]
        fx = 2mul(x,z)+mul(y,y)+p+mul(p,y)+mul(r,z)+
             t[1]+t[2]+t[3]+2mul(t[3],x)+t[4]
        fy = 2mul(x,y)+3mul(mul(y,y),z)+r+mul(p,x)+
             mul(t[1],z)+t[2]+t[4]
        fz = mul(x,x)+mul(mul(y,y),y)+mul(r,x)+mul(t[1],y)+t[3]+im*t[4]
        x[k+1],y[k+1],z[k+1] = G*[fx[k+1],fy[k+1],fz[k+1]]
    end
    error("no derivative")
end

function offset_test(singular,A,c,g)
    H = Q[2 0 0; 0 1 im; 0 im !singular]
    f(ds...) = tree(H,A,c,g,ds...)
    bare(ds...) = tree(H,zero(A),0,0,ds...)
    M = I+[f(q,d) for q in qdir,d in ddir]
    S = [f(q,h) for q in qdir,h in qdir]
    S0 = [bare(q,h) for q in qdir,h in qdir]
    @test iszero(det(S)) == singular
    @test M == I+im*S*A
    @test inv(M) == I-im*S0*A
    a = map(tdir) do t
        p = -(M\[f(q,t) for q in qdir])
        @test p == -[bare(q,t) for q in qdir]
        dir = (t[1],w0,p)
        @test all(iszero(f(d,dir)) for d in ddir)
        # Program a real offset and an imaginary mark load together.
        U = (im*real(t[1]),w0,-imag(p))
        V = (im*imag(t[1]),w0,real(p))
        @test all(U[i]+im*V[i] == im*dir[i] for i in 1:3)
        dir
    end
    acc(i,j) = -(M\[f(q,a[i],a[j]) for q in qdir])
    b(i,j) = [f(d,a[i],a[j]) for d in ddir]
    for i in 1:3, j in i+1:4
        @test acc(i,j) == -[bare(q,tdir[i],tdir[j]) for q in qdir]
        @test b(i,j) == -[f(d,h) for d in ddir,h in ddir]*acc(i,j)
        @test f(a[i],a[j]) == bare(tdir[i],tdir[j])
    end
    for (i,j,k,l) in splits
        @test transpose(b(i,j))*acc(k,l) == transpose(b(k,l))*acc(i,j)
        @test f(a[i],a[j],a[k]) == bare(tdir[i],tdir[j],tdir[k])
        @test f(a[i],a[j],a[k],a[l]) == f(a[l],a[k],a[j],a[i])
    end
    correction = sum(transpose(b(i,j))*acc(k,l) for (i,j,k,l) in splits)
    @test f(a...)+correction == bare(tdir...)
    @test iszero(correction) == iszero(A)
    @test f(tdir...) != bare(tdir...)
    f(tdir...) - bare(tdir...)
end

@testset "One phase, including a common unscaled quartic" begin
    for singular in (false,true)
        for A in (Q[1 2; 2 -1],Q[1 0; 0 0]), (c,g) in ((0,0),(3,-2),(0,5))
            offset_test(singular,A,c,g)
        end
        bias = offset_test(singular,zeros(Q,2,2),0,1)
        @test 2bias-bias == (3//2)*im
        # Cancel the first-coordinate gradient on leg three only.
        flat = (axes4[3]-axes4[1],w0,w0)
        ds = (tdir[1],tdir[2],flat,tdir[4])
        @test tree(Q[2 0 0; 0 1 im; 0 im !singular],zeros(Q,2,2),0,1,ds...) ==
              tree(Q[2 0 0; 0 1 im; 0 im !singular],zeros(Q,2,2),0,0,ds...)
        @test offset_test(singular,zeros(Q,2,2),0,3) == 3bias
    end
end

@testset "Separate rounding keeps the lower signs absent" begin
    signs = collect(Iterators.product(ntuple(_ -> (-1,1),4)...))
    scale = 37
    v = [2//3,-1//5,1//7,3//4]
    rounded = round.(Int,scale*v)
    comb(s) = sum(s[i]*rounded[i] for i in 1:4)
    bad(s) = round(Int,scale*sum(s[i]*v[i] for i in 1:4))
    for k in 0:3
        @test iszero(sum(prod(s)*comb(s)^k for s in signs))
    end
    @test sum(prod(s)*comb(s)^4 for s in signs) == 16*24*prod(rounded)
    @test !iszero(sum(prod(s)*bad(s)^2 for s in signs))
    for a in (900,2000)
        @test 60+15//2-a < -730
        @test -730+8+12+8 <= -700
        @test -400+8 <= -390
        @test -390+280 < -28//3
    end
end
~~~

## Cubic phases on the physical past data in Appendix AG

Save as `cubic_cap_transfer.jl`. Run `julia --startup-file=no --threads=1 -O1 --check-bounds=yes cubic_cap_transfer.jl` with Julia 1.12.3. The 312 checks match research revision `9550c12099a2b68ff8e134f764294e9b24df09f3`. The first 111 cover local changes and the last 201 test the translated pair forces. Check all three ways to fix one site and the three ways to divide four rays into pairs. A single centered exchange survives in the finite example. This tests the averaging argument without establishing a sharp cubic threshold. The polynomial test extracts the fourth coefficient by inclusion and exclusion, with both choices of sign. The second test includes the part of the variation lost by restriction. The rational power checks assume the analytical estimates in the paper.

~~~julia
# Julia 1.12.3, standard libraries. No input data or random draws.
using LinearAlgebra, Test

# A cubic in two physical coordinates pulled back through a nonlinear chart.
# Contract bilinearly, including for a complex symmetric inverse.
U = [2 1; -1 3]
B(x,y) = [x[1]*y[1]+x[2]*y[2], x[1]*y[2]+x[2]*y[1]]
function cubic(x,y)
    a,b = x
    c,d = y
    [2a*c+a*d+b*c-3b*d, a*c-3a*d-3b*c+4b*d]
end
bil(x,y) = transpose(x)*y
G = Complex{Int}[3+im 1-2im; 1-2im 4+im]
old(x,y) = [x[1]*y[1]-x[2]*y[2], 2x[2]*y[2]+x[1]*y[2]+x[2]*y[1]]
splits = ((1,2,3,4),(1,3,2,4),(1,4,2,3))

# Homogeneous degree four. The pullback contributes 3/6/2 and the
# half-square of the gradient contributes 1/2/2^2.
function fourth(x,s)
    w = U*x
    f = s*cubic(w,w)
    j = old(x,x)
    k = j+transpose(U)*f
    (2bil(f,B(x,x))+bil(k,G*k)-bil(j,G*j))//8
end
function mixed(t,s)
    sum(0:15) do mask
        v = sum(i -> ((mask >> (i-1)) & 1)*t[i], 1:4)
        (-1)^count_ones(mask)*fourth(v,s)
    end
end
function pairs(t,s)
    d(i,j) = s*cubic(U*t[i],U*t[j])
    q(i,j) = transpose(U)*d(i,j)
    cross(i,j,k,l) = bil(d(i,j),U*G*old(t[k],t[l])+B(t[k],t[l]))
    sum(cross(i,j,k,l)+cross(k,l,i,j)+bil(q(i,j),G*q(k,l))
        for (i,j,k,l) in splits)
end

@testset "Cubic phase on the past data" begin
    for a in -2:2, b in -2:2, s in (im,-im)
        t = ([1,a], [b,1+im], [2-im,a+b], [a-b,3])
        @test mixed(t,s) == pairs(t,s)
    end
    # The link is row 1. Differentiate A(s)L(s)=I with a vertical residual.
    A = [1 0 0; 0 1 0]
    V = [0 0 0; 0 0 0; 1 -1 2]
    L = [1 0; 0 1; 2 -1]
    for a in -2:2, b in -2:2
        Ap = [a 1 b; 2 b -1]
        Lp = -L*Ap*L+V*L
        @test Ap*L+A*Lp == zeros(Int,2,2)
        y = [1,b,a]
        r = Lp*A*y+L*[0,3]
        @test (A*r+Ap*y)[1] == (Ap*(y-L*A*y))[1]
    end
    # Exponents in L, up to the slack of the manuscript.
    h = -14
    eta = h+1//2
    sample2 = 36//5
    sampleinf = h+3//2*(37//5)+1//5
    es = eta+sample2
    d = maximum((h-1+es, sampleinf+eta+es, 2eta))-h
    @test d == -73//10
    q = d+sample2
    @test q == -1//10
    @test 2q == -1//5
    @test max(-6//5,-27//200,-963//800+eta-h,-55+45//2+803//100-h) == -27//200
    spin = 2max((h-1+7)//2,-6)-h
    @test spin == 6
    @test max(q-27//200,d+spin) < 2q
    @test 3*(-181//10+sample2)+72//5 == -183//10
    for a in (900,2000)
        @test maximum((300-a,612+200-a,255-280,273-310)) < 0
        @test -3*(a-280)+2a+10 <= -50
    end
end

@testset "Cubic pair forces under common translations" begin
    # Exponents up to slack. Keep the actual sampling norm in the proof.
    h, D, K = -14, 1, 36//5
    row = D+h//2-K
    @test row == -66//5
    @test K+row-h+(h-D)+7 == 0
    @test 2K+2row-2h+4*(h-D)-3h+2D == 0
    @test 6-7 < 0
    @test -27//200 < 0

    # Two-site inputs with disjoint labels. Each tuple coefficient is
    # split between two alternatives with every absolute row sum one.
    for n in (1,2,4,8)
        m = 4n+1
        grid = [(i,j,i+j,i-j) for i in -n:n for j in -n:n]
        # Reciprocal of a symmetric Hessian with real part I.
        G0 = [1 -im; -im 1] .// 2
        @test [1 im; im 1]*G0 == I
        function drive(a,b)
            d = zeros(Rational{Int},m)
            a == b && (d[2n+1+a] += 1//2)
            -a == b && (d[mod1(2n+2+a,m)] += 1//2)
            d
        end
        function exchange(x,y)
            t = (transpose(x[1:2])*G0*y[1:2])
            t+dot(x[3:end],y[3:end])
        end
        for a in -2n:2n
            @test sum(sum(drive(a,b)) for b in -2n:2n) == 1
            @test sum(sum(drive(b,a)) for b in -2n:2n) == 1
        end
        @test sum(drive(a,b) for a in -2n:2n for b in -2n:2n) == ones(Int,m)
        for (i,j,k,l) in ((1,2,3,4),(1,3,2,4),(1,4,2,3))
            left = [drive(u[i],u[j]) for u in grid]
            right = [drive(u[k],u[l]) for u in grid]
            @test sum(x->sum(abs2,x),left) <= m
            @test sum(y->sum(abs2,y),right) <= m
            @test all(abs2(exchange(x,y)) <= sum(abs2,x)*sum(abs2,y)
                      for (x,y) in zip(left,right))
            # A bounded change at the centered measurement can survive.
            @test !iszero(exchange(drive(0,0),drive(0,0)))
            @test m//length(grid) <= 2//n
        end
    end
end
~~~

## The four past ray regions in Appendix AG

Save as `four_ray_phase.jl` and run `julia --startup-file=no --threads=1 -O1 --check-bounds=yes four_ray_phase.jl` with Julia 1.12.3. The 479 assertions reproduce research revision `ab4be4e873862b1a3e2185069c119267704b8141`. The original 282 cover the ray regions, error placements and powers. Another 94 check moving the marks and the reference signs. The next 78 include a blind direction for two area measurements, inversion on a different direction and the conjugate ordering. The last 25 check the critical power and translation grid, including failure for parallel directions. The code assumes the analytical sampling and transfer estimates. The finite examples do not test a growing foam.

~~~julia
using Test, LinearAlgebra

# Count exponents in L, suppressing logarithmic losses.
@testset "Four incoming rays and the past phase" begin
    h = -14
    eta = h+1//2
    sample2 = 36//5
    sup_unit = h + 3//2*(37//5) + 1//5
    @test sup_unit < 0
    err2, errinf = eta+sample2, eta
    pred2, predinf = 7, h-1
    # For each choice of error factors, use counting two-norms in two
    # slots and suprema in the rest. Both anchored row sums are needed.
    for choice in Iterators.product(ntuple(_->0:1,4)...)
        k = sum(choice)
        k==0 && continue
        bound = minimum(sum((choice[j]==1 ? (j in pair ? err2 : errinf) :
                     (j in pair ? pred2 : predinf)) for j in 1:4) - 2h
                     for pair in ((1,2),(1,3),(1,4),(2,3),(2,4),(3,4)))
        @test bound == (k==1 ? -13//10 : k==2 ? -73//5 :
                        k==3 ? -131//10 : -58//5)
    end
    # A tensor connecting one site in each patch evades the support test.
    # Monomials missing any patch give zero on the pure predictions.
    function fourth(t)
        sum((-1)^count(iszero,s)*prod(s[j] for j in t)
            for s in Iterators.product(ntuple(_->0:1,4)...))
    end
    for t in Iterators.product(ntuple(_->1:4,4)...)
        @test fourth(t)==Int(allunique(t))
    end
    for a in (900,2000)
        @test 4*100-2a < 0
        @test 4*204 + 2*200-2a < 0
        @test 4*85 - 2*280 < 0
        @test 4*91 - 2*310 < 0
        @test 3*(-a+280)+2a+28//3 < -50
    end
end

@testset "Calibration on the past spins" begin
    # Exponents for a conjugate mark transferred between histories.
    h, b, M, Q = -14, -55, 15, 37//5
    eta = h+1//2
    strip, bulk = 3//2*(h+Q), h+M//2
    @test max(strip,h,bulk,h//2,eta+3Q/2+bulk) == -13//2
    @test bulk+h//2 == eta
    @test 2h+1//2+(Q-1//2)/2 < eta
    loss = eta/2
    @test b+3M+loss < eta
    error2 = max(36//5+eta,loss)
    @test error2 == -63//10
    # The two moved marks can have larger pointwise center errors.
    for slots in Iterators.product(0:1,0:1,0:2,0:2)
        sum(slots)==0 && continue
        function cost(j,two)
            slots[j]==0 && return two ? 7 : -15
            two && return error2
            slots[j]==1 ? eta : loss
        end
        best = minimum(sum(cost(j,j==r || j==s) for j in 1:4)-2h
                       for r in 1:3 for s in r+1:4)
        @test best <= -13//10
    end

    # One direct phase and the two changes in the comparison, in units
    # of its fourth differential. The error on a common reference survives.
    for p in (-3,0,2), r in (-1,0,4), g in (1,im,1-2im)
        scattering = x -> 2+im*x*g
        control = (x,y) -> 5-im+im*(x-y)*g
        @test control(p,r)-control(p,p) == scattering(p)-scattering(r)
        @test scattering(p)-control(p,0)+control(p,p) == 2
    end
end

@testset "A phase on spins alone" begin
    # Two spacelike faces of one tilted tetrahedron. Work with relative
    # area derivatives, dividing out the nonzero areas.
    c = fill(1//210,3)
    eye = Matrix{Rational{BigInt}}(I,3,3)
    x,y,z = eachcol(eye)
    edges = (hcat(x,y),hcat(y-x,z-x))
    gram(E) = E'*(eye-c*c')*E
    rows = [E*inv(gram(E))*E'/2 for E in edges]
    blind = (x*x'-y*y', x*y'+y*x')
    @test iszero(det([sum(b.*a) for b in rows,a in blind]))
    n, u, v = (x+2y+2z)/3, (2x+y-2z)/3, (-2x+2y-z)/3
    T = (u*u'-v*v', u*v'+v*u')
    @test all(a->iszero(a*n) && iszero(tr(a)),T)
    response = [sum(b.*a) for b in rows,a in T]
    @test !iszero(det(response))
    for (j,E) in enumerate(edges), (k,a) in enumerate(T)
        t = gram(E)
        d = E'*a*E
        @test (det(t+d)-det(t-d))/(4det(t)) == response[j,k]
    end
    for p in -2:2, q in -2:2
        @test response \ (response*[p,q]) == [p,q]
    end
    # Boosted quartet. Its tangential frequencies, including the
    # opposite sheets, must be distinct on the nominal past plane.
    rays = [(s*4*v+3*z)/5 for v in (x,y) for s in (-1,1)]
    @test rays[1]+rays[2] == rays[3]+rays[4]
    @test all(v->dot(v,v)==1,rays)
    for s in (-1,1)
        p = [t*(v-s*c) for v in rays for t in (-1,1)]
        @test length(unique(p)) == 8
        @test all(v->1-s*dot(c,v)>0,rays)
    end

    # Character selection with exact fourth roots. Use disjoint
    # sets of sites. Conjugate the coefficients before continuation.
    root = complex(0//1,1//1)
    F = [root^(-j)/4 for j in 0:3]
    modes = [root^j for j in 0:3]
    @test transpose(F)*modes == 1
    @test transpose(F)*conj(modes) == 0
    shots = (modes,modes,conj(modes),conj(modes))
    forms = (F,F,conj(F),conj(F))
    function phase4(data,a)
        signal = prod(transpose(forms[j])*data[j] for j in 1:4)
        reverse = prod(forms[j]'*data[j] for j in 1:4)
        -im*a*signal+im*conj(a)*reverse
    end
    for a in (-1,1,im,-im,2+3im)
        @test isreal(phase4(ntuple(j->[0,1,j,3],4),a))
        d4 = sum((-1)^count(iszero,u)*phase4(ntuple(j->u[j]*shots[j],4),a)
                 for u in Iterators.product(ntuple(_->0:1,4)...))
        @test im*d4 == a
        @test im*phase4(map(conj,shots),a) == -conj(a)
        for j in 1:4
            @test iszero(phase4(ntuple(k->k==j ? conj(shots[k]) : shots[k],4),a))
        end
    end
    # Operator exponent, fixed-index sum and uniform real cutoff.
    h, M = -14,15
    @test 2h+4*(h//2) == 4h
    @test 2h+2h+3h//2+3//2+9M//2 == -8
    @test 4h+3*(404-2*900) < 0
end

@testset "Translating a common spin phase" begin
    # Critical row exponent and the power saved by one shell error.
    h, D = -14, 1
    row = h+2D
    @test row == -12
    @test row-2h+2*7+2*(h-D) == 0
    @test 2h+(2h-D)+3*(-h+D) == row
    @test row-2h+4*(h-D)+2D-3h == 0
    # Bound one order D^-2 remainder in two-norm on the full volume.
    @test row-2h+(h-2D+(3D-3h)//2)+7+2*(h-D) == -1//2
    # Two projected radial offsets. On this rational grid the map is
    # injective. Along just one direction it leaves repeated pairs.
    for n in (1,2,4,8)
        X = [(i,j) for i in -n:n for j in -n:n]
        sites = -3n:3n
        f = [(3i+4j,4i-3j) for (i,j) in X]
        @test length(unique(f)) == (2n+1)^2
        @test length(unique([(i,-i) for (i,j) in X])) == 2n+1
        near = [sum(abs(5a-u)<=2 && abs(5b-v)<=2 for (u,v) in f)
                for a in sites, b in sites]
        @test maximum(near) == 1
        # Place each row budget on its largest count.
        @test sum(maximum(near,dims=2)) <= length(sites)
        @test sum(maximum(near,dims=2))//length(X) <= 2//n
    end
end
~~~

## Calibrating the incoming phase in Appendix AG

Save as `band_phase.jl` and run `julia --startup-file=no --threads=1 -O1 --check-bounds=yes band_phase.jl` with Julia 1.12.3. Research R3065 at `0755508367a09270981e17c4bcab98ccd0512832` gives the same 2,217 exact checks. The first loop compares direct permutations and differences for all 495 monomials up to degree four in eight variables. The offsets stand for translated coordinates. The second calculation tests an arbitrary complex tensor on four disjoint two-dimensional spaces, including the conjugate term of the imaginary polynomial. The final checks concern the Jacobian and powers of the refinement parameter. The signed comparison, profile propagation and continuum estimates require the analytical proof.

~~~julia
using Test

# Independent finite algebra for Appendix AG. Two quadratures per mode.
incoming(j,n) = [k==j ? im : k==n+j ? -1 : 0 for k in 1:2n]
outgoing(j,n) = conj.(incoming(j,n))
function fourth(f,base,dirs)
    sum((-1)^count(iszero,s)*f(base+sum(map(*,s,dirs)))
        for s in Iterators.product(ntuple(_->0:1,4)...))
end

@testset "Input phase and one-sided calibration" begin
    # All monomials through degree four, including nonzero offsets.
    n = 4
    cols = (incoming(1,n),incoming(2,n),outgoing(3,n),outgoing(4,n))
    bra = (cols[1],cols[2],zero(cols[3]),zero(cols[4]))
    x = [j+im*(j+1) for j in 1:2n]
    y = [1-j*im for j in 1:2n]
    for a in 0:8, b in a:8, c in b:8, d in c:8
        idx = (a,b,c,d)
        mon(z) = im*prod(j==0 ? one(z[1]) : z[j] for j in idx)
        t = fourth(mon,x,cols)
        # Polarize directly, independently of the subset differences.
        ref = sum(im*prod(idx[j]==0 ? 0 : cols[k[j]][idx[j]] for j in 1:4)
                  for k in Iterators.product(ntuple(_->1:4,4)...)
                  if allunique(k))
        @test t == ref
        @test fourth(mon,y,bra)==0
        @test fourth(mon,y,cols)==t
        signal = 3t - 3*fourth(mon,y,bra)
        mixed = 3t - 2*fourth(mon,y,cols)
        common = 3t - 3*fourth(mon,y,cols)
        @test signal - (mixed-common) == 2ref
    end
    # Four disjoint two-dimensional spaces. One tensor acts on every test.
    T(i,j,k,l) = (i*j+k*l) + im*(2i-j*k+l)
    function tensor(a,b,c,d)
        sum(T(i,j,k,l)*a[i]*b[j]*c[k]*d[l]
            for i in 1:2,j in 1:2,k in 1:2,l in 1:2)
    end
    U(z) = (z[1:8] - im*z[9:16]) .* (-im//2)
    form(z) = tensor(U(z)[1:2],U(z)[3:4],conj.(U(conj.(z)))[5:6],
                    conj.(U(conj.(z)))[7:8])
    for gain in (2-im,-1,im)
        phase(z) = gain*form(z)-conj(gain*form(conj.(z)))
        @test real(phase(collect(1:16)))==0
        for a in 1:2,b in 1:2,c in 1:2,d in 1:2
            dirs=(incoming(a,8),incoming(2+b,8),outgoing(4+c,8),outgoing(6+d,8))
            @test fourth(phase,[j+im for j in 1:16],dirs)==gain*T(a,b,c,d)
        end
    end
    # Radial coarea identity on exact rational noncollinear momenta.
    for r in 1:6, t in 1:5, u in (-3//5,0//1,4//5)
        E=r+t
        p2=r^2+t^2+2r*t*u
        np=r+t*u
        @test (E^2-p2)/(2*(E-np))==r
        @test (r//t)/(1-u)==r/(E-np)
    end
    for a in (900,2000)
        @test 4*85-2*280 < 0
        @test -3*(a-280)+2a+28//3 < -50
        @test -2*(a-280)+a+24//5 < 0
    end
end
~~~

## Keeping source ratios and checking the wave settings in Appendix AF

Page 206 uses extra settings to retain the source signal after discarding the wave register. First estimate the ratios with sources at zero, one third and two thirds of each target phase. Multiply the full source phase by those fractions with its shape fixed. Use a common normalization and the same slots in every calibration and measurement. All slots off gives the reference. The 64 other calibration choices have at most two slots active. For the main measurement use all 161 signed choices with the amplitude factors in the manuscript. The gains must factor across single slots and pairs for the alternating products to cancel them exactly.

Page 207 treats uncertainty in the two real readings. Reuse the sixteen products after taking their principal logarithms. For each subset S replace the factor i by −i for imaginary choices at slots in S only. This gives T_S without taking any new readings. Multiply its magnitude by the product of the inverse calibration radii on S. The largest of the fifteen nonempty results bounds the worst change from below after multiplying by the absolute common gain. Fifteen times that bound suffices from above. Compare both with the scattering scale. This test assumes independent disks of possible corrections and a calibrated common gain. The lower bound need not hold for a restricted set of errors.

<details>
<summary>Replay the calibrated trace and quadrature tests (202 checks)</summary>

Save as `phase_setting_trace.jl` and run `julia --startup-file=no --threads=1 -O1 --check-bounds=yes phase_setting_trace.jl` with Julia 1.12.3 and its standard libraries. Research R3105 and R3107 at `d801d9d4643d8d544e1bab59b49fd080a934edf2` give the same file. The 133 trace checks use rational monomials and a 256-bit Gram example with winding, an imposed fourth and a separate false binding shift. The 69 additional checks use exact arithmetic. They test a quarter turn before a linear response, a setting mismatch and both error bounds over the disks. None measures physical control drift.

~~~julia
using Test

# One signed selector per active slot.  Calibration uses at most two.
function wave_gain(D,s)
    m = findall(!iszero, collect(s))
    at(i,k) = D(ntuple(j -> (j==i || j==k) ? s[j] : 0,4))
    g = one(D((0,0,0,0)))
    for i in m
        g *= at(i,i)
        for k in m
            i<k && (g *= at(i,k)/(at(i,i)*at(k,k)))
        end
    end
    g
end

@testset "Tracing out calibrated real phases" begin
    # Exponents of both source variables, then the four wave strengths.
    # Bra conjugation is evaluated by swapping u and v before calibration.
    for p in Iterators.product(ntuple(_->0:3,6)...)
        sum(p)<=3 && sum(p[3:6])>0 || continue
        f(u,v,s) = u^p[1]*v^p[2]*prod(s.^p[3:6])
        function residual(r)
            x = (r,2r,-3r,r)
            function D(s)
                f(0,0,s)*(-1//1) +
                  3*(f(0,1//3,s)-f(0,2//3,s)+f(1//3,0,s)-f(2//3,0,s))
            end
            at(i,k) = D(ntuple(j -> (j==i || j==k) ? x[j] : 0,4))
            f(1,1,x)+sum(at(i,k) for i=1:4 for k=i+1:4)-2sum(at(i,i) for i=1:4)
        end
        @test residual(1)+residual(-1)==0
        sum(p)<=2 && @test residual(1)==0
    end
    plus = vec(collect(Iterators.product(ntuple(_->0:2,4)...)))
    both = unique([plus;map(s -> .-s,plus)])
    @test length(both)==161
    @test count(s -> 1<=count(!iszero,s)<=2,both)==64

    setprecision(256) do
        # A Gram family with nonconstant norms, phase winding, a cubic
        # mixing both sources and an independent true fourth phase.
        q = big"1e-16"
        w(s) = sum(s)/8
        a(v,s) = v*(1+q*w(s))
        h(v,s) = 1801v*w(s)+q*(v^2*w(s)+v*w(s)^2)+q^3*prod(s)
        normlog(v,s) = -big"0.125"*w(s)^2+q*(w(s)^3+v*w(s)^2)
        zero4 = (0,0,0,0)
        function Z(u,v,b,c)
            exp(normlog(u,b)+normlog(v,c)-(a(u,b)-a(v,c))^2/2+
                im*(h(v,c)-h(u,b)))
        end
        M(u,v,b) = Z(u,v,b,b)/Z(u,v,zero4,zero4)
        function D(v,b)
            count(!iszero,b)<=2 || error("too many pilot slots")
            (M(0,v/3,b)/M(0,2v/3,b))^3 / sqrt(real(M(0,0,b)))
        end
        src = BigFloat[-1,0,2]
        g = Dict((v,b)=>wave_gain(s->D(v,s),b) for v in src for b in both)
        for u in src, v in src
            ratio(b) = conj(g[u,b])*g[v,b]*M(u,v,b)
            @test abs(sum(ratio,both)/161-1) < 500q^2
            @test all(b -> abs(ratio(b)+ratio(.-b)-2)<1000q^2,plus)
        end
        # All pair gains disappear from the fourth even with pilot errors.
        for c in Iterators.product(ntuple(_->1:2,4)...)
            result = one(Complex{BigFloat})
            for mask in 0:15
                b = ntuple(i -> isodd(mask >> (i-1)) ? c[i] : 0,4)
                bad = wave_gain(s -> D(src[3],s)*cis(q*sum(abs2,s)^2),b)
                y = bad*Z(src[1],src[3],zero4,b)
                result *= iseven(count_ones(mask)) ? y : inv(y)
            end
            @test abs(log(result)/q^3-im*prod(c)) < big"1e-21"
        end
        # Before correction a quadratic phase can imitate binding.
        f(t) = (2+cis(q*t))/3
        shift = angle(f(2)*f(-1)^2/(f(-2)*f(1)^2))/(12q^3)
        @test abs(shift+1//81)<big"1e-24"
    end
end

@testset "One real response on two inputs" begin
    Q = Rational{BigInt}
    for x in Q[-3,1//2], y in Q[1,2//3], a in Q[-1,0,2//3], b in Q[1//7,2]
        f(s,t) = a*s+b*t
        @test f(x,y)+im*f(y,-x)==(a-im*b)*(x+im*y)
    end
    # Coefficients of a four-linear form in the real components.
    A = Q[1 2; 3 0; -2 1; 0 1]
    g = prod(A[:,1]-im*A[:,2])
    for index in Iterators.product(ntuple(_->1:2,4)...)
        q = zero(Complex{Q})
        for c in Iterators.product(ntuple(_->1:2,4)...)
            term(j) = c[j]==1 ? A[j,index[j]] :
                      (index[j]==1 ? -A[j,2] : A[j,1])
            q += im^count(==(2),c)*prod(term,1:4)
        end
        @test q/g==im^count(==(2),index)
    end

    # Only the all-real selector and the selector with the first two
    # imaginary have nonzero fourths. Their reconstruction signs oppose.
    for R in Q[19,1000,70001]
        eps = R^(-4)
        mismatch = eps*R^2
        coefficient(d) = im*((1+d)-1)/R^2
        @test iszero(coefficient(Q(0)))
        @test coefficient(mismatch)/eps == im
        @test coefficient(mismatch/R)/eps == im/R
    end
end

@testset "All inverse corrections from the same sixteen combinations" begin
    Q = Rational{BigInt}
    C = Complex{Q}
    bit(n,j) = isodd(n >> (j-1))
    masks = 0:15
    eta = Q[1//7,1//3,1//2,2//3]
    signs(n,j) = bit(n,j) ? -1 : 1
    chi(n,k) = (-1)^count_ones(n & k)
    mon(z,k) = prod(bit(k,j) ? z[j] : one(z[j]) for j=1:4)
    # The measured real-selector fourths can themselves be complex.
    raw = [C(3n-5,2-n) for n in masks]
    T = [sum(raw[n+1]*im^count_ones(n)*chi(n,k) for n in masks) for k in masks]
    F(z) = sum(T[k+1]*mon(z,k) for k in masks)
    z = C[1//10,im*(1//5),-1//3,-im*(1//2)]
    @test F(z)==sum(raw[n+1]*prod(bit(n,j) ? im*(1-z[j]) : 1+z[j] for j=1:4)
                     for n in masks)
    vertices = [eta.*[signs(n,j) for j=1:4] for n in masks]
    changes = F.(vertices) .- T[1]
    for k=1:15
        @test sum(chi(n,k)*changes[n+1] for n in masks)/16==T[k+1]*mon(eta,k)
    end
    m2 = maximum(abs2(T[k+1]*mon(eta,k)) for k=1:15)
    @test m2 <= maximum(abs2,changes) <= 225m2
    @test abs2(F(z)-T[1]) <= 225m2
    for active in (1:1,1:15)
        vals = [sum(mon(v,k)/mon(eta,k) for k in active) for v in vertices]
        @test maximum(abs,vals)==length(active)
    end
end
~~~

</details>

## Two coherent arms and the phase error test in Appendix AF

Save as `reversed_fourth.jl` and run `julia --startup-file=no --threads=1 -O1 --check-bounds=yes reversed_fourth.jl` with Julia 1.12.3. Research R3063 at `d3f1b0410d289cd39e8681038097910fc93ef0ac` gives the same 11,427 checks. The function takes the measured ratio of the off-diagonal entry to the reference diagonal, with the test arm in the row. This normalization is separate for each comparison. Most assertions verify exactly which control coherences are insensitive to the parity bias. The 256-bit examples use a signal and error probability of 2⁻⁶⁷. They check the formula with known synthetic data. They supply no measurement of actual apparatus errors.

~~~julia
using Test

# y returns the measured ket/reference ratio for a pair of arms.
# Codes 0,1,2 mean off, real, imaginary. The first code carries the sign.
function reversed_fourth(y)
    total = zero(y((1,0,0,0)))
    for c in Iterators.product(ntuple(_->1:2,4)...)
        p = one(total)
        for mask in 0:7
            tail = ntuple(j->isodd(mask >> (j-1)) ? c[j+1] : 0, 3)
            a, b = y((c[1],tail...)), y((-c[1],tail...))
            (iszero(a) || iszero(b)) && throw(ArgumentError("zero fringe"))
            p *= isodd(count_ones(mask)) ? a/b : b/a
        end
        total += im^count(==(2),c) * log(p)/2
    end
    total
end

@testset "Sign reversal and correlated phase errors" begin
    settings = vec(collect(Iterators.product((-2,-1,1,2),0:2,0:2,0:2)))
    @test length(unique(settings)) == 108
    for p in Iterators.product(ntuple(_->0:4,4)...)
        sum(p) <= 4 || continue
        answer = sum(x[1]*(-1)^count(iszero,x) * prod(x.^p)
                     for x in Iterators.product((-1,1),0:1,0:1,0:1))
        @test answer == 2*Int(all(==(1),p))
    end
    # Exact average of diagonal unitaries with tan(alpha) = 3/4.
    signs = vec(collect(Iterators.product(ntuple(_->(-1,1),4)...)))
    tag(a) = ntuple(j->abs(a[j])==1 ? sign(a[j]) : 0,4)
    unit(k) = iszero(k) ? 1+0im : (4+3im*k)//5
    function row(a)
        t = tag(a)
        [prod(unit(t[j]*s[j]) for j in 1:4) for s in signs]
    end
    ref = (0,0,0,0)
    rows = Dict(a=>row(a) for a in [ref; settings])
    lam = 1//7
    weight = [lam*prod(s)//16 for s in signs]
    @test sum(weight)==0 && all(w->1//16+w>0,weight)
    for (a,v) in rows, (b,w) in rows
        any(tag(a).==tag(b)) || continue
        @test sum(weight .* v .* conj.(w)) == 0
    end
    prob = 1//(big(2)^67)
    meanrow(a) = sum((1//16 .+ weight) .* rows[a])
    noise(a) = 1-prob + prob*meanrow(a)
    bias = prob*lam*(3//5)^4 / (1-prob+prob*(4//5)^4)
    for a in settings
        t = tag(a)
        @test meanrow(a) == (4//5)^count(!iszero,t)*(1+lam*(3//4)^4*prod(t))
    end
    # The first contrast compares opposite phases. Each other one
    # compares an active phase with the off setting.
    var1 = 1-(1-prob+prob*(7//25))^2
    var2 = 1-(1-prob+prob*(4//5))^2
    @test prob < var1 < 2prob
    @test prob/3 < var2 < prob/2
    @test lam*(3//5)^4 < bias/prob < 2lam*(3//5)^4
    for r in 0:1, s in 0:1
        f(i,j) = noise((i,j,r,s))
        det = f(1,1)*f(-1,0)-f(1,0)*f(-1,1)
        @test abs2(det) <= 4var1*var2
    end
    setprecision(BigFloat,256) do
        d = big(2.0)^(-67)
        b = (2+im, -1+2im, 1-3im, 3+im)
        function signal(a)
            v = prod(a[j]==0 ? 0 : sign(a[j])*(abs(a[j])==1 ?
                     real(b[j]) : imag(b[j])) for j in 1:4)
            u = sum(j*a[j] for j in 1:4)
            exp(17im*BigFloat(u)^3 + d*v)
        end
        # Arbitrary common gain, then a polarity-dependent three-slot gain.
        gain(a) = (2+im*sum(abs,a)^3)*(3+im*(a[1]+a[2]*a[4]))
        @test abs(reversed_fourth(a->signal(a)*gain(a))/d - prod(b)) < big"1e-39"
        @test abs(reversed_fourth(a->signal(a)*noise(a)) -
                  atanh(BigFloat(bias)) - d*prod(b)) < big"1e-57"
    end
    @test_throws ArgumentError reversed_fourth(a->a[1]<0 ? 0im : 1im)
end
~~~

## Interference between late readings in Appendix AF

Page 205 compares two outputs with different late phases at one fixed source. Divide the overlap by the two overlaps through the reference. At every mesh this cancels any individual phase convention. For labels A and iA, in this order, the remaining phase tends to N(A,A)/4 modulo 2π.

<details>
<summary>Replay the two common exit calculations (583 checks)</summary>

Save as `late_interference.jl` and run `julia --startup-file=no --threads=1 -O1 --check-bounds=yes late_interference.jl` using Julia 1.12.3 with the standard libraries. The first 57 checks appeared in R3110. The complete file with 526 further checks is at research R3114, `94b0d1b09a4b25727d6466dba4e8339956ef1392`.

The example has a ket kernel exp(−(x²+y²)/8 − ixy/4 + ip(r−x)). The two histories share the coordinate r. Insert exp(i Re X(A)) with X(A) = conj(A)(p−ir/2). For A = a+ic Fourier inversion sets x = r+a. Integrating y then leaves exp(−(r+a)²/4 − icr/2) up to a common scalar. Its overlap gives the formula on page 205 with N(A,D) = conj(A)D after fixing the phase against the reference. The program solves the full Hessian instead, allowing an extra source common to both arms. All calculations are exact. The example tests the sign, the two factors of one half and the use of a singular real part. It cannot test uniform estimates on the spin sum.

The second calculation tests the additional hypothesis on pages 211–212. In the first example the two histories share only r. Their profile difference fails the estimate on page 211, and the incident contribution from the conjugate mark vanishes. Next use two Fourier constraints so that both histories share x = r and y = s. The ten-variable inverse gives the extra conjugate term and the normalized modulus for all 256 choices tested. For an incident setting alone, compare the squared difference divided by four in the exponent with the late result, where the divisor is eight. The 2,217 checks in `band_phase.jl` above apply to the calibration after verifying the four directions on each copy.

~~~julia
using LinearAlgebra, Test

@testset "Late phase and the common exit" begin
    # Real profiles x+,y+,x-,y- and momenta p+,p- share one exit r.
    T = Complex{Rational{BigInt}}
    E = Matrix{T}(I,7,7)
    B = E[1:4,:] / 2
    S = E[[3,4,1,2,6,5,7],:]
    H = transpose(B)*B
    for (x,y,p,s) in ((1,2,5,1),(3,4,6,-1))
        H[x,y] = H[y,x] = s*im//4
        H[x,p] = H[p,x] = s*im
        H[p,7] = H[7,p] = -s*im
    end
    G = inv(H)
    K = B*G
    U = 2*K*transpose(B)-I
    @test S*G*S == conj(G)
    @test K'*K == real(G)
    @test U'*U == I
    @test K == U*conj(K)
    m = E[:,5]-im*E[:,7]/2
    n = (im*E[:,1]-E[:,2])/2
    @test 2*K*m == [-im,-1,0,0]
    @test 2*K*n == [im,-1,im,-1]
    @test 2*K*conj(m) == [0,0,im,-1]
    @test (G*m)[[3,4,6,7]] == zeros(4)
    # This example has the late and incident trials but fails profile matching.
    @test G[1:2,1:4] != G[3:4,1:4]
    @test (G*conj(n))[1:4] != (G*S*conj(n))[1:4]
    @test transpose(conj(n))*G*S*n == 0
    @test transpose(real(n))*G*S*real(n) == 1//4
    # Compare the full Gaussian to the reduced one-variable overlap.
    t(a) = real(conj(a)*m)
    source = E[:,5]+3*E[:,7]
    function exponent(a,d)
        j = source+t(d)-S*(source+t(a))
        -transpose(j)*G*j/2
    end
    for a in T[0,1,im,2-im], d in T[0,1,im,1+2im]
        z = exponent(a,d)-exponent(a,0)-exponent(0,d)+exponent(0,0)
        @test z == conj(a)*d/4
        @test real(exponent(a,d)) == -abs2(a-d)/8
        @test dot(t(a),real(G)*t(d)) == real(conj(a)*d)/4
    end
    @test exponent(1,im)-exponent(1,0)-exponent(0,im)+exponent(0,0) == im//4
end

@testset "The two incoming quadratures at a shared exit" begin
    # x+,y+,x-,y-, two Fourier variables per history, shared r and s.
    T = Complex{Rational{BigInt}}
    E = Matrix{T}(I,10,10)
    S = E[[3,4,1,2,7,8,5,6,9,10],:]
    H = E[:,1:4]*E[1:4,:]/4
    for (j,p,r,s) in ((1,5,9,1),(2,6,10,1),(3,7,9,-1),(4,8,10,-1))
        H[j,p] = H[p,j] = s*im
        H[p,r] = H[r,p] = -s*im
    end
    G = inv(H)
    n = (im*E[:,1]-E[:,2])/2
    m = E[:,5]-im*E[:,6]-im*(E[:,9]-im*E[:,10])/4
    @test S*G*S == conj(G)
    @test G[1:2,1:4] == G[3:4,1:4]
    @test (G*m)[[3,4,7,8,9,10]] == zeros(6)
    @test (G*m)[1:4] == [-im,-1,0,0]
    @test (G*conj(m))[1:4] == [0,0,im,-1]
    @test (G*n)[1:4] == [im,-1,im,-1]
    for j in (n,conj(n))
        @test (G*j)[1:4] == (G*S*j)[1:4]
        @test (G*j)[1:4] == 2*j[1:4] + 2*(S*j)[1:4]
    end
    phase(a,c) = real(a*n+conj(c)*m)
    marks = T[0,1,im,2-im]
    for a in marks, b in marks, c in marks, d in marks
        cross = transpose(phase(b,d))*G*S*phase(a,c)
        @test 4*cross == conj(a+c)*(b+d) + conj(b)*a
        diff = phase(b,d)-S*phase(a,c)
        @test 4*real(transpose(diff)*G*diff) == abs2(a+c-b-d)+abs2(a-b)
    end
end
~~~

</details>

## Three wave orders from fixed real phases in Appendices AF.1 and AF.4

Save as `phase_fourth.jl` and run `julia --startup-file=no --threads=1 -O1 --check-bounds=yes phase_fourth.jl` with Julia 1.12.3. Research R3061 at `d42a13f0f07583dd37129d38430a6a679c433bb7` gives the original 77 checks. The additional 283 checks for AF.4 include three curvature labels and three source settings in one coherent-state Gram matrix, a branch alias and the error powers. Supply complex ket-row entries divided by the known control amplitudes. The 81 entries may share an arbitrary nonzero complex multiplier. The four winding tests use 256-bit arithmetic, with signals much larger than those in the spin limit. For actual data the absolute input and arithmetic errors must be controlled against the target signal. The repeated-label example shows why the formula only estimates the derivative asymptotically.

A further 96 checks cover the three-copy construction on page 209. Use `three_returns(:A)` and `three_returns(:B)` to get the three real multipliers of the source phase and of the wave phase, respectively. Apply them to the entire phases at fixed source trajectories and fixed windows. Within an arm use the same wave label on all three copies and include the simultaneous negative of every nonzero choice. Trace by summing over that **one shared label**. If the wave signs are averaged independently, even the leading source coherence can change.

For each arm let `T(arm,u,v)` return the reduced matrix entry on ket v and bra u after dividing by their known amplitude product, using 0 for the all-off source. Then `traced_source(T,u,v)` estimates the original empty-normalized source overlap. This quotient need not define a state. For the physical Bell test use arm A with the four equal amplitudes and the source phase multiplied by 3/√11 before applying the arm factors. Normalize the resulting block by its own trace.

For the readings with the register retained use arm A and multiply the outputs of `phase_covariance`, `phase_driven` and `phase_fourth` by 2/3, 1 and 8/9 respectively. Keep (3/2)s² times the largest squared shell norm below π/2. The two numerical tests use a positive Gaussian probe block and a coherent-state Gram family, respectively. The latter includes source phases that wind and a trace error of quadratic order. These controls test the algebra under conditional independence, with no physical success or precision guarantee.

The next 58 checks concern the four returns on page 210. Use `balanced_four(BigFloat)` for the source factors t and wave factors l. Give all four copies one common setting, including the overall sign, and keep the order 1, 2, 3, 4 if they act on a shared Weyl memory. The functions assume exact command relationships. At finite precision check the sum of the actual commands and the phase left by their ordered product. Unbounded common noise need not tolerate even a small residual.

After tracing out the wave settings take each source entry divided by its known amplitude product and normalize by the corresponding zero-source entry. Pass these values and the integer exponents of the chosen contrast to `source_contrast(values,weights)`. It returns the principal log divided by six. Use only contrasts that cancel the constant and linear terms and stay inside the principal branch. For the mass cubic use strengths (2z, −z, −2z, z) and weights (1, 2, −1, −2). Divide its imaginary part by 12z³Tδ★. For the delay divide the result by Nδ★ with N = 6 or 720 as in Theorem E. For the mass quadratic keep z small enough at the fixed cutoffs to avoid winding even after multiplication by six. For the Bell state multiply the probe strengths by 1/√6 before applying t and normalize the block by its trace.

With the register retained, divide the outputs for wave orders two, three and four by the entries of `balanced_four(BigFloat).waves` before scaling. In the test with additional Gaussian noise the covariance changes from 2 to 4 while the other two connected derivatives are unchanged. The Bell test computes the expectation from matrix entries. It shows why the protected phase alone cannot certify a violation. These are finite controls for the specified noise models.

The final 38 checks use a separate block with sources off. Use the three rows of `W` below as copy strengths. Keep all cross entries between the 3n labels (pattern first, then curvature test) and their common off state. Fill `C[i,j]` with `phase_covariance(entry,i,j,s)`. The same four copies and the same linear noise map must serve the entire block. Apply `quiet_variance(C,x)` to each real unit vector and each pairwise sum. Subtract the two diagonal values from the sum reading and halve the result for the real cross term. Read the imaginary part directly within one pattern. The function uses the standard library's smallest symmetric eigenvalue for the Float64 example. For other precisions supply a compatible solver with `lowest=`. Resolve small contrasts before rounding.

This estimates the clean covariance only if each tested direction has a null noise direction among the three patterns. Supply evidence for this separately. Otherwise the smallest eigenvalue gives an upper bound on the clean variance up to errors. The last example shows why the observed contrasts cannot establish this condition.

For the joint experiment use `entry(bra,ket)` for one fixed pair of source settings. Read the ket row and bra column, dividing by the ket amplitude times the conjugate bra amplitude. Label a real curvature phase by a positive integer. The all-off label is `(0,0,0,0)`. Use `phase_covariance(entry,i,j,s)`, `phase_driven(entry,i,s)` and `phase_fourth(label -> entry((0,0,0,0),label))` for the unscaled derivatives. Use the common real strength s of AF.4 for the added labels. The third derivative uses a bra reading. Multiply it by √J/h and the fourth by J/h². Keep the same normalization for the entire matrix. The finite model tests signs and logarithm branches. It does not test the uniform spin estimates.

~~~julia
using Test

# Principal log only after the alternating product. The sign depends
# on the number of absent slots, including for odd orders.
function mixed_log(z, n)
    product = one(z(0))
    for mask in 0:((1 << n)-1)
        value = z(mask)
        iszero(value) && throw(ArgumentError("zero return"))
        product *= iseven(n-count_ones(mask)) ? value : inv(value)
    end
    log(product)
end

# z maps a four-tuple of settings (0 off, 1 real, 2 imaginary)
# to the corresponding return with known control coefficients removed.
function phase_fourth(z)
    total = zero(z((0,0,0,0)))
    for c in Iterators.product(ntuple(_->1:2, 4)...)
        value = mixed_log(4) do mask
            z(ntuple(j->isodd(mask >> (j-1)) ? c[j] : 0, 4))
        end
        total += im^count(==(2),c) * value
    end
    total
end

@testset "Four real phases at fixed strength" begin
    settings = collect(Iterators.product(ntuple(_->0:2, 4)...))
    @test length(unique(settings)) == 81
    for p in Iterators.product(ntuple(_->0:4,4)...)
        sum(p) <= 4 || continue
        answer = sum((-1)^count(iszero,x) * prod(x.^p)
                     for x in Iterators.product(ntuple(_->0:1,4)...))
        @test answer == Int(all(==(1),p))
    end
    # An example with many windings and a common complex scalar.
    # This uses a much larger signal than the asymptotic spin experiment.
    setprecision(BigFloat, 256) do
        for k in 1:4
            delta = big(2.0)^(-20k)
            b = (2+im, -1+2im, 1-3im, 3+im)
            table = Dict{NTuple{4,Int},Complex{BigFloat}}()
            for a in settings
                u = sum((j+k)*a[j] for j in 1:4)
                w = prod(a[j]==1 ? real(b[j]) : a[j]==2 ? imag(b[j]) : 0 for j in 1:4)
                exponent = im*BigFloat(21)*u^3 - BigFloat(u)/1000 + delta*w
                table[a] = (big(2)+im)*exp(exponent)
            end
            @test abs(phase_fourth(a->table[a])/delta - prod(b)) < big"1e-39"
        end
    end
    @test_throws ArgumentError phase_fourth(a->all(iszero,a) ? 0im : 1im)
    # A term with a repeated label survives beyond degree four.
    @test sum((-1)^count(iszero,x)*x[1]^2*prod(x[2:end])
              for x in Iterators.product(ntuple(_->0:1,4)...)) == 1
end

# entry(bra,ket) returns the ket row and bra column with known amplitudes
# divided out. Curvature labels are positive integers, off is the zero tuple.
function phase_covariance(entry, i, j, strength)
    off = (0,0,0,0)
    value = mixed_log(2) do mask
        entry(isodd(mask) ? i : off, isodd(mask>>1) ? j : off)
    end
    value / strength^2
end

function phase_driven(entry, i, strength)
    off = (0,0,0,0)
    total = zero(entry(off,off))
    for a in 1:2, b in 1:2
        value = mixed_log(3) do mask
            ket = (isodd(mask) ? a : 0, isodd(mask>>1) ? b : 0, 0, 0)
            entry(isodd(mask>>2) ? i : off, ket)
        end
        total += im^(a+b-2) * value
    end
    -im * total / strength
end

@testset "Curvature and scattering in one control matrix" begin
    for n in (2,3)
        for p in Iterators.product(ntuple(_->0:n,n)...)
            sum(p) <= n || continue
            diff = sum((-1)^count(iszero,x) * prod(x.^p)
                       for x in Iterators.product(ntuple(_->0:1,n)...))
            @test diff == Int(all(==(1),p))
        end
    end
    setprecision(BigFloat, 256) do
        # Normalized one-mode coherent states with large label phases.
        zs = Complex{BigFloat}[1+im, -1+2im, 1-2im]
        strength = big"0.25"
        off = (0,0,0,0)
        waves = vec(collect(Iterators.product(ntuple(_->0:2,4)...)))
        labels = Any[waves; collect(eachindex(zs))]
        @test length(unique(labels)) == 81+length(zs)
        parts = ((0,1,2),(0,3,-1),(0,-1,1),(0,2,3))
        target = prod(p[2]+im*p[3] for p in parts)
        for delta in (big"0.001",BigFloat(2)^(-55))
            function field(v,label)
                x = Complex{BigFloat}(v+im*(v-1))/5
                if label isa Int
                    return x+strength*zs[label], BigFloat(73*v+121*label)
                end
                t = ntuple(j->parts[j][label[j]+1],4)
                y = x+(t[1]+im*t[2])/9+delta*t[1]*t[2]
                y, 39*v+BigFloat(137)*sum(t)^2+delta^2*prod(t)
            end
            function gram(u,i,v,j)
                a, pa = field(u,i)
                b, pb = field(v,j)
                exp(conj(a)*b-(abs2(a)+abs2(b))/2+im*(pb-pa))
            end
            amp(v,i) = complex(BigFloat(v+3),BigFloat(i isa Int ? -i : 2+sum(i)))
            sources = -1:1
            norm2 = sum(abs2(amp(v,i)) for v in sources, i in labels)
            for u in sources, v in sources
                rho(i,j) = conj(amp(u,i))*amp(v,j)*gram(u,i,v,j)/norm2
                entry(i,j) = rho(i,j)/(conj(amp(u,i))*amp(v,j))
                @test abs(entry(off,off)*norm2-gram(u,off,v,off)) < big"1e-60"
                @test abs(phase_fourth(j->entry(off,j))/delta^2-im*target) < big"1e-36"
                for i in eachindex(zs)
                    pred = -im*conj(zs[i])*(1+2im)*(3-im)
                    @test abs(phase_driven(entry,i,strength)/delta-pred) < big"1e-49"
                    for j in eachindex(zs)
                        est = phase_covariance(entry,i,j,strength)
                        @test abs(est-conj(zs[i])*zs[j]) < big"1e-60"
                    end
                end
            end
        end
        # If the imaginary cross term leaves the principal branch,
        # multiplication alone cannot recover its winding number.
        function aliased(i,j)
            a = i==1 ? BigFloat(1) : BigFloat(0)
            b = j==2 ? 4im*BigFloat(1) : 0im*BigFloat(1)
            exp(conj(a)*b-(abs2(a)+abs2(b))/2)
        end
        @test abs(imag(phase_covariance(aliased,1,2,1)) - (4-2*big(pi))) < big"1e-60"
    end
    a = 2000
    @test 2*(a-280) - a - 14//3 > 1435
    @test 3*(a-280) - 2a - 28//3 > 1150
    @test 2*(19+4) < 47
end

# The three outputs in an arm are independent conditional on the SAME
# source and wave labels. Use the common physical controls before tracing.
function three_returns(arm)
    arm === :A && return ((1//3,-1//3,1),(-1//2,1,1//2))
    arm === :B && return ((1//3,-1//3,0),( 1//2,1//2,1))
    throw(ArgumentError("unknown arm"))
end

# T(arm,u,v) is the measured ket-row, bra-column entry after division
# by the known ket and conjugate bra amplitudes. No logarithms.
function traced_source(T,u,v)
    a,b = T(:A,0,0),T(:B,u,v)
    (iszero(a) || iszero(b)) && throw(ArgumentError("zero denominator"))
    (T(:A,u,v)/a)*(T(:B,0,0)/b)
end

@testset "Mixed terms and the probe block" begin
    for arm in (:A,:B)
        t,l=three_returns(arm)
        @test all(!iszero,l)
        for j in 1:2, k in 1:(3-j)
            mixed=sum(t.^j .* l.^k)
            @test j==2 || iszero(mixed)
            @test mixed+sum(t.^j .* (-1 .* l).^k)==0
        end
    end
    t,l=three_returns(:A)
    @test sum(t.^2 .* l)==5//9
    @test sum(t.^2)*9//11==1
    @test map(k->sum(l.^k),(2,3,4))==(3//2,1,9//8)
    @test_throws ArgumentError three_returns(:C)
    @test_throws ArgumentError traced_source((args...)->0,1,1)
    # Averaging wave signs independently in the copies fails already
    # for a unit scalar return exp(i * source * wave).
    independent(arm)=prod(cos.(Float64.(prodrows(arm))))
    function prodrows(arm)
        u,w=three_returns(arm)
        u .* w
    end
    @test independent(:A)/independent(:B) ≈ cos(1/3)*cos(1/2)/cos(1/6)
    @test independent(:A)/independent(:B)<0.9
    # A surviving odd term enters linearly before pairing.
    for d in (1e-3,1e-5)
        odd=prod(cis.(Float64.(d .* t.^2 .* l)))
        @test abs(odd-1)>d/2
        @test abs(real(odd)-1)<d^2
    end
    # Actual reduced two-probe entries from a Gaussian dephasing law.
    signs=vec(collect(Iterators.product((-1,1),(-1,1))))
    expo(u,v)=im*pi/4*(prod(v)-prod(u))-
              (pi/36*(u[1]-v[1])^2+pi/900*(u[2]-v[2])^2)/2
    for u in signs, v in signs
        expected=exp(expo(u,v))/4
        branch(b)=prod(exp((9/11)*t[k]^2*expo(u,v)+
                            8im*b*l[k]*t[k]*(sum(v)-sum(u))) for k in 1:3)
        @test (branch(1)+branch(-1))/8 ≈ expected
    end
end

@testset "One common wave label, three conditional returns" begin
    setprecision(BigFloat,256) do
        off=(0,0,0,0)
        zs=Complex{BigFloat}[1+im, -1+2im]
        strength=big"0.125"
        waves=vec(collect(Iterators.product(ntuple(_->0:2,4)...)))
        labels=Any[waves;collect(eachindex(zs))]
        paired=[(label,sgn) for label in labels for sgn in (-1,1)
                if label!=off || sgn==1]
        @test length(paired)==161+2length(zs)
        parts=((0,1,2),(0,3,-1),(0,-1,1),(0,2,3))
        target=prod(p[2]+im*p[3] for p in parts)
        for delta in (big"1e-6",big"1e-14")
            # Exact positive Gram family. The log has quadratic, cubic
            # and quartic terms with winding and unequal diagonal weights.
            function field(v,b,label)
                x=BigFloat(v)
                r=BigFloat(b)
                y=(1+im)*x/7
                if label isa Int
                    z=r*strength*zs[label]
                    return y+z, 41x^2+delta*x^3+91r*x, -r^2/20
                end
                f=ntuple(k->r*parts[k][label[k]+1],4)
                w=sum(f)
                y+=(f[1]+im*f[2])/9+delta*f[1]*f[2]
                phase=41x^2+delta*x^3+67x*w+137w^2+
                      delta*(x^2*w+x*w^2)+delta^2*prod(f)
                y,phase,-w^2/100
            end
            function gram(u,i,a,v,j,b)
                q,p,g=field(u,a,i)
                r,s,h=field(v,b,j)
                exp(conj(q)*r-(abs2(q)+abs2(r))/2+im*(s-p)+g+h)
            end
            function joint(arm,u,i,v,j,sgn=1)
                t,l=three_returns(arm)
                prod(gram(t[k]*u,i,sgn*l[k],t[k]*v,j,sgn*l[k]) for k in 1:3)
            end
            function traced(arm,u,v)
                sum(joint(arm,u,b,v,b,sgn) for (b,sgn) in paired)/length(paired)
            end
            # Arbitrary fixed normalization of each arm cancels.
            T(arm,u,v)=traced(arm,u,v)/(arm===:A ? 7 : 23)
            for (u,v) in ((0,1),(1,-2),(-1,0))
                exact=gram(u,off,0,v,off,0)
                recovered=traced_source(T,u,v)
                @test abs(recovered/exact-1)<1000delta^2
                @test abs(recovered/exact-1)>delta^2/100
                entry(i,j)=joint(:A,u,i,v,j)
                fourth=phase_fourth(j->entry(off,j))
                @test abs(8fourth/(9delta^2)-im*target)<big"1e-38"
                for i in eachindex(zs)
                    d=phase_driven(entry,i,strength)
                    @test abs(d/delta+im*conj(zs[i])*(1+2im)*(3-im))<big"1e-45"
                    for j in eachindex(zs)
                        c=phase_covariance(entry,i,j,strength)
                        @test abs(2c/3-conj(zs[i])*zs[j])<big"1e-52"
                    end
                end
            end
        end
    end
end

# One shared control for four returns. Command the register in this order.
function balanced_four(::Type{T}=Float64) where T<:AbstractFloat
    t=T[2,-1,0,-1]
    l=T[-1,-1,3,-1]/sqrt(T(12))
    (;t,l,mass=sum(t.^3),waves=ntuple(k->sum(l.^(k+1)),3))
end

# The powers in the product are integers. Form it before taking any log.
function source_contrast(values,weights)
    axes(values)==axes(weights) || throw(DimensionMismatch())
    all(isinteger,weights) && all(!iszero,values) || throw(ArgumentError("bad contrast"))
    log(prod(v^Int(w) for (v,w) in zip(values,weights)))/6
end

@testset "Zero total command and the Weyl phase" begin
    t=[2,-1,0,-1]
    l=[-1,-1,3,-1]
    @test sum(t)==sum(l)==0
    @test sum(t.^2)==sum(t.^3)==6
    @test sum(t.*l)==sum(t.*l.^2)==0
    @test sum(t.^2 .*l)==-6
    @test (sum(l.^2),sum(l.^3),sum(l.^4))==(12,24,84)
    # Iterate the group law, with the second coordinate in units 1/sqrt(12).
    function accumulated(order)
        x=y=a=0
        for i in order
            a+=x*l[i]-y*t[i]
            x+=t[i]
            y+=l[i]
        end
        (x,y,a)
    end
    @test accumulated([1,2,3,4])==(0,0,0)
    @test accumulated([1,2,4,3])==(0,0,-6)
    @test abs(cos(3/sqrt(12)))<0.7
    @test_throws ArgumentError source_contrast([0im],[1])
    @test_throws DimensionMismatch source_contrast([1im],[1,2])
    # The same factor six must act on the radiative and binding terms.
    sep=[(j,0,1) for j in 1:3]
    append!(sep,[(0,j,-1) for j in 1:3])
    push!(sep,(0,0,0))
    matched=[(n^2,n^2,n^3) for n in 0:6]
    for (rows,w,r2,N) in ((sep,[3,-3,1,3,-3,1,-2],3,6),
                           (matched,[(-1)^n*binomial(6,n) for n in 0:6],1,720))
        # sep uses r/sqrt(3) as its last column.
        for a in 0:3, b in 0:3, c in 0:2
            a+b+c<=2 || (a+b==3 && c==0) || continue
            m=sum(w[i]*x^a*y^b*z^c for (i,(x,y,z)) in enumerate(rows))
            if c==2
                @test r2*m*sum(t.^2)==6N
            elseif a+b==3
                @test m*sum(t.^3)==(rows===matched || a*b==0 ? 6N : 0)
            else
                @test m==0
            end
        end
    end
end

@testset "A traced cubic with winding and an unobservable common phase" begin
    setprecision(BigFloat,256) do
        t,l,factor,waves=balanced_four(BigFloat)
        @test factor==6
        @test waves[1]≈1 && waves[2]≈1/sqrt(big"3.0") && waves[3]≈7//12
        @test iszero(sum(t))
        # Any function of the total commands is fixed, even at large gain.
        @test abs(cis(big"1e12"*(sum(t)+sum(l)))-1)<big"1e-60"
        for d in (big"1e-7",big"1e-20")
            function entry(x)
                function branch(b)
                    # A scalar ket with an even wave norm. Residual
                    # Gaussian phase noise is on the source difference.
                    prod(exp(im*(71s^2+d*s^3+29s*w+d*(s^2*w+s*w^2))-w^2/10)
                         for (s,w) in zip(t*x,l*b))
                end
                sum(branch(b) for b in (-1,0,1))/3*exp(-big"0.03"*x^2)
            end
            odd=source_contrast(entry.([2,-1,-2,1]),[1,2,-1,-2])
            @test abs(odd-12im*d)<500d^2
            @test abs(entry(1)/entry(0)/cis(6*(71+d))-1)>big"0.01"
            @test abs(abs(entry(1)/entry(0))*exp(big"0.03")-1)<10d^2
        end
    end
end

@testset "Cross-copy Gaussian error and its limitation" begin
    setprecision(BigFloat,256) do
        t,l,factor,waves=balanced_four(BigFloat)
        s=big"0.25"
        d=big"1e-14"
        off=(0,0,0,0)
        # A real scalar latent variable creates arbitrary correlations.
        # Use a coherent-state Gram matrix with two different source
        # settings and a real linear random phase on the labels.
        phase(i)=i isa Int ? s*i : sum(j*i[j] for j in 1:4)/big"12.0"
        function mode(label,r)
            if label isa Int
                return im*s*r*label, zero(r)
            end
            d*r^2*label[1]*label[2], d^2*r^4*prod(label)
        end
        function ideal(i,j)
            prod(l) do r
                a,p=mode(i,r)
                b,q=mode(j,r)
                exp(conj(a)*b-(abs2(a)+abs2(b))/2+im*(q-p))
            end
        end
        readout(i,j)=ideal(i,j)*exp(-(big"0.3"+phase(j)-phase(i))^2/2)
        @test abs(phase_covariance(ideal,1,2,s)-2)<big"1e-60"
        @test abs(phase_covariance(readout,1,2,s)-4)<big"1e-60"
        @test abs(phase_driven(readout,1,s)/waves[2]+d*(1+2im)^2)<big"1e-56"
        @test abs(phase_fourth(b->readout(off,b))/waves[3]-im*d^2*(1+2im)^4)<big"1e-54"
        # A symmetric sign also has unit variance. Its fourth survives.
        z=big"0.17"
        D=mixed_log(mask->cos(count_ones(mask)*z),4)
        @test abs(D)>z^4
    end
end

@testset "Bell value of the reduced block" begin
    t,l,C,waves=balanced_four()
    signs=vec(collect(Iterators.product((-1,1),(-1,1))))
    V=(pi/36,pi/900)
    Z(a,b)=a==b ? a : 0
    Y(a,b)=a==b ? 0im : -im*a
    function bell(g)
        function term(u,v)
            r=im*(pi/4)*(prod(v)-prod(u))-
              sum(V[j]*(u[j]-v[j])^2 for j in 1:2)/2
            w=sum(g[j]*(u[j]-v[j]) for j in 1:2)
            density=prod(exp(x^2*r/C) for x in t)*exp(-w^2/2)/4
            obs=-sqrt(2)*(Y(u[1],v[1])*Z(u[2],v[2])+Z(u[1],v[1])*Y(u[2],v[2]))
            density*obs
        end
        real(sum(term(u,v) for u in signs, v in signs))
    end
    for g in ((0,0),(0.1,0.3),(1,1))
        @test bell(g) ≈ sqrt(2)*sum(exp(-2*(V[j]+g[j]^2)) for j in 1:2)
    end
    @test bell((0,0))>2.55
    @test bell((1,1))<2
end

using LinearAlgebra

# C is the matrix of opposite-history log contrasts in pattern-major
# order. Work on the finite data, after resolving the log branches.
# Return a real variance along x, conditional on a null noise direction.
function quiet_variance(C::AbstractMatrix, x::AbstractVector; lowest=eigmin)
    n=length(x)
    n>0 && size(C)==(3n,3n) || throw(DimensionMismatch())
    isreal(x) || throw(ArgumentError("use a real test"))
    B=kron(Matrix{Int}(I,3,3),reshape(real.(x),n,1))
    H=real.(B'*C*B)
    lowest(Symmetric((H+H')/2))
end

@testset "Covariance from three balanced patterns" begin
    W=[1 1 -1 -1; 1 -1 1 -1; 1 -1 -1 1]/2
    @test W*W'==I && iszero(sum(W,dims=2))
    # For two real test labels, a coherent overlap gives a complex Gram.
    A=ComplexF64[1 0.25+0.5im; -0.5im 1+im]
    K=A'*A
    S=kron(Matrix{Int}(I,3,3),K)
    s=0.25
    function contrast(F)
        # F maps the individual commands, before restricting to W.
        function feature(k)
            if k isa Int
                a,i=fldmod1(k,2)
                return s*kron(W[a,:],A[:,i]),s*F*kron(W[a,:],Float64[i==1,i==2])
            end
            zeros(ComplexF64,8),zeros(size(F,1))
        end
        function entry(i,j)
            a,x=feature(i)
            b,y=feature(j)
            exp(dot(a,b)-(sum(abs2,a)+sum(abs2,b)+sum(abs2,x-y))/2)
        end
        [phase_covariance(entry,i,j,s) for i in 1:6,j in 1:6]
    end
    F=[1 0 3 -1 0 0 2 0; 0 2 0 2 1 0 0 -1]/3
    for f in (zeros(1,8),F[1:1,:],F)
        C=contrast(f)
        G=f*kron(W',Matrix{Int}(I,2,2))
        @test C≈S+G'*G
        @test imag.(C[1:2,1:2])≈imag.(K)
        q(x)=quiet_variance(C,x)
        @test (q([1,1])-q([1,0])-q([0,1]))/2 ≈ real(K[1,2]) atol=1e-13
        for x in ([1,0],[0,1],[1,1],[2,-1])
            truth=real(dot(x,K*x))
            @test q(x)≈truth
            H=C+1e-5*Diagonal([1,-1,0,0,1,-1])
            @test abs(quiet_variance(H,x)-truth)<=1.001e-5*sum(abs2,x)
        end
    end
    # Three real noise components on the first test can look exactly
    # like one extra clean quadrature on each copy.
    C=contrast(kron(W,[1.0 0.0]))
    @test C≈kron(Matrix{Int}(I,3,3),K+[1 0;0 0])
    @test quiet_variance(C,[1,0])≈real(K[1,1])+1
    @test_throws DimensionMismatch quiet_variance(C,[1])
    @test_throws ArgumentError quiet_variance(C,[1,im])
end
~~~

## Scattering with active probe and mass controls in Appendix AF

Save as `joint_return.jl` and run `julia --startup-file=no --threads=1 -O1 --check-bounds=yes joint_return.jl` with Julia 1.12.3. The first 203 exact checks accompany R3059 at `2445f5fa11f536135fb44005f1b7b15e4da3683d`. They compare log coefficients after a shift with a non-Gaussian variable present, exhibit a change at the next order, and test all sixteen subsets of the four marks in nine complex control entries. The meter trace uses the unused third levels. The final inequalities check both spin powers. The program tests algebra and scale arithmetic. The proof supplies the uniform estimates on the original histories.

The same file contains `JointMarks` with 67 further exact checks for page 204. It uses two source labels, three spin histories and two curvature readings. Compare the cumulants from the normalized matrix against the direct sum over history pairs. Check both incident tags with curvature on either history and allow a repeated curvature label on opposite histories. Summing the whole enlarged register gives the bilinear weight in the paper. Omitting the last level fails this test. The final inequalities check the smaller reference scale for both spin powers. They do not establish the signed exclusions or the success probability of a return.

~~~julia
using Test, LinearAlgebra

# Moments about a shifted unit Gaussian. z is an independent, non-Gaussian
# reading, uniform on {-1,1}. All operations are exact.
function log_terms(t, u)
    x = t + 2u
    m = BigInt[1, x]
    for n in 1:8
        push!(m, x*m[end] + n*m[end-1])
    end
    # Monomials (coefficient, Gaussian degree, z degree).
    p = [(2,3,0), (1,2,1), (t-u,2,0), (u,1,1), (t,0,2)]
    q = [(3,4,0), (1,2,2), (u,3,0), (t,1,2)]
    function avg(lists...)
        total = big(0)
        for terms in Iterators.product(lists...)
            isodd(sum(b[3] for b in terms)) && continue
            total += prod(b[1] for b in terms)*m[1+sum(b[2] for b in terms)]
        end
        total
    end
    a = avg(p)
    b = avg(q) + avg(p,p)//2
    c = avg(p,q) + avg(p,p,p)//6
    (a, b-a^2//2, c-a*b+a^3//3)
end

difference(f,n) = sum((-1)^(n-i)*binomial(n,i)*f(i) for i in 0:n)

@testset "Waves in individual control matrix entries" begin
    for u in -3:3, j in 1:2
        d = j+2
        @test difference(t->log_terms(t,u)[j],d+1) == 0
        @test difference(t->log_terms(t,u)[j],d) ==
              difference(t->log_terms(t,0)[j],d) != 0
    end
    @test difference(t->log_terms(t,1)[3]-log_terms(t,0)[3],4) != 0
    # The fourth cumulant of a random conditional mean can be nonzero.
    @test (1^4+(-1)^4)//2 - 3*((1^2+(-1)^2)//2)^2 == -2

    # Three interfering histories with two common output slots.
    N = 25
    H = Complex{Rational{BigInt}}[1 2im 3; 2 -1 1+im]
    phases = [1 1 1; im 1 -1; -1 im 1]
    X = [1 2 3im; -im 4 2; 7 7im -7; -7im 7 7im]
    x = X .* (1//N)
    @test all(abs2(x[i,j]) + (24//25)^2 == 1 for i in 3:4, j in 1:3)
    basis = collect(Iterators.product(0:1,0:1,0:2,0:2))
    # Keep exact Gaussian rationals also on the untouched component.
    code(i,h) = prod(i[n]==0 ? one(x[n,h]) : i[n]==1 ? x[n,h] :
                     oftype(x[n,h],24//25) for n in 1:4)*(1//2)
    wave(a,i) = H * [phases[a,h]*code(i,h) for h in 1:3]
    zero_tag = (0,0,0,0)
    for a in 1:3, b in 1:3
        den = dot(wave(b,zero_tag),wave(a,zero_tag))
        @test den != 0
        for i in Iterators.product(0:1,0:1,0:1,0:1)
            ket = H * [phases[a,h]*prod(X[n,h]^i[n] for n in 1:4) for h in 1:3]
            ref = H * phases[b,:]
            @test N^sum(i)*dot(wave(b,zero_tag),wave(a,i))/den ==
                  dot(ref,ket)*(1//1)/dot(ref,H*phases[a,:])
        end
        W(j,k) = prod(1+conj(x[n,j])*x[n,k]+(n>2 ? (24//25)^2 : 0)
                      for n in 1:4)*(1//4)
        @test sum(dot(wave(b,i),wave(a,i)) for i in basis) ==
              sum(dot(H[:,j],H[:,k])*conj(phases[b,j])*phases[a,k]*W(j,k)
                  for j in 1:3, k in 1:3)
    end
    for a in (900,2000)
        radius = a-280
        @test 20+3*85+radius-a < 0
        @test 26+2*85+radius-a < 0
        @test 3radius - 2a - 28//3 > 50
        @test 2radius - a - 14//3 > 330
        @test 168-2a < -a-24//5
    end
end

module JointMarks
using LinearAlgebra, Test
const Q = Rational{BigInt}
const C = Complex{Q}

# A curvature outcome shares the first spin meter with the third wave mark.
# Column labels of the three arrays below are histories.
const V = C[5im 5 -5; 10 -10 10; -10 -10 10]/39
const late = C[7,-7im,7im]/25
const tags = C[1+im 2-im -1; 3im -2 3]/8
const x = [tags; V[1:1,:]; transpose(late); V[2:3,:]]
const phases = C[1 1 1; 1 im -im]
const amp = C[1+im,-2im]
const H = C[1 2im -1; 1+im 2 3im; 1 0 2]
const N = 13
const ref = (0,0,0,0)
const labels = collect(Iterators.product(0:1,0:1,0:4,0:2))
function rotate(a,b)
    [I-a*a'/(1+b) a; -a' b]
end
function factor(j,L)
    p,q,r,s = L
    v = C[1; V[:,j]; 36//39]
    w = C[1,late[j],24//25]
    tags[1,j]^p * tags[2,j]^q * v[r+1] * w[s+1]/2
end
function ket(u,L)
    amp[u]*H*(phases[u,:].*[factor(j,L) for j in 1:3])
end
function label(A)
    r = 3 in A ? 1 : 5 in A ? 2 : 6 in A ? 3 : 0
    (Int(1 in A),Int(2 in A),r,Int(4 in A))
end

# Signed slot numbers distinguish ket and bra, including repeated tests.
function connected(S,moment)
    value = moment(S)
    for mask in 1:(1 << (length(S)-1))-1
        T = [s for (i,s) in enumerate(S[2:end]) if isodd(mask >> (i-1))]
        value -= connected(setdiff(S,T),moment)*moment(T)
    end
    value
end

@testset "Curvature in the scattering register" begin
    for j in 1:3
        U = rotate(V[:,j],36//39)
        @test U'*U == Matrix{C}(I,4,4)
        @test U[:,end] == [V[:,j];36//39]
    end
    # Construct actual density entries with a common normalization.
    columns = Dict((u,L)=>ket(u,L) for u in 1:2 for L in labels)
    norm2 = sum(real(dot(v,v)) for v in values(columns))
    rho(u,v,A,B) = dot(columns[(u,A)],columns[(v,B)])/norm2
    @test sum(rho(u,u,L,L) for u in 1:2 for L in labels)==1
    weight = H'*H
    for u in 1:2, v in 1:2
        raw(A) = sum(weight[j,k]*conj(phases[u,j])*phases[v,k]*
            prod((N*(s<0 ? conj(x[-s,j]) : x[s,k]) for s in A);init=one(C))
            for j in 1:3,k in 1:3)
        refpair = raw(Int[])
        observed(A) = N^length(A)*rho(u,v,label(-A),label(A))/rho(u,v,ref,ref)
        exact(A) = raw(A)/refpair
        @test 4*norm2*rho(u,v,ref,ref) == conj(amp[u])*amp[v]*refpair
        for i in 5:6, j in 5:6
            @test connected([-i,j],observed)==connected([-i,j],exact)
        end
        for k in (-6,-5,5,6)
            @test connected([1,2,k],observed)==connected([1,2,k],exact)
        end
        @test connected([1,2,3,4],observed)==connected([1,2,3,4],exact)
        W(j,k) = prod(1+conj(tags[i,j])*tags[i,k] for i in 1:2) *
            (1+dot(V[:,j],V[:,k])+(36//39)^2) *
            (1+conj(late[j])*late[k]+(24//25)^2)/4
        trace_sum = sum(rho(u,v,L,L) for L in labels)
        @test trace_sum*norm2 == conj(amp[u])*amp[v]*sum(weight[j,k]*
            conj(phases[u,j])*phases[v,k]*W(j,k) for j in 1:3,k in 1:3)
        @test sum(rho(u,v,L,L) for L in labels if L[3]!=4) != trace_sum
    end
    for a in (900,2000)
        n = a//2+130
        tau = a//2+10
        @test 26+204 < 250 < n
        @test 26+204+200 < n
        @test 26+85+tau < n
        @test tau < a-280
        @test -2tau < -a-24//5
        @test 4*(a+27-n)==2a-412
    end
end
end
~~~

## Inertial binding measurement in Appendix AE

These two blocks use Julia 1.12.3 with standard libraries. They test the finite identities behind the alternative measurement in Section 12. The proof in Appendix AE covers the elastic evolution, the two time moments of the actual mass columns, the terms at the switching times and the order of limits.

### Elastic response and switching

Save as `elastic_delay.jl` and run `julia --startup-file=no --threads=1 -O1 --check-bounds=yes elastic_delay.jl`. The 968 exact checks from R3054 at `e9d824f7bd0451919c8ce7990750f581c15b260b` cover the action, a step response, the choice of ramp width and the interval difference.

~~~julia
using Test

@testset "Retarded elastic response" begin
    # Static objective, kinetic term and shift work on one elastic mode.
    for m in (0, 1//3, 3), u in -2:2, y in -2:2, v in -1:1, h in -1:1
        action = u*y - y^2//2 + m*(v^2//2 + h*v)
        @test action - u^2//2 == -(y-u)^2//2 + m*v^2//2 + m*h*v
    end
    # Step response at unit frequency, using rational points on the circle.
    # The integral of the excess action is -sin(2t)/4.
    for n in 0:8
        c, s = (1-n^2)//(1+n^2), (2n)//(1+n^2)
        y = 1-c
        @test y - y^2//2 + s^2//2 - 1//2 == (s^2-c^2)/2
        @test -s*c/2 == ((y-1)*s)/2
    end
    # Exposure width w and both contributions to the delay error.
    for n in 2:12
        T, w = n^3, n^2
        @test T//w^2 == w//T == 1//n
        for d in (0, w, T-2, T, T+1, T+2), s in (-2,-1,1,2)
            diff = max(T+s-d,0) - max(T-d,0)
            @test abs(diff - s) <= abs(s)*(d >= T-abs(s))
        end
    end
end
~~~

### Translation and rotation

Save as `rigid_delay.jl` and run `julia --startup-file=no --threads=1 -O1 --check-bounds=yes rigid_delay.jl`. The 128 exact checks from R3056 at `5286084f8ca09f684156e1f5c0dddd6cb60bca56` cover Newton force and torque cancellation and a discrete example of the two moment estimates.

~~~julia
using LinearAlgebra, Test

@testset "Free rigid loads" begin
    # Pairwise forces have zero total and zero torque for any rigid field.
    axes = eachcol(Matrix{Int}(I,3,3))
    points = [[2,3,-1], [0,2,3], [-1,-2,0], [2,0,0]]
    for x in points, y in points, a in axes
        @test dot(a,x-y) + dot(a,y-x) == 0
        @test dot(cross(a,x),x-y) + dot(cross(a,y),y-x) == 0
    end
    # The second derivative of a ramp has small integrated absolute value.
    # Discrete analogue with an even zero-sum filter and an odd shift.
    for w in (4,9,16,25)
        T = isqrt(w)^3
        ramp(t) = clamp(t,0,w)//w - clamp(t-T,0,w)//w
        ts = -2:T+w+2
        force = [ramp(t+1)-2ramp(t)+ramp(t-1) for t in ts]
        shift = [ramp(t+1)-ramp(t-1) for t in ts]
        @test sum(abs,force) == 4//w
        @test maximum(abs,shift) == 2//w
        @test maximum(abs,cumsum(force)) == 1//w
        @test iszero(sum(force))
        @test iszero(dot(force,ts))
        @test maximum(abs,cumsum(cumsum(force))) == 1
        @test sum(ramp,ts) == T
        @test sum(abs,shift) == 4
    end
end
~~~

## ADM energy with matter and waves in Section 10 and Appendix AD

Save this block as `adm_excess.jl` and run `julia --startup-file=no --threads=1 -O1 --check-bounds=yes adm_excess.jl` with Julia 1.12.3. These 1,756 exact checks accompany R3052 at `062c27555fd41d2811b9567521130c7ee8a102fa`. They compute the full quadratic density before imposing the scalar constraint. The transverse scalar and the trace-free tensor must give opposite signs. The last checks concern the dilation in the concentration example. The analytical proof supplies the norm estimates, existence of the exact data and the order of limits.

~~~julia
using LinearAlgebra, Test

# One Fourier mode. The factor i in each derivative cancels by conjugation.
function adm_symbols(xi, h)
    d(i,j,k) = xi[i] * h[j,k]
    C(i,j,k) = (d(j,i,k) + d(k,i,j) - d(i,j,k)) / 2
    r = real(sum(C(k,i,l) * conj(C(l,i,k)) - C(k,i,i) * conj(C(l,k,l))
                 for i in 1:3, k in 1:3, l in 1:3)) / 2
    s = sum(xi[i]^2 * h[j,j] - xi[i]*xi[j]*h[i,j] for i in 1:3, j in 1:3) / 2
    return r, s
end

@testset "ADM quadratic density and linear constraint" begin
    # Six independent entries. Include complex mixtures to detect cross terms.
    basis = [Rational{BigInt}.([Int(min(i,j)==u && max(i,j)==v)
             for i in 1:3, j in 1:3]) for u in 1:3 for v in u:3]
    for xi in ([0,0,1], [2,-3,6], [-3,5,1], [1,1,0])
        n = sum(abs2,xi)
        P = I - (xi * xi') .// n
        for a in basis, b in basis, z in (1, -1, 2+3im)
            h = a + z*b
            tau = tr(P*h)
            t = P*h*P - tau*P/2
            r,s = adm_symbols(xi,h)
            @test iszero(t*xi)
            @test iszero(tr(t))
            @test s == n*tau/2
            @test -r/4 == n*(2sum(abs2,t) - abs2(tau))/64
        end
        # Opposite signs, then a pure infinitesimal change of coordinates.
        e = [1,2,3]
        t = P*e*e'*P - sum(abs2,P*e)*P/2
        @test first(adm_symbols(xi,t)) < 0
        @test first(adm_symbols(xi,P)) == n//4
        @test all(iszero,adm_symbols(xi,(xi*e' + e*xi') .// 1))
    end
    # T_c(x) = c^(1/2) T(cx) in three dimensions, c a perfect square.
    for b in 2:9
        c = b^2
        @test (b*c)^2 // c^3 == 1
        @test b^2 // c^3 == 1 // c^2
    end
end
~~~

## Error of the tidal probe channel in Appendix O

Save this block as `tidal_error.jl` and run `julia --startup-file=no --threads=1 -O1 --check-bounds=yes tidal_error.jl`. The 110 checks are from R3049 at `720cbedf3a1cdf425d0a400842471f4e433010c1`. Supply the positive semidefinite Gaussian damping matrix after removing the coherent phase, in sign order ++, +−, −+, −−. The function presumes positivity. It returns the full diamond error and an input probability vector realizing it. The tests use exact rational damping coefficients, with a separate Float64 eigenvalue comparison in 18 cases at absolute tolerance 10⁻¹². The matrix calculations check the optimization given the covariance. They do not establish the covariance or a rate of convergence with mesh size.

~~~julia
using Test, LinearAlgebra

# Minimize p' D p after averaging over simultaneous sign reversal.
# Input order is ++,+-,-+,--. The full norm has no factor of 1/2.
function tidal_error(D)
    size(D) == (4,4) && issymmetric(D) && D == D[4:-1:1,4:-1:1] ||
        throw(ArgumentError("symmetric, reversal-invariant four-state kernel required"))
    all(isone,diag(D)) && all(t -> 0 <= t <= 1,D) ||
        throw(ArgumentError("invalid damping entries"))
    a,b = (1+D[1,4])/2,(1+D[2,3])/2
    c = (D[1,2]+D[1,3])/2
    k = a+b-2c
    k >= 0 || throw(ArgumentError("nonconvex quadratic"))
    x = k == 0 ? (a <= b ? one(k) : zero(k)) : clamp((b-c)/k,zero(k),one(k))
    p = [x,1-x,1-x,x]/2
    (; error=2*(1-dot(p,D*p)), p)
end

@testset "Tidal channel and the worst probe input" begin
    # Independent and common Gaussian rotations, with rational damping.
    for a in (1//3,3//4,1//1), b in (1//2,1//1), c in (1//5,4//5,1//1)
        states = ((1,1),(1,-1),(-1,1),(-1,-1))
        entry(x,y) = a^((x[1]-y[1])^2÷4) * b^((x[2]-y[2])^2÷4) *
                     c^((sum(x)-sum(y))^2÷4)
        D = [entry(x,y) for x in states, y in states]
        e,p = tidal_error(D)
        @test sum(p)==1 && minimum(p)>=0
        @test all(t -> t >= dot(p,D*p),D*p)
        @test e == 2*sum(p[i]*p[j]*(1-D[i,j]) for i in 1:4,j in 1:4)
        @test 1-minimum(D) <= e <= 2
        # Direct trace norm on a probe with a reference label for each sign.
        A = sqrt.(Float64.(p))
        Q = Diagonal(A)*(ones(4,4)-Float64.(D))*Diagonal(A)
        @test sum(abs,eigvals(Symmetric(Q))) ≈ Float64(e) atol=1e-12
        @test tidal_error(D[[2,1,4,3],[2,1,4,3]]).error == e
    end
    @test tidal_error(ones(Rational{Int},4,4)).error == 0
    @test tidal_error(Matrix{Rational{Int}}(I,4,4)).error == 3//2
end
~~~

## Exterior shifts and spin ratios in Appendices AC.6–AC.7

Run [response_checks.jl](response_checks.jl) as above. Its final module, `ShiftedExterior`, uses the phase x in the PDF, conjugate to **doubled** spin deviations ξ. In a convention with phase −u conjugate to ordinary spins, u = −2x. Thus 2∂ᵤ + Du/2 becomes −∂ₓ − Dx. Use bilinear transposes even for a complex precision.

- 92 exact checks compare the polynomial multiplier with the result of transferring derivatives to a monomial under the hard integral. Independent interpolation integrates against a diagonal complex Gaussian. Dropping the contraction in the second derivative fails even on a constant.
- 162 checks vary the order, the approach rate to the cone and the power to be gained. Three more test opposite shifts and a regular Gaussian at a real phase.
- 81 checks compare the Schur subtraction with a direct solve retaining six ratio directions, test the sign and transpose, and track the first nonzero power of the transverse Gaussian derivative for orders 0 through 24. The last check combines the grid and normalization powers.

These examples use small exact matrices. They do not establish the dimension of the incident cone, verify the hard derivative bounds for a spin foam or justify removing the angular window.

## Boundary suppression in Appendix AC.5

For an additional check of Proposition 49, save this block as `boundary_decay.jl` and run `julia --startup-file=no --threads=1 -O1 --check-bounds=yes boundary_decay.jl`. These 150 exact integer tests are from R3044 at `fe9ca1670a71854c0470adcee67ba92d621a4e0d`. They compare iterated differentiation with the exponential generating function for the full polynomial. Here the Gaussian has precision 1+s. For s equal to a positive power of r the degree bound gives a filter for every desired order at the boundary. If s instead equals 1/log(1/r), no finite positive power of s gives that decay. The general argument uses the leading symbol in AC.5.

~~~julia
using Test

@testset "Power decay for a Gaussian approaching a constant block" begin
    # After conjugation, (d/dx + x) becomes (d/dx - s*x).
    # Entry j+1 multiplies s^j x^(m+2j-n) after n applications.
    for m in 0:4
        c = BigInt[1]
        for n in 0:14
            @test findfirst(!iszero,c)-1 == max(0,cld(n-m,2))
            # Independently expand (x+t)^m exp(-s*x*t-s*t^2/2).
            expected = zeros(BigInt,n+1)
            for a in 0:min(m,n), b in 0:div(n-a,2)
                k = n-a-2b
                multiplicity = factorial(big(n)) ÷ (2^b*factorial(b)*factorial(k))
                expected[b+k+1] += (-1)^(b+k)*binomial(m,a)*multiplicity
            end
            @test c == expected
            c = [c .* (m .+ 2 .* (0:n) .- n); 0] - [0; c]
        end
    end
end
~~~

## Scattering angle check for Appendix G.1

Extract [controls.zip](controls.zip) as under Replay. In its `113-bulk-tensors` directory save the following as `scattering_angles_check.jl` and run `julia --startup-file=no --threads=1 -O1 --check-bounds=yes scattering_angles_check.jl` in a fresh process. The 150 rational checks compare the unreduced four-dimensional action with the scalar calculation for three angles, two frames and each sign of γ. The two calculations share the total. The contact can change. The archive contains the original vertex code used here. The block is R3014 at research revision `1719514ee59ea17c41152365f0de539d234795dc`.

~~~julia
using LinearAlgebra, Test
include("four_waves.jl")
using .FourWaves
@testset "Einstein tree in and outside the centre of momentum" begin
    Q = Rational{BigInt}
    x,y,z,t = eachcol(Matrix{Q}(I,4,4))
    g = Diagonal([1,1,1,-1])
    for (c,r) in ((0,1),(3//5,4//5),(-5//13,12//13)),
            s in (-1,1), (u,b) in ((0,1),(3//4,5//4))
        m = c*x+r*y
        w = c*y-r*x
        sig = (s,s,-s,-s)
        d = [x,-x,m,-m]
        k = [d[i]+sig[i]*(u*z-b*t) for i in 1:4]
        h = map(1:4) do i
            f = i<=2 ? y : w
            v = (z-sig[i]*u*d[i])/b
            f*f'-v*v'
        end
        @test iszero(sum(k))
        for i in 1:4
            @test iszero(k[i]'*g*k[i])
            @test iszero(h[i]*k[i]) && iszero(h[i]*t) && iszero(tr(h[i]))
        end
        S,T,U = (dot(p,g*p) for p in (k[1]+k[j] for j in 2:4))
        @test (S,T,U)==(-4,2*(1+c),2*(1-c))
        contact, exchange = four_wave_parts(h,k)
        scalar = -(T*U/S+S*U/T+S*T/U)/4
        @test scalar == (3+c^2)^2/(4*(1-c^2))
        @test contact+sum(exchange) == scalar
        if c==u==0
            @test contact == -3//2 && exchange==[9//4,3//4,3//4]
        elseif c==0
            @test all(abs(dot(k[i][1:3],k[j][1:3]))/b^2 == 9//25 ||
                      abs(dot(k[i][1:3],k[j][1:3]))/b^2 == 7//25
                      for i in 1:4 for j in 1:i-1)
            @test contact != -3//2
        end
    end
end
~~~

## Measuring covariance and probe phases after subdivision in Appendix AI

Save the next block as `sewn_weights.jl`. Run `julia --startup-file=no --threads=1 -O1 --check-bounds=yes sewn_weights.jl` with Julia 1.12.3. There are 527 assertions in three sets. The first checks the two level intervals and conservative bounds on the reflected rays, using all twenty support normals. The second tests every partition of a seven-edge chain with a shared spin at each join, including the case of one edge per region. It assembles the actual regional Gram projections before testing the inverse. The third checks a singular cost mixing the motion with a transverse mode, and the stationary example on page 54. The examples are algebraic controls. The arguments for the EPRL integral and the growing mesh are on pages 226–227.

~~~julia
# Separate pole intervals, regional contractions and the fourth derivative.
using LinearAlgebra, Test
const R = Rational{BigInt}
const eye(n) = Matrix{R}(I,n,n)

@testset "Pole levels and reflected clearance" begin
    f(r) = (1-6r)/174
    @test f(1//16) == 5//1392 < f(1//32) == 13//2784 < 1//181
    @test f(1//256) > 1//181
    @test f(7//1086) == 1//181
    @test 1//116 < 1//(3*29)
    @test 4*109 < 32^2
    # n is a supporting covector of the nominal polyhedron.
    ns = Vector{R}[]
    for a in (-1,1), b in (-1,1)
        for c in (-1,1)
            push!(ns,R[a,b,c]/3)
        end
        for j in 0:2
            push!(ns,circshift(R[2a,b,0]/4,j))
        end
    end
    @test length(unique(ns)) == 20
    for n in ns
        dp = [-n; 6sum(n)-64]/2
        @test dot(dp,dp) < 36^2
        @test dot(dp,R[6,6,6,1]/32) == -1
        @test 100^2*dot(n,n) < (64-6sum(n))^2
    end
    δ = 1//100
    @test (1//185)/(1+δ) > 1//187
    @test (1//174)/(1-δ) < 1//172
    @test 4δ*(1+δ)/(1-δ)^2 < 1//20
    tmax = (1//210+2δ/172)/(1-δ)
    @test tmax < 5//1000
    @test 2//172+tmax < 17//1000
    @test (2-1//20)/187-tmax/20 > 10//1000
    @test (17//1000+tmax+1//174)/(1-δ) < 30//1000
end

# A chain with shared slots and a two-dimensional space of motions.
# Restrict the columns directly, even on a strip with a single edge.
function regional(n,mask)
    I0 = eye(n)
    V = hcat(ones(R,n),R.(1:n))
    edges = [I0[j:j+1,:]'*R[2 -1; -1 3]*I0[j:j+1,:] for j in 1:n-1]
    D = sum(edges)
    cuts = [1; [j for j in 2:n-1 if !iszero(mask & (1<<(j-2)))]; n]
    A = zero(D)
    slack = zero(D)
    for (i,k) in zip(cuts,cuts[2:end])
        T = I0[i:k,:]
        B = T*sum(edges[i:k-1])*T'
        U = T*V
        Π = U*((U'*B*U)\(U'*B))
        A += T'*B*Π*T
        Z = T-Π*T
        slack += Z'*B*Z
    end
    D,V,A,slack
end

@testset "Every partition including unit spacing" begin
    n = 8
    for m in 0:(1<<(n-2))-1
        D,V,A,slack = regional(n,m)
        @test issymmetric(A)
        @test A*V == D*V
        @test D-A == slack
        @test iszero(slack) == (m == (1<<(n-2))-1)
        # Inverse on the section compared with full inversion.
        Z = (eye(n)-V*((V'*D*V)\(V'*D)))[:,1:n-2]
        B = D-D*V*((V'*D*V)\(V'*D))
        H = complex.(B,(2//3)*B)
        load = B[:,3]
        b = 1//23
        x = (Z'*(H+b*A)*Z)\(Z'*load)
        @test (H+b*A)\load == Z*x
        y = (H+b*D)\load
        @test transpose(load)*(Z*x-y) == -b*transpose(y)*(A-D)*Z*x
    end
end

@testset "Mixing with the motion and a fourth-order obstruction" begin
    N = R[1;0]
    F = R[0;1]
    H = F*F'
    C = N*N'
    for j in 1:10
        b = 1//big(2)^j
        A = (N+j*F)*(N+j*F)'
        effective = A-(A*N)*(A*N)'/(N'*A*N)
        @test iszero(effective)
        @test (H+b*A)\F == F-j*N
        @test F'*((H+b*A)\F) == 1
        # Critical exponent -y²/2+i*x*y²/2-b*cost/2+t*y.
        # Eliminating x exactly adds -y^4/(8b).
        a = 1/(1+b)
        @test C*N == eye(2)*N
        @test F'*((H+b*C)\F-(H+b*I)\F) == b*a
        # Differentiate the exchange expression independently.
        tree(G) = -3*(F'*G*F)^4*(N'*G*N)
        gap = tree(inv(H+b*C))-tree(inv(H+b*I))
        @test gap == -3a*(1+a+a^2+a^3)
        @test abs(gap+12) <= 30b
    end
end
~~~

## Projecting the incident waves in Appendix AI

Extract [controls.zip](controls.zip) and save this block as `all_widths.jl` beside `layer_pivot.jl` in `113-bulk-tensors`. Run `julia --startup-file=no --threads=1 -O1 --check-bounds=yes all_widths.jl` with Julia 1.12.3. The 224 numerical assertions use perturbed four-dimensional periodic slabs. They compare both phase conventions, differentiate the projection in two ways and test the derivative of the orthogonality equation. The 44 exact checks cover the interior mean, division into pieces of comparable depth and the powers of the estimates. The last power check uses the coarser full-box estimate. The [short detector test](#a-short-detector-on-a-narrow-cone-strip) checks the improvement in AI.6. The finite slabs illustrate the proof. They cannot establish uniformity or the continuum limit.

~~~julia
module AllWidths
using LinearAlgebra, Test
include("layer_pivot.jl")

# Independent tangential unit cells in the periodic slab have 48 simplices.
# The output reference can be the center of the step, not a mesh vertex.
function phased(d, k, h, warp, sheet)
    raw = LayerPivot.strip(d, k, h, warp).raw
    omega = sheet * norm(k)
    z = repeat(collect(0:d), inner=8)
    s = repeat(collect(0.5:d), inner=16*48)
    nodes = cis.(h * omega .* z)
    cells = cis.(-h * omega .* s)
    F = cells .* raw .* transpose(nodes)
    (; raw, cells, F)
end

function compare(d, k, h, sheet)
    warp = [0.01*sin(7i+3j) for i=1:4, j=1:2(d+1)]
    at(v) = phased(d, v, h, warp, sheet)
    a = at(k)
    x = [complex(sin(j/39), cos(j/73)) for j=1:size(a.F,1)]
    x ./= norm(x)
    project(F, y) = F*(F\y)
    P(y) = project(a.F, y)
    @test P(x) ≈ a.cells .* project(a.raw, conj.(a.cells).*x)
    @test norm(a.F'*(x-P(x))) < 1e-11
    # Differentiate both the range and the orthogonality equation.
    v = normalize([1., -2., 0.5])
    step = 1e-5
    plus, minus = at(k+step*v).F, at(k-step*v).F
    B = (plus-minus)/(2step)
    @test opnorm(B) < 10h/sqrt(d)
    c = a.F\x
    Q = qr(a.F)
    normal = Q.R' \ (B'*(x-a.F*c))
    tangent = B*c
    dp = tangent-P(tangent) + a.F*(Q.R\normal)
    @test norm(dp-(project(plus,x)-project(minus,x))/(2step)) < 1e-6
    @test norm(dp) < 5
    @test norm((dp-B*c)-P(dp-B*c)) < 1e-9
    @test norm(a.F'*dp-B'*(x-P(x))) < 1e-10
end

@testset "Two sheets with small and large phase changes across a slab" begin
    for d in (1, 2, 4, 7), k in ([0.3, 0.9, -0.2], [-1.1, 0.2, 0.4]),
        h in (0.04, 0.32), sheet in (-1,1)
        compare(d, k, h, sheet)
    end
end

@testset "Interior mean, subdivision and exchange powers" begin
    # On the middle third the mean of the square is 1/108 of depth squared.
    @test ((1//6)^3 - (-1//6)^3) / (3*(1//3)) == 1//108
    for n in (2,3,13,32,1001), d in (n,n+1,2n-1,2n,2n+1,101n+5)
        # n corresponds to floor(delta/h). Split into ceil(d/n) pieces.
        pieces = cld(d,n)
        lo, remainder = divrem(d,pieces)
        @test n//3 <= lo <= lo+(remainder>0) <= n
    end
    X, Y, M, b = 29//2, 9, 15, -55
    peak = -14+M//2
    four = (X+peak)/2
    @test four == 4
    @test X+M == 59//2 < 30
    @test 1//2+3M//2 < 30
    @test 147//10+X < 30
    @test 36-13//2 <= 30
    @test b+max(36,3M//2+Y) == -19
    @test b+max(30,3M//2+Y) <= -21
    @test b+Y+four == -42
    @test b+Y-6 == -52
    @test max(2four, Y-963//800) == 8
    @test 28-b-2*(167//4) == -1//2
    @test 28-b-71//2-197//4 == -7//4
    @test 28+b+87//5 == -48//5
end
end
~~~

## Which incoming waves can the preparation supply?

For Appendix AI.7, extract [controls.zip](controls.zip) and put `incoming_signs.jl` beside `return_packets.jl` in `113-bulk-tensors`. Run `julia --startup-file=no --threads=1 -O1 --check-bounds=yes incoming_signs.jl` with Julia 1.12.3. The 453 exact ray checks compare the two derivatives of the same phase using independent momentum coordinates and both roots at the past. They include bounds on the uniform margins. The remaining 27 exact checks test the longitudinal remainder and the failure of a single transmitted moment in a model with two polarizations. These finite tests do not prove uniform propagation or the spin sum.

~~~julia
module IncomingSigns
using Test, LinearAlgebra
include("return_packets.jl")

const R = Rational{BigInt}
const future = fill(-R(1)/174, 3)
const past = fill(R(1)/210, 3)
const a = R(1)/210
square(x) = sum(abs2, x)

# Both roots give the same tangential covector at the original entrance.
function roots(p, w)
    other = 2*dot(past,p)/(1-square(past)) - w
    @test w*other < 0
    @test square(p+past*other) == other^2
    return (w, other)
end

# Reconstruct the dephased displacement from a tangent phase gradient.
function displaced(p, w, grad)
    v = p/w + past
    J = I - past*v'
    @test det(J) == 1-dot(past,v)
    @test 99//100 < det(J) < 101//100
    return -(J'*grad - a*v)
end

function checkray(q, w)
    v = q/w
    p = q-w*past
    gd = a*v/(1-dot(past,v))
    first, second = roots(p,w)
    @test iszero(displaced(p,first,gd))
    @test square(displaced(p,second,gd)) > (9//1000)^2
    for f in R[1//185, 1//181, (1-6//256)/174, 1//174]
        r = ReturnPackets.ray(q,w,future,past,f,a)
        k = r.k - r.w*past
        wgrad = r.vr/(1-dot(past,r.vr))
        # Differentiate the reflected phase in the *past* momentum,
        # independently of the incident-momentum derivative in ray().
        grad = a*wgrad + 2f*((1-dot(future,past))*wgrad-future)/(1-square(future))
        @test r.dp'*grad == r.phasegrad
        @test grad == -r.x
        for root in roots(k,r.w)
            y = displaced(k,root,grad)
            @test y == r.x - r.tp*(k/root + past)
            @test square(y) > (1//100)^2
        end
    end
end

@testset "Tangential inverse on both signs" begin
    for (i,j) in ((0,0),(1,-2),(2,2),(-4,1)), sign in (-1,1)
        checkray(R[2i,2j,i^2+j^2-1], sign*R(i^2+j^2+1))
    end
    delta = 1//100
    @test (2-4delta)*a/(1+delta) > 9//1000
    @test (2-1//20)/187 - (1//200)/20 > 1//100
    @test 3*(1//65536)^2 < (1//500)^2
    @test 1//100 - 2//1000 > 2//1000
    @test (17//1000+5//1000+1//174)/(1-delta) < 3//100
end

# Test the constraint bound without diagonalizing a normal operator.
J(x) = x - tr(x)*I
function screen(x, n)
    P = I - n*n'
    y = P*x*P
    y - tr(y)*P/2
end
@testset "Constraint remainder and the two transmitted tests" begin
    for s in -3:3
        n = R[2s, 0, s^2-1]/(1+s^2)
        X = [complex(R(i*j+s), R(i+j-s)) for i=1:3,j=1:3]
        B = X-screen(X,n)-dot(n,X*n)*(n*n')
        @test square(B) <= 2*square(J(X)*n)
        @test iszero(screen(B,n))
        @test iszero(dot(n,B*n))
    end
    z = R[1 0; 0 1]
    # Slope s on one history and t on the other, intercepts i*s and -i*t.
    for sign in (-1,1)
        C = [z -z; z -sign*z]
        A, B = C[1:2,:], C[3:4,:]
        @test det(C) == (sign == -1 ? 4 : 0)
        @test (A == B) == (sign == 1)
        @test A*A' == B*B' == 2z
    end
end
end
~~~

## Checking the normal flux in R.4

Paste this independent Julia block in a fresh session. The first check reads both moments from jumps in slope at unevenly spaced times. The second sums the crossing terms of a symmetric two-channel stencil. An added skew cubic leaves its leading quadratic symbol unchanged but changes the flux of two slopes. This tests the sign, the period factors and the need for the geometric cancellation in the proof. Neither model constructs a spin foam.

~~~julia
module NormalFluxCheck
using Test, LinearAlgebra
const R = Rational{BigInt}
const Z = Complex{R}
pair(x,y) = transpose(x)*y

@testset "Affine moments, cut orientation and a skew perturbation" begin
    # J on I and diag(1,-1,0), in the unnormalized Frobenius pairing.
    J = R[-6 0; 0 2]
    B = R[0 1; -1 0]
    b,d,c = Z[1+im,2], Z[1,-im], Z[2im,1-im]
    for H in R[2//3,4], V in R[1,7//5], sg in (-1,1)
        g = sg*37//100
        G = -g*V/(4H)*J
        a = im*G*b
        F = -im*(pair(c,G*b)-pair(d,G*a))
        # The slope changes of a continuous polygonal transition are B''.
        for r in R[-2,1//7,3]
            t = r .+ R[-3,-1,1//5,4]
            v = [zero(a), a-b, c+d, a+t[end]/H*b]
            u = vcat([zero(a)], [(v[j+1]-v[j])/(t[j+1]-t[j]) for j in 1:3], [b/H])
            jump = diff(u)
            @test sum(jump) == b/H
            @test sum(t.*jump) == -a
            @test im*g*V/4*sum(pair(c+t[j]/H*d,J*jump[j]) for j in 1:4) == F
            @test -im*(pair(c+r*d,G*b)-pair(d,G*(a+r*b))) == F
        end
        # i*k*B*(z-z^-1)*(z+z^-1-2) changes neither affine jet nor quadratic term.
        for k in R[0,1,-2//3]
            P = (-im*G-2im*k*B, im*k*B)
            D(j) = j==0 ? 2im*G : j>0 ? P[j] : transpose(P[-j])
            for m in 0:2
                @test sum(j^m*D(j) for j in -2:2) == (m==2 ? -2im*G : zero(G))
            end
            x(n) = a+n*b
            y(n) = c+n*d
            for N in -3:3
                cut(f) = sum(pair(f(n),D(j)*x(n+j))-pair(f(n+j),D(-j)*x(n))
                             for j in 1:2 for n in N-j+1:N)
                @test cut(y) == F-2im*k*pair(d,B*b)
                @test (cut(y)==F) == iszero(k)
                if iszero(k)
                    @test -real(cut(n->conj(x(n))))/2 == imag(dot(b,G*a)) == sum(abs2,G*b)
                end
            end
        end
    end
end
end
~~~

## Recovering both moments from a finite collar

Paste this block in a fresh Julia session. In the half-line example a nonzero solution is invisible to the first loss row. Two rows at different depths recover the tail, with both signs of the flux. The sampling checks use an oblique period basis and rational points on the unit circle to test the difference identity. These examples illustrate the proof of R.4. They do not determine the number of layers needed on any particular triangulation.

~~~julia
module FiniteCollarCheck
using LinearAlgebra, Test
const R = Rational{BigInt}
const Z = Complex{R}

@testset "What a finite set of loss rows determines" begin
    # H = i G D'D + L'L. Each component is observed at a different depth.
    for sg in (-1,1), m in (1,3,9), k in (0,1,2)
        G = sg*R[2 k; k -1]
        for start in (Z[1,0], Z[0,1], Z[2-im,1+im])
            # Solve the half-line recurrence from the initial value.
            x = [start]
            v = zero(start)
            for n in 0:m+2
                l = [(n==0)*x[end][1], (n==m)*x[end][2]]
                v -= im*(G\l)
                push!(x,x[end]+v)
            end
            p,q = x[1][1],x[m+1][2]
            # Reconstruct the tail solely from the two losses.
            b = -im*(G\Z[p,q])
            a = Z[p-im*m*inv(G)[1,1]*p,q] - m*b
            @test all(x[n+1] == a+n*b for n in m:m+3)
            @test imag(dot(b,G*a)) == abs2(p)+abs2(q) > 0
            @test iszero(p) == iszero(start[1])
            if iszero(p)
                @test !iszero(b)  # first loss alone misses this solution
            end
        end
    end
end

@testset "Oblique sampling, both sheets and the difference multiplier" begin
    E = R[1 1 0; 0 1 -1; 0 0 1]
    c = R[1,-2,2]/400
    for q in (R[1,0,0], R[2,3,-6]/7, R[-2,1,2]/3), sg in (-1,1), j in 3:12
        p = q+sg*c
        t = inv(R(2)^j)
        u = t*transpose(E)*p
        @test dot(q,q)==1 && dot(c,c)<1//10000
        @test t^2*(99//100)^2 <= sum(abs2,inv(E))*dot(u,u)
        @test dot(u,u) < 1
        # The exact unit-circle test uses a rational half-angle parameter.
        z = (1 .+ im*u)./(1 .- im*u)
        @test 2dot(u,u) <= sum(abs2,z.-1) <= 4dot(u,u)
        for r in z
            w = Z[0,1+im,-2,3,0]
            @test sum(diff(w).*r.^(0:3)) == (inv(r)-1)*sum(w.*r.^(0:4))
        end
    end
    h,Q = -14//1,37//5
    @test 3(h+Q)/2 == -99//10
    @test 3(h+Q)/2 + h-(h+Q) == h+(h+Q)/2 < h
    @test 3h/2 < h < h+15//2
end
end
~~~

## Testing concentration at the entrance

Run this in a fresh Julia session in the extracted `controls.zip` directory `113-bulk-tensors`. The previous frequency cutoff in `end_loss.jl` remains a sufficient check for Estimate E. Section 8 now tests arbitrary loss rows directly. The examples verify the phase in the dual test, clipping on a proper subset, the clamped path inequality and a concentration threshold for abstract lists. They make no assertion that an EPRL solution realizes the concentrated example.

~~~julia
module EntranceDualityCheck
using LinearAlgebra, Test
include("end_loss.jl")
const R = Rational{BigInt}
const Z = Complex{R}
sq(x) = sum(abs2,x)

@testset "Localized clipping of a complex loss" begin
    for n in 3:18, j in 1:n-1
        s = 1:j
        cap = R(3)/n
        # Exact phases and nonnegative magnitudes, including zero.
        phase = Z[im^k*Z(3+4im)/5 for k in 1:n]
        mag = R[mod(k+j,7)//n for k in 1:n]
        e = mag.*phase
        c = zero(e)
        c[s] = min.(cap,mag[s]).*phase[s]
        b = e-c
        @test all(abs2.(c[s]) .<= cap^2)
        @test iszero(c[j+1:end])
        @test sq(c) <= sq(e)
        # Testing with conj(b) cancels the entire restricted one-norm term.
        @test transpose(conj.(b))*e == sq(b)+cap*sum(max.(mag[s].-cap,0))
        @test sq(b) <= sq(e-c/2)
    end
end

@testset "Clamped paths and concentration on one layer" begin
    p = EndLoss.powers()
    @test p.full == -19 && p.filtered == -21
    @test p.full-3*7//2 < p.full-4   # old tangential low band also suffices
    @test p.full-3*14//2 == -40
    @test max(p.filtered, p.full-13//2) == -21
    for m in 1:18
        d = Z[k%3+im*(k%5) for k in 1:m]
        @test sq(cumsum(d)) <= m^2*sq(d)
    end
    for L in R[2,3,5,7], a in 2:6
        n = L^a
        k = n^2
        v = inv(n)
        c = L^(-19)/n
        @test k*v^2 == 1 && k*v^4 <= 1
        @test k*c^2 == L^(-38)
        @test k*v*c^2 == L^(-38-a)
        @test (k*v*c^2 <= L^(-42)) == (a>=4)
        @test k <= L^45
    end
end
end
~~~

## A short detector on a narrow cone strip

Save the block as `detector_slice.jl` and run `julia --startup-file=no --threads=1 -O1 --check-bounds=yes detector_slice.jl` with Julia 1.12.3. The 678 exact checks test an oblique change of basis, both cone signs, (T.1), the two compact contributions, the displacement weights in U.3–U.4 and the window powers in X.3. For U.4 check the opposite terminal projections and the cancellation of the fourth contact. Using unequal exit weights on the two histories or omitting the contact changes the result in the examples. The 180 numerical checks compare the squared mass on consecutive slices with the frequency fraction times the slice count. The wide band can put a fixed fraction there. This is a control on the use of the unforced equation in T.3. The example makes no assertion about an EPRL solution. A zero width exponent offset in the code checks powers only. The proof uses a strictly positive offset.

~~~julia
module DetectorSliceCheck
using LinearAlgebra, Test

@testset "Oblique period coordinates and both cone sheets" begin
    # Columns of B are a change of period frequency basis.
    B = [2 1 0 0; 1 0 0 0; -1 0 1 0; 1 0 0 1]
    U = Rational{Int}[1 0 0 0; 1//3 1 0 0; 1//4 0 1 0; 0 0 0 1]
    E = transpose(B*inv(U))
    @test abs(det(B .// 1)) == 1
    u = transpose(E) \ B[:,1]
    @test u == U[:,1]
    @test sum(abs2,u[2:4]) == (5//12)^2
    # Rational unit normals on the sphere by stereographic projection.
    for a in -5:5, b in -5:5, s in (-1,1)
        n = [2a,2b,1-a^2-b^2] .// (1+a^2+b^2)
        @test sum(abs2,n) == 1
        @test u[1]-s*dot(n,u[2:4]) >= 7//12
    end
end

@testset "Finite Fourier slice and a forcing of width 1/T" begin
    # N period times, m consecutive occupied frequencies. Equal phase
    # saturates one slice. A band of N/r modes can fill r time slices.
    for N in (128,256,512), r in (4,8,16)
        for m in (1,2,N÷r), sign in (-1,1)
            y = [sum(cispi(2*sign*t*(N÷8+j)/N) for j in 0:m-1)
                 for t in 0:N-1]
            power = abs2.(y)
            @test sum(power) ≈ N*m rtol=1e-12
            @test maximum(power) == power[1] == m^2
            frac = sum(power[1:r])/sum(power)
            @test frac <= r*m/N + 1e-12
            if m == N÷r
                @test frac > 0.4
            end
        end
    end
end

@testset "Matrix weights on the two displacement spaces" begin
    # Fixed clamped columns U and orthogonal exit minima W.
    D = Diagonal(Rational{Int}[2,3,1,1,1])
    U = [1 0; 1 1; 0 1; 0 0; 0 0]
    A = U' * D * U
    R = A \ (U' * D)
    W = [0 0; 0 0; 0 0; 1 0; 0 1]
    B = W' * D
    @test R*U == I
    @test B*W == I
    @test iszero(R*W) && iszero(B*U)
    @test iszero(R*(I-U*R-W*B))
    for k in 1:6
        S = [3 1; 1 2+k]
        G = A + [k 1; 1 2]
        y = Rational{Int}[1,2,3,k,-1]
        x = Rational{Int}[4,0,2,-2,k]
        terminal = B*(x+y)/2
        x0, y0 = x-U*R*x-W*terminal, y-U*R*y-W*terminal
        @test iszero(R*x0) && iszero(R*y0)
        @test B*x0 == B*(x-y)/2 == -B*y0
        P = R'*G*R+B'*S*B
        @test P*x0 == B'*S*B*x0
        @test iszero(U'*P*x0) && iszero(W'*P*(x0+y0))
        @test !iszero(W'*(P*x0+(P+B'*B)*y0))
        @test U'*P*U == G && W'*P*W == S
        @test iszero(U'*P*W)
        # Orthogonal harmonic continuation changes with the stiffness.
        h = [-G[1,2]/G[1,1],1]
        @test iszero((G*h)[1])
        @test !iszero((A*h)[1])
        # Combine one split before comparing two clamped precisions.
        j, l = [k,2], [1,k+3]
        p, q = [1,2], [3,1]
        for b in (1//7,1//3)
            full(F) = dot(j-b*F*p, F \ (l-b*F*q))/b - b*dot(p,F*q)
            @test full(G) == dot(j,G\l)/b - dot(j,q) - dot(p,l)
            change = dot(j,G\l-A\l)/b
            @test full(G)-full(A) == change
            @test full(G)-full(A)+b*dot(p,(G-A)*q) != change
        end
    end
    # A uniformly positive but nonlocal stiffness connects two patches.
    @test (Rational{Int}[2 1;1 2] \ Rational{Int}[0,1])[1] == -1//3
end

@testset "Detector exchange and allowed displacement powers" begin
    h, D, T = -14, 1//1, 1//2
    R, eta = T-h, h+D/2
    for nu in (0//1,1//100,1//10,1//4)
        width = -1+nu
        gain = (T+width)/2
        @test gain < 0 && D+width == nu
        @test h-R > -2R
        ordered = max(h-R,-2R)-T/2+max(-13+gain,eta)
        @test ordered == -42+nu/2
        @test h+eta-R-T/2 < ordered
        for d in (0//1,1//2,3//4,99//100,1//1)
            scale = 55+d-2h
            @test 55+d < 19*3 && (55+d)/2 + 30 < 20*3
            @test scale-71//2-197//4 == -7//4+d
            @test scale+2ordered == -1+d+nu
            @test (scale+2ordered < 0) == (nu < 1-d)
        end
    end
end
end
~~~

## Direct comparison at zero terminal cost

Save the block as `uncharged_slice.jl` and run `julia --startup-file=no --threads=1 -O1 --check-bounds=yes uncharged_slice.jl` in Julia 1.12.3. The 127 exact checks cover the identity in AB.4. The stationary polynomial has a regular coordinate and two null directions. The physical clamp acts on a curved reading of one direction while a second curved reading is fixed. Recover the fourth in the original variables by interpolation and inclusion-exclusion, then compare the three exchanges and six changes of coordinates. A reader that moves with the clamp is a negative control for dropping the clamped inverse. The final powers test the need to use complementary detector patches. These algebraic examples do not certify the spin-foam assumptions.

~~~julia
module UnchargedSliceCheck
using LinearAlgebra, Test
const Q = Rational{BigInt}
const Z = Complex{Q}
const k, g, q = Z(2,1), Z(-1,3), Z(3,-2)
const u, v = Z(1,2), Z(2,-1)
const data = Z[1+im 2 3 -im; 2 1-im 1 2; -im 1 3im 1; 3 2im 2 -1]
const pairs = [(1,2),(3,4),(1,3),(2,4),(1,4),(2,3)]

# Stationarity in the original variables with readings C+a*x²/2, D+d*x²/2.
# Polarize the fourth by inclusion-exclusion on the four distinct marks.
function constrained(b,a,d)
    total = zero(Z)
    grid = -4:4
    weights = [Q(t)^j for j in 0:8, t in grid] \ Q[j==4 for j in 0:8]
    for mask in 1:15
        ids = [i for i in 1:4 if !iszero(mask & (1<<(i-1)))]
        m,n,r,s = vec(sum(data[ids,:],dims=1))
        y = m/k
        z = (g*y^2/2+n*y)/k
        function action(t)
            x = y*t + z*t^2
            C = ((u*y^2/2+r*y)/b-a*y^2/2)*t^2
            D = -d*x^2/2
            -k*x^2/2+g*x^3/6+q*x^4/24+(u*C+v*D)*x^2/2 -
                b*(C+a*x^2/2)^2/2 + t*(m*x+n*x^2/2+(r*C+s*D)*x)
        end
        total += (-1)^length(ids)*sum(weights .* action.(grid))
    end
    total
end

@testset "Straight section, two curved readings and one positive clamp" begin
    y = data[:,1]/k
    h = [y[i]*y[j] for (i,j) in pairs]
    row(e,l) = [e*y[i]*y[j]+data[i,l]*y[j]+data[j,l]*y[i] for (i,j) in pairs]
    J, C, D = row(g,2), row(u,3), row(v,4)
    exch(f) = sum(f[i]*f[i+1] for i in 1:2:5)
    six(f,z) = sum(f[i]*z[isodd(i) ? i+1 : i-1] for i in 1:6)
    A = q*prod(y)+exch(J)/k
    @test all(!iszero,(six(C,h),six(D,h),exch(C)))
    for b in Q[1,1//7,1//10000], a in -2:2, d in -2:2
        @test constrained(b,a,d) == A-a*six(C,h)-d*six(D,h)+exch(C)/b
    end
    for j in 1:24
        b = Q(1,j)
        p = Z[(j+i)*im+i^2 for i in 1:6]
        change(z) = (exch(J-p)-exch(J))/k+(exch(C-z)-exch(C))/b
        @test change(zero(p)) == (exch(p)-six(p,J))/k
        @test change(p) != change(zero(p)) # a reader moving with the clamp
    end
end

@testset "Pair projection powers before division" begin
    marked, absent = -71//2,-197//4
    @test marked+8 > -28
    @test max(marked-12,absent+8,-42+8)+28 == -6
    @test max(marked+absent,-84)+55+28 == -1
end
end
~~~

## Stability of the incoming Gaussian

For Appendix AB.5 save this block as `profile_transport.jl` and run `julia --startup-file=no --threads=1 -O1 --check-bounds=yes profile_transport.jl` with Julia 1.12.3. The 1,074 exact checks compare elimination on the moving section with the residual formula, including the solved raw columns and two determinant identities. The first block separates the Hermitian work identity from the bilinear variation of the precision. The second gives a counterexample to using the size of an unrestricted perturbation alone. The tests in `empty_spin_fit.jl` retain the earlier sufficient bounds for comparison. The geometric hypotheses on the vertex stars still require the analytical argument.

~~~julia
module ProfileTransportCheck
using LinearAlgebra, Test
const Q = Rational{BigInt}
const Z = Complex{Q}
trp(X) = transpose(X)
function eliminate(G)
    X = vcat(-(G[1:2,1:2] \ G[1:2,3:4]), Matrix{Z}(I,2,2))
    X, (G*X)[3:4,:]
end
positive(A) = ishermitian(A) && real(A[1,1]) > 0 && real(det(A)) > 0

@testset "Moving profile precision and determinant on a complex section" begin
    for n in BigInt[2,3,9,27,81,243], t in (-3,-1,1,2), j in 1:4
        B = Q[1//n 0 -1 2; 0 1 1 -1]
        G = trp(B)*B + Diagonal(Q[0,0,1//4,1//4]) +
            im*Q[t//n^2 0 1//n 0; 0 1 0 -1; 1//n 0 2 1; 0 -1 1 3]
        D = vcat(B,G[1:2,:])
        X,S = eliminate(G)
        Y = D*X
        @test iszero(Y[3:4,:])
        H = real.(S)
        @test H == X'*real.(G)*X
        @test H-Y'*Y == (1//4)*I
        M = D[:,1:2]*(G[1:2,1:2] \ trp(D[:,1:2]))
        A = Z[1+im 2 0 -1; 2 j-im 1 0; 0 1 3im 0; -1 0 0 1]/1000
        # The raw shear can grow. The two profile coordinates are preserved.
        T = Z[1 im n 0; 0 1 im n; 0 0 1 0; 0 0 0 1]
        F = G+trp(D)*A*D
        G1 = trp(inv(T))*F*inv(T)
        X1,S1 = eliminate(G1)
        U = A*inv(I+M*A)
        @test S1-S == trp(Y)*U*Y
        @test S1-S != Y'*U*Y
        @test X1 == T*(X-vcat(G[1:2,1:2] \ (trp(D[:,1:2])*U*Y),zeros(Z,2,2)))
        @test positive(real.(S1)-H/2)
        @test positive(3H/2-real.(S1))
        @test det(S1)/det(S) == det(I+inv(S)*trp(Y)*U*Y)
        @test det(S1)/det(S) == det(I+D*inv(G)*trp(D)*A)/det(I+M*A)
        @test inv(G1)[3:4,3:4] == inv(S1)
    end
end

@testset "A small uncontrolled update can destroy the profile margin" begin
    for n in BigInt[2,5,20,100,1000,10000]
        G = Q[1//n^2 -1//n; -1//n 2]
        schur(A) = A[2,2]-A[1,2]^2/A[1,1]
        @test schur(G) == 1
        @test schur(G-Diagonal(Q[1//(2n^2),0])) == 0
        @test (inv(G))[1,1] == 2n^2
    end
end
end
~~~

## Real pulses before the profile integral

For Appendix AJ save this block as `free_pulses.jl` and run `julia --startup-file=no --threads=1 -O1 --check-bounds=yes free_pulses.jl` with Julia 1.12.3. The 968 exact checks include a raw Gaussian direction with no real damping, a real pulse on that direction and a complex load for which the modulus bound fails. They compare the full contraction with elimination at a fixed real profile, where the decay must be available before the profile cutoff is removed. They do not certify the geometric fit or the signed reduction. For the boost sign and area measure use Lemma 20 of the preceding four-wave paper as in Proposition 58.

~~~julia
module FreePulseCheck
using LinearAlgebra, Test
const Q = Rational{BigInt}
const Z = Complex{Q}
bilin(x,y) = sum(x .* y)

@testset "Finite real pulses before the profile integral" begin
    for n in BigInt[1,3,8,29], a in (-2,0,3), b in (-1,2), c in (0,1)
        # One raw direction has zero real loss, but an imaginary pivot.
        B = Q[1//n 0 -1]
        P = transpose(B)*B + Diagonal(Q[0,0,1//4])
        G = P + im*Q[1 1//n c; 1//n 2 b; c b -1]
        Qr = G[1:2,1:2]
        C = G[1:2,3]
        S = G[3,3]-bilin(C,Qr\C)
        l = Q[a,b,0]
        u = l[1:2]
        r = -bilin(C,Qr\u)
        d = bilin(u,Qr\u)
        @test real(S) >= 1//4
        @test d+r^2/S == bilin(l,G\l)
        @test real(d+r^2/S) >= 0
        @test det(G) == det(Qr)*S
        for y in Q[-n,0,1//n,2]
            x = Qr\(im*u-C*y)
            z = Z[x[1],x[2],y]
            value = bilin(z,G*z)/2-im*bilin(l,z)
            @test 2value == S*y^2-2im*r*y+d
            @test 2real(value) == real(dot(z,P*z))
            @test real(value) >= y^2/8
            @test iszero((G*z-im*l)[1:2])
        end
    end
end

@testset "Scale margins and the role of the real source" begin
    @test -5+24//5 == -1//5
    @test 26+2*369+500 < 2000
    @test 26+2*90+1500 < 2000
    @test 19+26 < 60
    @test 21//2+19//2 < 60
    @test 42//5 < 10
    @test 2*10 < 2000
    # A complex load can amplify the Gaussian even at zero profile.
    @test real((im*(1//1))^2/2) < 0
end
end
~~~

## Changing the time of a finite pulse

For the time comparison at the end of Appendix AJ save this block as `pulse_times.jl` and run `julia --startup-file=no --threads=1 -O1 --history-file=no --compiled-modules=existing --check-bounds=yes pulse_times.jl` with Julia 1.12.3. The 2,225 exact checks compare the doubled Gaussian with the log overlap, vary the radiative variance, verify the retarded contact and square the electric symbol before using the wave equation. In the first calculation `q` measures a small outgoing difference. At zero the pulse phase can survive even when the output rays agree. The second calculation retains the self contact discarded for disjoint probes in Section 9. The tests do not replace the uniform estimates on a growing mesh.

~~~julia
module PulseTimeCheck
using LinearAlgebra, Test
const Q = Rational{BigInt}
pair(a,M,b) = sum(a .* (M*b))
function loggram(a,b,G,W)
    pair(a,G,b) - (conj(pair(a,W,a)) + pair(b,W,b))/2
end

@testset "Two histories with a real retarded contact" begin
    early = Q[1,0]
    diff = Q[0,1]
    late = early + diff
    for scale in Q[1,1//4,11], p in -2:2, s in (-3,-1,1,3), q in Q[0,1//8,1//71]
        # A positive real shell weight, including a nonvacuum variance.
        d = (scale + inv(scale))/2
        G = [d im*q/2; -im*q/2 q^2]
        B = Q[0 p; p s]
        W = real.(G)-im*B
        R = [W transpose(G); G conj.(W)]
        @test transpose(R) == R
        @test ishermitian(G) && det(G) == (d-1//4)*q^2 && d >= 1
        l = vcat(late,-early)
        z = loggram(early,late,G,W)
        @test z == -pair(l,R,l)/2
        @test iszero(loggram(late,late,G,W))
        @test z == conj(loggram(late,early,G,W))
        contact = pair(late+early,B,diff)
        @test contact == 2p+s
        @test 2real(z) == -q^2
        @test 2imag(z) == contact+q
        @test pair(late,W,late)-pair(early,W,early) == q^2-im*contact
        if iszero(q)
            lift = im*R*vcat(diff,zeros(Q,2))
            @test lift == vcat(B*diff,zeros(Q,2))
            @test z == im*contact/2
            @test !iszero(z)
        end
    end
end

@testset "Electric current, wave operator and local term" begin
    metric = Diagonal(Q[1,1,1,-1])
    for w in -3:3, x in 0:2, z in -2:2
        a = Q[0,0,w,-z]
        J = a*transpose(a)/2
        barJ = J-metric*tr(metric*J)/2
        d = x^2+z^2-w^2
        e = tr(metric*J*metric*barJ)
        @test 8*e == (w^2-z^2)^2
        @test 8*e-x^4 == d*(d-2x^2)
        @test iszero(J*Q[x,0,z,w])
        @test 8d*e == -w^6+(x^2+3z^2)*w^4-(2x^2+3z^2)*z^2*w^2+(x^2+z^2)*z^4
    end
end

@testset "Scale margins" begin
    @test (14+2//5)/3-5 == -1//5
    @test 3*15-55 == -10
    @test 2*(1//5) < 1
    @test 10+24//5 < 26
    @test 42//5 < 10
end
end
~~~

## Radial pairs on the ordinary exit law

For Appendices AB.2 and AB.8 save this block as `radial_pair.jl` and run `julia --startup-file=no --threads=1 -O1 --check-bounds=yes radial_pair.jl` with Julia 1.12.3. The first test uses the nonlinear clamped model of `broad_pair_check.jl` at research `10da8fb54c5474c9e2474818bb170d8b3b1e1093` and an asymmetric distribution. It checks three signed products against the direct answer. The second checks translation with independent local Lorentz frames at the two ends of an edge and summation by parts on a common error list. The third checks the local response and its residual correction with a finite bilinear model. It includes failures under band mixing or a remainder with only a first-order bound. The fourth checks the annular powers and truncation after radial degree 798. The next two check centered fits, singular and indefinite matrices, constant leakage and a product invisible to low moments. These 288 exact checks provide no lower bound on the actual sum.

For the sharper test on page 160 run the same block. The 39 additional checks compare the quadratic rim term against a direct sixth cumulant in a mixture of Gaussian kernels. Duplicate the rim direction in slots five and six and divide by two. The code also checks the role of independent conormals in solving two missing angles and the smaller affine interpolation matrix. These examples test algebra and powers. The geometric reconstruction and the uniform estimates on the moving graph require proof.

For pages 186–187 run the two test sets in `RimDetectorCheck` of the same block. The 44 checks include a fifth cumulant evaluated by removing its first block recursively. The five insertions are a quadratic change, three unaltered linear marks and the rim derivative. Compare with three centered expressions under the distribution of the centers. Removing the trace term changes the result. The matrix example checks the transported rim row on a regular section, including the contribution from its own variation. The final four checks concern exponents. These finite examples do not test the mesh estimates or determine the physical linear coefficient.

For page 188 the final module `CellCubicCheck` has 26 further checks. Compare a sixth and a fifth cumulant in a finite Gaussian mixture with the four types of terms from the conditional logarithm. The second calculation differentiates a normalized Wick expression before the empty subtraction. The example where the mixed quadratic cancels the translated cubic still has an odd contribution. This checks why the two subtractions differ. The powers use the uniform geometric estimates of the text.

~~~julia
module RadialPairCheck
using Test
const Q=Rational{BigInt}
const C=Complex{Q}
# Along one radial line solve the model clamped equation
# x+x^2=d by formal reversion. Test at d where x is known exactly.
function motion_coefficients(d,N)
    x=zeros(Q,N)
    x[1]=d
    for j in 2:N
        x[j]=-sum(x[k]*x[j-k] for k in 1:j-1)
    end
    x
end
function pair_coefficients(x,mu)
    # B(s)=1/(1+mu*x(s)) without its constant term
    b=zeros(C,length(x))
    for j in eachindex(x)
        b[j]=-mu*(x[j]+sum((x[k]*b[j-k] for k in 1:j-1);init=zero(C)))
    end
    b
end
@testset "Minimum coordinate and broad probability law" begin
    weights=Q[1,2,4,1]/8
    z=Q[-2,-1,1,2]/1000
    d=z+z.^2
    mean0(a)=sum(weights.*a)
    cov0(a,b)=mean0(a.*b)-mean0(a)*mean0(b)
    @test !iszero(cov0(d,d.^2))
    @test iszero(sum(z.^3))
    levels=18
    X=reduce(hcat,[motion_coefficients(t,levels) for t in d])
    @test X[1,:]==d && X[2,:]==-d.^2
    @test maximum(abs.(vec(sum(X,dims=1))-z)) < Q(1)//big(10)^38
    slopes=C[1+im, 2-im, im, 1, -2, -1-im]
    coeff=[reduce(hcat,[pair_coefficients(x,u) for x in eachcol(X)]) for u in slopes]
    exact=[1 ./ (1 .+ u .* z) for u in slopes]
    splits=((1,2),(3,4),(5,6))
    value=sum(cov0(exact[i],exact[j]) for (i,j) in splits)
    @test !isreal(value)
    parts=[sum(cov0(coeff[i][k,:],coeff[j][n-k,:])
               for (i,j) in splits for k in 1:n-1) for n in 2:levels]
    @test sum(slopes[i]*slopes[j] for (i,j) in splits)*cov0(d,d) == parts[1]
    @test !iszero(parts[2])
    @test abs2(sum(parts)-value) < Q(1)//big(10)^70
    # An odd term with no contribution from the other two products.
    x=d; y=d.^2
    @test !iszero(cov0(x,y))
    @test cov0(x,im.*y)+cov0(im.*x,-y)==0
end

@testset "Translation of a raw detector row" begin
    # Two endpoints use independent infinitesimal Lorentz frames.
    metric(x,y)=sum(x[i]*y[i] for i in 1:3)-x[4]*y[4]
    A=[0 -2 1 1; 2 0 0 -3; -1 0 0 0; 1 -3 0 0]
    B=[0 0 -1 2; 0 0 3 0; 1 -3 0 1; 2 0 1 0]
    v(x)=sum(x)*x + [x[2]^2,x[3]*x[4],x[1]+x[2],x[4]^3]
    for t in ([1,0,0,0],[0,1,2,3],[1,1,0,0]), j in 1:4
        a=[1,-1,2,0]
        b=a+t
        p=Int.(collect(1:4).==j)
        qa(x)=v(x)+A*x
        qb(x)=v(x)+B*x
        mixed=2metric(p,qb(b)-qb(a)-qa(b)+qa(a))
        edge(x)=2metric(t,v(x+t)-v(x))
        lifted=2metric(t,qb(b+p)-qb(b)-qa(a+p)+qa(a))
        @test mixed==edge(a+p)-edge(a)-lifted
    end
    # The centered reference row acts on the SAME error for all anchors.
    shift(x)=circshift(x,-1)
    grad(x)=shift(x)-x
    adj(x)=circshift(x,1)-x
    for m in (5,8,17)
        n=collect(1:m)
        label=(1 .+ n.^2).*(n.^3 .- 2)
        row=n.^2 .+ 3
        err=reverse(n).^3
        @test sum(label.*(grad(row)+grad(grad(err))))==
              sum(adj(label).*row)+sum(adj(adj(label)).*err)
        @test sum(label.*grad(grad(n.*err)))!=sum((n.*label).*grad(grad(err)))
    end
end

@testset "A local packet, its remainder and the transported inverse" begin
    # Bilinear transpose. The two local coordinates share a phase sign.
    I3=C[1 0 0; 0 1 0; 0 0 1]
    q=C[1,im,0]
    e=C[0,0,1]
    P=I3-e*transpose(e)
    A=(C[2 0 0;0 2 0;0 0 1],C[-1 0 0;0 -1 0;0 0 3])
    pair(a,b)=transpose(a)*b
    @test pair(q,q)==0 && pair(conj(q),q)==2
    # Mixing the two bands or having only a norm bound of order eta
    # for the remainder would invalidate the quadratic gain.
    @test pair(q,C[1 0 0;0 -1 0;0 0 0]*q)==2
    series=function(eta)
        E=I3+eta*C[0 0 1;0 0 0;0 0 0]
        N=E*transpose(E)
        z=P*transpose(E)*q
        F=transpose(E)*q-z
        @test F==eta*e
        @test E*z==q && N*q-E*z==E*F
        @test pair(q,N*q)==pair(F,F)==eta^2
        @test pair(q,(N+eta*C[1 0 0;0 0 0;0 0 0])*q)==eta^2+eta
        H=[transpose(E)*t*E for t in A]
        source=(eta*e,transpose(E)*q,transpose(E)*(im*q))
        x=Vector{C}[]
        y=Vector{C}[]
        v=C[]
        for n in 0:8
            m=n<=2 ? source[n+1] : zero(q)
            # Direct stationary solve and the separate residual recursion.
            raw=copy(m)
            res=E*m
            for j in 1:min(n,2)
                raw-=H[j]*x[n-j+1]
                res-=N*A[j]*y[n-j+1]
            end
            push!(x,raw)
            push!(y,res)
            @test res==E*raw
            direct=sum(pair(source[j+1],x[n-j+1]) for j in 0:min(n,2))
            base=sum(pair(source[j+1],source[n-j+1])
                     for j in 0:min(n,2) if n-j<=2;init=zero(C))
            corr=sum(pair(E*source[k+1],A[j]*y[n-k-j+1])
                     for k in 0:min(n,2) for j in 1:min(n-k,2);init=zero(C))
            @test direct==base-corr
            push!(v,direct)
        end
        v
    end
    @test all(iszero,series(zero(Q)))
    for eta in Q[1//3,1//17,1//1000]
        v=series(eta)
        @test v==series(-eta)
        @test v[2]==eta^2-2eta^4
    end
end

@testset "Annular suppression and radial powers" begin
    h=-14//3
    D=1//3
    eta=h+D/2
    @test h+55//12 == -1//12
    @test -5+55//12 < -1//12
    @test 2h-h+D/2==eta==-9//2
    @test 2h-h+max(D/2+eta,2h+D-h)==2eta
    power(n)=2eta-5n
    @test power(1)==-14 && power(2)==-19
    for n in (2,3,4,6,10,400,798,799,801,819), k in unique([1,n÷2,n-1])
        @test power(k)+power(n-k)==-18-5n
    end
    @test 2power(1)==-28 && power(1)+power(2)==-33
    @test 28//3-28 == -56//3
    @test 4000+28//3-18-5*799 == -11//3
    @test 4000+28//3-18-5*798 == 4//3
    @test 50-5*820 < -18-5*799
end

# Columns of X evaluate a real basis in the observed coordinates.
# e and Y already include the gate once and the common empty division.
function centered_data(X,e,Y)
    size(Y)==(length(e),6) && size(X,1)==length(e) || throw(DimensionMismatch())
    all(isreal,X) && all(>=(0),e) && sum(e)>0 || throw(ArgumentError("invalid empty data"))
    Z=X .- (transpose(e)*X)/sum(e)
    (gram=transpose(Z)*(e.*Z), rhs=transpose(Z)*Y)
end
function pair_score(G,D,F)
    size(F)==size(D) && size(F,2)==6 || throw(DimensionMismatch())
    H=transpose(F)*D+transpose(D)*F-transpose(F)*G*F
    H[1,2]+H[3,4]+H[5,6]
end

@testset "Centered exit fits and signed extrapolation" begin
    x=Q[-2,-1,1,2]
    X=hcat(x,2x)
    w=Q[1,3,2,4]/10
    a=C[1+im,2,im,-1,2-im,1]
    b=C[im,1,2,-im,1,1+im]
    B=x*transpose(a)+(x.^2)*transpose(b)
    G,D=centered_data(X,w,w.*B)
    @test G[:,2]==2G[:,1] && G[1,1]>0
    @test_throws ArgumentError centered_data(X,zero(w),w.*B)
    @test_throws DimensionMismatch centered_data(X,w,B[:,1:5])
    F=zero(D)
    F[1,:]=D[1,:]/G[1,1]
    @test G*F==D
    bilinear(v,t)=sum(w.*v.*t)-sum(w.*v)*sum(w.*t)
    total(U)=sum(bilinear(U[:,k],U[:,k+1]) for k in (1,3,5))
    v=pair_score(G,D,F)
    @test v==total(B)-total(B-X*F)
    @test !isreal(v)
    @test v==pair_score(G,D,F+vcat(-2transpose(b),transpose(b)))
    for t in Q[1,1//3,1//1000]
        H=F+t*D
        @test pair_score(G,D,H)==total(B)-total(B-X*H)
        @test pair_score(G,D,H)-v == -t^2*total(X*D)
        @test total(X*H)!=pair_score(G,D,H)
        gate=t*w
        bias=big(10)^40*t*transpose(b)
        A,Cross=centered_data(X,gate,gate.*B+gate*bias)
        @test A==t*G && Cross==t*D
        @test pair_score(A,Cross,F)==t*v
        @test centered_data(X,gate,gate.*B+gate*bias+gate.*(x*transpose(b))).rhs!=Cross
    end
    # Synthetic offsets with matching moments through degree two.
    settings=[(Q(1),-1//2,-1//2),(Q(1),1//2,-1//2),
              (Q(2),-1//2,1),(Q(2),1//2,1)]
    @test sum(c for (s,q,c) in settings)==1
    for k in 0:2
        @test iszero(sum(c*q^k/s for (s,q,c) in settings))
    end
    # Vary the outcome mass and the pair mean at first order.
    # Centralize each setting BEFORE taking the signed contrast.
    L=Q[2,-1,0,3]
    function contrast(t)
        result=zero(v)
        for (s,q,c) in settings
            r=t*(1+2q+3q^2)/s
            e=w.*(1 .+ r*L)
            Y=e.*(B+r*L*transpose(a)) + e*transpose(s*b)
            A,U=centered_data(X,e,Y)
            result+=c*pair_score(A,U,F)
        end
        result
    end
    @test contrast(zero(Q))==v
    # Even positive empty inputs need not give a positive contrast.
    A=centered_data(X,Q[0,1,0,0],zero(B))
    @test (2*A.gram-G)[1,1]<0
    for t in Q[1//100,1//1000,1//10000]
        @test 14 < abs2((contrast(t)-v)/(contrast(t/2)-v)) < 18
    end
end

@testset "Unobserved complementary product" begin
    for m in (1,2,3,5,12)
        n=m+1
        x=Q.(0:n)/n
        w=Q[binomial(n,i) for i in 0:n]/2^n
        z=Q[(-1)^i for i in 0:n]
        X=reduce(hcat,[x.^j for j in 0:m])
        B=z*transpose(C[1,im,0,0,0,0])
        @test all(iszero,transpose(X)*(w.*B))
        @test sum(w.*B[:,1].*B[:,2])==im
        @test !iszero(sum(w.*z.*x.^n))
    end
    for m in (1,2,335,336,398,399)
        @test 2*(-9-5*(m+1)) == -28-10m
    end
    @test 4000+28//3-28-10*398 == 4//3
    @test 4000+28//3-28-10*399 == -26//3
    @test 520+100-4000 == -3380
    @test 2*360+90+100-8000 < -6800
    @test -7000+2*100 == -6800
end

using Test, LinearAlgebra

@testset "A repeated rim direction in the log of a Gaussian mixture" begin
    # Differentiate before dividing. Slots 5 and 6 are the same rim.
    Q=Rational{BigInt}
    w=Q[1,2,4]/7
    B(i,j)=Complex{Q}[i+j*im,i*j-j*im,2i+j+im]
    a(i)=Complex{Q}[i-im,i^2+im,-i*im]
    c=Complex{Q}[-2,-3,-7]
    mean(z)=sum(w.*z)
    center(z)=z .- mean(z)
    third(x,y,z)=mean(center(x).*center(y).*center(z))
    function predicted(A,D)
        total=zero(Complex{Q})
        for i in 1:3,j in i+1:4
            k,l=setdiff(1:4,(i,j))
            total+=third(A(i),A(j),B(k,l))
            if i==1
                total+=third(D,B(i,j),B(k,l))
            end
        end
        total
    end
    # Wick recursion for moments, then remove every proper block
    # containing the first slot to obtain the joint cumulant.
    function direct(A,D)
        pair(i,j)=j<5 ? B(i,j) : i<5 ? A(i) : 2D
        function wick(I)
            isempty(I) && return ones(Complex{Q},3)
            i=first(I)
            sum(pair(i,j).*wick(setdiff(I,(i,j))) for j in I[2:end])
        end
        moment(I)=mean(wick(I))
        function connected(I)
            value=moment(I)
            for mask in 1:2:((1<<length(I))-2)
                isodd(count_ones(mask)) && continue
                K=I[[isodd(mask>>(j-1)) for j in eachindex(I)]]
                value-=connected(K)*moment(setdiff(I,K))
            end
            value
        end
        connected(collect(1:6))/2
    end
    for r in Q[-2,-1,0,1//3,1,3]
        A(i)=r*a(i)
        D=r^2*c
        @test direct(A,D)==predicted(A,D)==r^2*predicted(a,c)
        @test direct(i->A(i).+17i,D.+23)==predicted(A,D)
    end
    @test !iszero(predicted(a,c))
    @test !iszero(predicted(a,zero(c)))
    @test !iszero(predicted(i->zero(c),c))
    @test iszero(predicted(i->fill(i,3),fill(1,3)))
    # Absolute sums of all bounded spin errors on O(M^2) rim faces.
    @test 5-9//2==1//2
    @test 10-2*14==-18
    @test 2*(1//2)-14==-13
    @test -13+28//3==-11//3
end

@testset "Two missing angles and the affine scale test" begin
    # Euclidean coordinate norms on columns, even for Lorentzian data.
    Q=Rational{BigInt}
    for t in Q[1,1//3,1//12]
        C=Q[1 1;0 t;0 0]
        r=Q[-3,7]
        interior=-C*r
        @test -(C'*C)\(C'*interior)==r
    end
    @test iszero(Q[1 1;0 0;0 0]*[1,-1])
    for r in 1:5
        E=Matrix{Q}(I,r,r)/4
        X=hcat(ones(Q,r+1),[zeros(Q,1,r); E])
        y=[one(Q);Q.([(-1)^i for i in 1:r])/2]
        weights=X'\y
        k=argmax(abs.(weights))
        T=copy(X)
        T[k,:]=y
        @test abs(det(T))>=abs(det(X))/(r+1)
        design=[ones(Q,r+1) T; 2 transpose(y)]
        @test abs(det(design))==abs(det(T))
        theta=Q.(1:r+2)
        @test design\(design*theta)==theta
    end
end

module RimDetectorCheck
using Test, LinearAlgebra
const Q = Rational{BigInt}
const C = Complex{Q}

# Conditional on center r the independent scalar innovation X is N(0,1).
# Slot 1 changes by a X^2/2. The last slot differentiates the rim weight.
function compare(w, a, m, k)
    avg(x) = sum(w .* x)
    row = (a/2, m..., k)
    function moment(S)
        n = length(S) + (1 in S)
        isodd(n) && return zero(C)
        avg(reduce(.*, (row[i] for i in S))) * prod(1:2:n-1)
    end
    # Invert the moment relation by selecting the block containing S[1].
    function cumulant(S)
        v = moment(S)
        for mask in 1:2^(length(S)-1)-1
            T = [i for (j,i) in enumerate(S[2:end]) if isodd(mask >> (j-1))]
            v -= cumulant(setdiff(S,T)) * moment(T)
        end
        v
    end
    center(x) = x .- avg(x)
    cov(x,y) = avg(center(x).*center(y))
    triple(x,y,z) = avg(center(x).*center(y).*center(z))
    shift = meanterm = tree = zero(C)
    for i in 1:3
        j,l = setdiff(1:3,[i])
        pair = m[j].*m[l]
        alpha = k.*m[i]
        shift += cov(a.*alpha, pair)
        meanterm += triple(a/2, alpha, pair)
        tree += cov(a.*pair, alpha)
    end
    cumulant(collect(1:5)), (shift,meanterm,tree)
end

@testset "Ordinary change under a local quadratic detector" begin
    w = Q[1,2,3,4]/10
    for n in 1:5
        a = C[n+im,3,-1,4]
        m = (C[1,n,-3,2], C[3,-1,1+im,n], C[-n,2,4,-1])
        k = im*C[1,-2,n,0]
        exact, parts = compare(w,a,m,k)
        @test exact == sum(parts)
        @test all(!iszero, parts)
        @test exact != sum(parts) - parts[2]
        @test compare(w,a,reverse(m),k) == (exact,parts)
        @test compare(w,a,m,-k) == (-exact, .-parts)
        @test iszero(compare(w,ones(C,4),m,k)[2][2])
    end
    @test iszero(compare(Q[1],C[2],(C[1],C[2],C[1]),C[im])[1])
end

@testset "Transport on a section with a shared rim" begin
    D = C[1 0 1; 0 1 1]
    G = C[3 im 0; im 4 -im; 0 -im 2]
    K = im*C[1 2 -1; 0 1 1]
    m = C[3,-2,1]
    R = inv(G)
    N = D*R*transpose(D)
    b = D*R*m
    for t in Q[-1//5,1//9,2//7]
        T = I + t*C[0 0 1; 0 1 0; 1 0 0]
        A = t*C[2 im; im -1]
        E = im*t*C[1 0; 2 -1]
        a = t*C[-1,2]
        Rt = T*inv(G+transpose(D)*A*D)*transpose(T)
        Kt = (K+E*D)/T
        mt = transpose(T)\(m+transpose(D)*a)
        u = (I+N*A)\(b+N*a)
        @test Kt*Rt*mt == K*R*m + K*R*transpose(D)*(a-A*u) + E*u
        @test Kt*Rt*transpose(Kt) ==
            (K+E*D)*(R-R*transpose(D)*A*((I+N*A)\(D*R)))*transpose(K+E*D)
        @test Kt*Rt*mt != K*R*m + K*R*transpose(D)*(a-A*u)
    end
    h,eta,M = -14//3,-9//2,5
    B = -14
    @test M-5+eta == eta
    @test 2M-5+2B-2h == 2eta+B-2h == -41//3
    @test (h+10)+eta+B-2h == -23//6
    @test (h+eta+M)+B-2h == (h+2eta)+eta-2h == -53//6
end
end

module CellCubicCheck
using Test
const Q = Rational{BigInt}
const C = Complex{Q}

# Every argument is a pair (coefficient on centers, power of a single
# conditional standard normal). Remove the block containing slot one.
function connected(w, args)
    function moment(S)
        d = sum(args[i][2] for i in S)
        isodd(d) && return zero(C)
        b = reduce(.*, (args[i][1] for i in S))
        sum(w .* b) * prod(1:2:d-1)
    end
    function recur(S)
        v = moment(S)
        for f in 1:2^(length(S)-1)-1
            T = [i for (j,i) in enumerate(S[2:end]) if isodd(f >> (j-1))]
            v -= recur(setdiff(S,T)) * moment(T)
        end
        v
    end
    recur(collect(eachindex(args)))
end

function test_cell(w,m,k,c,z)
    avg(v) = sum(w .* v)
    center(v) = v .- avg(v)
    cv(x,y) = avg(center(x).*center(y))
    cm(x,y,z) = avg(center(x).*center(y).*center(z))
    # Polynomial c X^3/6 at first order, direct rim term z X^2/2 at second.
    marks = [(v,1) for v in m]
    direct = connected(w,[marks; [(c/6,3),(k,1)]]) +
             connected(w,[marks; [(z/2,2)]])
    p(i,j) = m[i].*m[j]
    all4 = reduce(.*,m)
    g = c.*k + z
    scalar = sum(cm(g/2,p(1,i),p(setdiff(1:4,[1,i])...)) for i in 2:4)
    pairs = singles = triples = zero(C)
    for i in 1:4
        triples += cv(k.*m[i],c.*reduce(.*,m[setdiff(1:4,[i])]))
        for j in setdiff(1:4,[i])
            rest = p(setdiff(1:4,[i,j])...)
            singles += cm(c.*m[i]/2,k.*m[j],rest)
            if j>i
                pairs += cv(g.*p(i,j),rest)
            end
        end
    end
    # Differentiate the normalized Wick expression by the scalar weight
    # for the change in the empty-law scale subtraction.
    slope(v) = (avg(g.*v) - avg(g)*avg(v))/2
    scale = 3slope(all4) - sum(slope(p(i,j))*avg(p(setdiff(1:4,[i,j])...))
                                for i in 1:3 for j in i+1:4)
    direct, scale, (scalar,pairs,singles,triples)
end

@testset "A transverse cell cubic in the two empty-law tests" begin
    w = Q[2,1,3,4]/10
    for j in 1:4
        m = [C[1,j,1-im,3], C[-2,2im,1,j], C[3,-1,2,1], C[1,2,j,-1]]
        k = im*C[-1,3,1,-2]
        c = C[j,-2,1,-1]
        z = C[-1,3,2,1]
        y,x,terms = test_cell(w,m,k,c,z)
        @test y == sum(terms)
        @test x == first(terms)
        @test all(!iszero,terms)
        @test test_cell(w,m,-k,c,-z) == (-y,-x,.-terms)
        y0,x0,terms0 = test_cell(w,m,k,c,-c.*k)
        @test iszero(x0) && iszero(terms0[2])
        @test !iszero(y0) && y0 == sum(terms0[3:4])
    end
    h,eta,M,B = -14//3,-9//2,5,-14
    @test 2M+M+2B-2h == 2M+2eta+B-2h == -11//3
    @test M+2eta+B-2h == 4eta-2h == -26//3
end
end
end
~~~

## Replay

Extract [controls.zip](controls.zip) into a fresh directory, preserving its layout. In the extracted `113-bulk-tensors` directory start Julia 1.12.3 with `julia --startup-file=no` and paste the following. The 98 programs run in separate processes and require only Julia and its standard libraries. The archived paths resolve all local includes.

~~~julia
ENV["OPENBLAS_NUM_THREADS"] = "1"
programs = [
    "incident_scattering", "parallel_scattering", "terminal_slope",
    "terminal_depth", "driven_legs", "forced_motion",
    "direct_current", "remote_wave", "remote_launch",
    "active_pivot", "active_channels", "return_packets",
    "triangle_current", "signed_return", "derivative_trace",
    "pole_secant", "profile_screen", "parallel_current",
    "sheet_release", "collar_change", "pole_shell",
    "shell_interaction", "earlier_shell", "recorded_tree",
    "terminal_calibration", "phase_probes", "stencil_probes",
    "array_recovery", "patch_yield", "position_response",
    "radiation_gate", "pointer_leakage", "interaction_leakage",
    "driven_compatibility", "collision_einstein", "driven_tides",
    "radiative_test", "radiative_slice", "vacuum_moments",
    "entrance_readout", "soft_fluctuations", "tidal_reference",
    "soft_preparation", "soft_dynamics", "soft_scattering",
    "long_tides", "soft_quadratures", "tidal_transfer",
    "late_tides", "driven_readout", "joined_electric",
    "stack_tides", "shell_vacuum", "motion_mass",
    "projected_width", "paired_optimum", "spin_cycle",
    "curvature_trace", "exit_precision", "harmonic_recursion",
    "harmonic_tides", "remote_tides", "tidal_window",
    "selected_scattering", "all_pole_cuts", "band_loss",
    "weight_frontier", "laboratory_release", "detector_split",
    "end_loss", "motion_slice",
    "correlated_clamp", "local_aperture", "plain_interaction",
    "layer_pivot", "spin_control", "tidal_pair",
    "tidal_dynamics", "resonant_return", "constraint_shell",
    "positive_balance", "static_binding", "real_shell",
    "filtered_lapse", "ray_calibration", "translation_action",
    "translation_flow", "matter_translation", "shell_capacity",
    "static_third", "exterior_virial", "elastic_adm",
    "reversed_phase", "critical_radiation", "clock_moments",
    "tidal_material", "direct_exterior", "joint_delay",
]
for program in programs
    file = program * "_check.jl"
    run(`$(Base.julia_cmd()) --startup-file=no --history-file=no --compiled-modules=existing --check-bounds=yes -t1 -O1 $file`)
end
~~~

For a single check from that same directory, use

~~~sh
julia --startup-file=no --history-file=no --compiled-modules=existing --check-bounds=yes -t1 -O1 tidal_window_check.jl
~~~

## Where to start

- For the controlled probes, start with `tidal_pair`. Then compare `tidal_dynamics` and `resonant_return`. The Bell values are analytical consequences of the assumed limiting correlations.
- For the mass comparison, start with `static_third`, `exterior_virial` and `elastic_adm`. Follow `reversed_phase` and `critical_radiation` for the two shrinking signals. Compare `tidal_material` and `direct_exterior` for different exterior tests. Use `joint_delay` for matched exposures and the `two delay protocols` test set of `response_checks.jl` for the two protocols on pages 38–39. For the common preparation, the retarded field in the material comparison and the mass cubic both use the regular inverse estimate.
- For sensitivity to preparation and subdivision, use `correlated_clamp`, `local_aperture`, `plain_interaction` and `layer_pivot`. These test intermediate estimates and examples. Neither these programs nor the paper verify uniform estimates for arbitrary fillings.

- For the local equation and its sign run `collision_einstein`. For passage from early to late curvature and the separate covariance range run `driven_readout`, `shell_vacuum`, `remote_tides` and `tidal_window`.
- For the common four-wave result run `selected_scattering`. For release at the detectors and both physical ends run `detector_split` and `end_loss`. For the separate transverse-weight extension run `motion_slice`.
- The earlier group through `earlier_shell` tests the underlying incoming-state and layer calculations, including the zero extra phase option. The position and recovery checks concern Appendix F only.
- Some programs deliberately include alternative weights, failed estimates and illustrative finite matrices. Their presence in the archive does not extend the theorems to those cases.

## Reference replay

The verification on 25 December 2026 with Julia 1.12.3 accounts for 103,278 passing assertions across 157 entries. We reran the changed `response_checks.jl` and compared all other Julia sources, including extracted inline programs, byte for byte with the separate-process replay at `671c61b7c4c0a846e26fde40480ab62f1c4299ae`. The other 156 results are from that replay. The 98 programs in the table accounted for 52,095. The three wave programs, five exterior programs, four companion files and 47 inline checks accounted for the remaining 51,183. Each count includes any repeated test sets run by that entry point. The two shorter program lists are subsets of the 98 and add no separate runs. Research record numbers identify provenance only. All programs and their local dependencies are in the archive.

| Entry point | Passed | Research record |
| --- | ---: | --- |
| `incident_scattering_check.jl` | 158 | R2270 |
| `parallel_scattering_check.jl` | 247 | R2321 |
| `terminal_slope_check.jl` | 137 | R2339 |
| `terminal_depth_check.jl` | 147 | R2342 |
| `driven_legs_check.jl` | 2055 | R2387 |
| `forced_motion_check.jl` | 568 | R2388 |
| `direct_current_check.jl` | 3851 | R2389 |
| `remote_wave_check.jl` | 443 | R2390 |
| `remote_launch_check.jl` | 423 | R2391 |
| `active_pivot_check.jl` | 453 | R2392 |
| `active_channels_check.jl` | 602 | R2393 |
| `return_packets_check.jl` | 869 | R2394 |
| `triangle_current_check.jl` | 360 | R2395 |
| `signed_return_check.jl` | 935 | R2396 |
| `derivative_trace_check.jl` | 1032 | R2397 |
| `pole_secant_check.jl` | 428 | R2398 |
| `profile_screen_check.jl` | 546 | R2399 |
| `parallel_current_check.jl` | 751 | R2400 |
| `sheet_release_check.jl` | 335 | R2407 |
| `collar_change_check.jl` | 271 | R2408 |
| `pole_shell_check.jl` | 945 | R2409 |
| `shell_interaction_check.jl` | 1137 | R2410 |
| `earlier_shell_check.jl` | 132 | R2411 |
| `recorded_tree_check.jl` | 639 | R2414 |
| `terminal_calibration_check.jl` | 870 | R2421 |
| `phase_probes_check.jl` | 895 | R2433 |
| `stencil_probes_check.jl` | 294 | R2434 |
| `array_recovery_check.jl` | 408 | R2435 |
| `patch_yield_check.jl` | 859 | R2436 |
| `position_response_check.jl` | 830 | R2437 |
| `radiation_gate_check.jl` | 1516 | R2438 |
| `pointer_leakage_check.jl` | 913 | R2439 |
| `interaction_leakage_check.jl` | 572 | R2440 |
| `driven_compatibility_check.jl` | 476 | R2447 |
| `collision_einstein_check.jl` | 338 | R2448 |
| `driven_tides_check.jl` | 541 | R2449 |
| `radiative_test_check.jl` | 1181 | R2450 |
| `radiative_slice_check.jl` | 925 | R2451 |
| `vacuum_moments_check.jl` | 743 | R2452 |
| `entrance_readout_check.jl` | 260 | R2453 |
| `soft_fluctuations_check.jl` | 364 | R2454 |
| `tidal_reference_check.jl` | 508 | R2455 |
| `soft_preparation_check.jl` | 320 | R2457 |
| `soft_dynamics_check.jl` | 666 | R2458 |
| `soft_scattering_check.jl` | 199 | R2459 |
| `long_tides_check.jl` | 166 | R2461 |
| `soft_quadratures_check.jl` | 782 | R2462 |
| `tidal_transfer_check.jl` | 144 | R2463 |
| `late_tides_check.jl` | 174 | R2465 |
| `driven_readout_check.jl` | 144 | R2466 |
| `joined_electric_check.jl` | 39 | R2467 |
| `stack_tides_check.jl` | 79 | R2468 |
| `shell_vacuum_check.jl` | 90 | R2469 |
| `motion_mass_check.jl` | 624 | R2507 |
| `projected_width_check.jl` | 326 | R2510 |
| `paired_optimum_check.jl` | 670 | R2512 |
| `spin_cycle_check.jl` | 341 | R2513 |
| `curvature_trace_check.jl` | 250 | R2520 |
| `exit_precision_check.jl` | 308 | R2524 |
| `harmonic_recursion_check.jl` | 678 | R2525 |
| `harmonic_tides_check.jl` | 293 | R2528 |
| `remote_tides_check.jl` | 196 | R2529 |
| `tidal_window_check.jl` | 512 | R2530 |
| `selected_scattering_check.jl` | 159 | R2531 |
| `all_pole_cuts_check.jl` | 845 | R2532 |
| `band_loss_check.jl` | 441 | R2533 |
| `weight_frontier_check.jl` | 810 | R2534 |
| `laboratory_release_check.jl` | 371 | R2535 |
| `detector_split_check.jl` | 474 | R2536 |
| `end_loss_check.jl` | 621 | R2537 |
| `motion_slice_check.jl` | 553 | R2538 |
| `correlated_clamp_check.jl` | 223 | R2567 |
| `local_aperture_check.jl` | 194 | R2568 |
| `plain_interaction_check.jl` | 536 | R2582 |
| `layer_pivot_check.jl` | 271 | R2583 |
| `spin_control_check.jl` | 282 | R2587 |
| `tidal_pair_check.jl` | 718 | R2588 |
| `tidal_dynamics_check.jl` | 391 | R2589 |
| `resonant_return_check.jl` | 331 | R2590 |
| `constraint_shell_check.jl` | 602 | R2592 |
| `positive_balance_check.jl` | 711 | R2593 |
| `static_binding_check.jl` | 169 | R2596 |
| `real_shell_check.jl` | 309 | R2598 |
| `filtered_lapse_check.jl` | 666 | R2600 |
| `ray_calibration_check.jl` | 253 | R2604 |
| `translation_action_check.jl` | 371 | R2605 |
| `translation_flow_check.jl` | 268 | R2607 |
| `matter_translation_check.jl` | 408 | R2608 |
| `shell_capacity_check.jl` | 612 | R2614 |
| `static_third_check.jl` | 137 | R2615 |
| `exterior_virial_check.jl` | 636 | R2616 |
| `elastic_adm_check.jl` | 420 | R2617 |
| `reversed_phase_check.jl` | 232 | R2618 |
| `critical_radiation_check.jl` | 151 | R2619 |
| `clock_moments_check.jl` | 472 | R2620 |
| `tidal_material_check.jl` | 384 | R2621 |
| `direct_exterior_check.jl` | 740 | R2622 |
| `joint_delay_check.jl` | 376 | R2623 |

## What to check in the position reconstruction

The seven programs from `recorded_tree` through `position_response` exercise the recorded tree, history assignments, phase and curvature probes, Gaussian response, patch weights and polynomial extrapolation. `position_response_check.jl` includes the two-variable disturbance example and tests the interpolation degree and weights. The next two programs check the free radiation comparison and recovery examples, including cases outside the manuscript. The interaction leakage program checks the feedback bound, including the finite Gram normalization, a factorized control and interpolation. Its spectral checks use floating-point tolerances and its interpolation checks use rational arithmetic. The reference count includes setup assertions repeated across programs. The proof uses one particular patch size and no intermediate measurement. The archive also checks alternatives that are outside the stated theorems.

## Provenance

The archive contains 247 Julia files with LF line endings and paths relative to `Quantum gravity research/experiments/`. It retains all 191 files of the earlier archive byte for byte from research revision `551814b22b85d5a6291a10305ec12b051562409c`. The next 54 files are from `35601e03f416b3fe89adc5a18b06187df1c1ff00`. The two joint delay sources are from `82a2b5f5614360350594af82cf2ed9b4bc2a2398`. The research identifiers in this table are provenance only. All tests run directly from this ZIP with Julia 1.12.3 and its standard libraries.

SHA-256 of `controls.zip` is `11074756bbe4179b6460a83292bdab3f4679131b8b381ee557057654fa5bdbee`.

For the original one-region comparison and controls use [the predecessor's fixed source release](https://github.com/JanErikFoss/quantum-gravity/tree/d27dbdd91794241f70cb98fcdbdf274d6ac58424/papers/einstein-four-wave-interaction/supplement). Its incident marks and removal schedule differ.
