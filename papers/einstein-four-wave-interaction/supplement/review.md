# Guide for mathematical review

[Paper overview](../README.md) · [Computational controls](README.md)

Read the [statement and proof guide](../recovering-the-einstein-four-wave-interaction-in-lorentzian-eprl-spin-foams.pdf) on pages 1 and 11. Theorem 1 concerns a derivative of the original generating function at fixed mean. Theorem 2 keeps the record source at zero. Theorem 3 changes the readings. Check all three on the **same** prepared family at $d=14$.

For the most sensitive dependency, start at the second line of (J.4). Its proof can use polynomial growth of the driven field and the lower bound on its budget. The improved upper bound must follow from that test.

| Appendix | Derivation | First check to reproduce |
| --- | --- | --- |
| [A](latex/prepared-return.tex) | Lemmas 10–11 specify the mesh and select the chart. | Test spacelike conormals, the common palette, parity and the last unknown link. |
| [B](latex/signed-expansion.tex) | Proposition 12 controls three connected orders. | Check conditions 1–3 against A, D and K.1, including errors relative to the signed empty integral. |
| [C](latex/regular-transfer.tex) | Propositions 13–14 give the spin derivatives and regular inverse. | Verify the unrestricted spin row, the six-dimensional quotient and the buffer estimate. |
| [D](latex/linear-comparison.tex) | Lemma 15 and Proposition 16 give the finite inverse and propagation. | Check both quadratures, both copies, the sign of the retarded response and the exit traction. |
| [E](latex/response-bounds.tex) | Propositions 17–18 and Lemma 19 bound incident and residual fields. | Check both angular integrals near the cone and the [local detector calculation](latex/measurement-tests.tex) in the proof of Proposition 18. |
| [F](latex/hinges-and-strips.tex) | Lemmas 20–22 give the hinge current, reconstruction and strip gain. | Verify the common open gradient and the load bound (F.2) for the same fitted metric. |
| [G](latex/exterior-fields.tex) | Lemma 23 controls the motion even at the rim. | Check the free graph estimate without setting the average to zero at the output. |
| [H](latex/exterior-exchange.tex) | Proposition 24 identifies the interior tree. Proposition 25 tracks the moving solution. | Retain the acceleration projection, private exchanges and shared equations. |
| [I](latex/cubic-localization.tex) | Proposition 26 bounds the interior cubic. | Check both frequency tests on the unmasked fields and the derivative of the mask. |
| [J](latex/returning-tests.tex) | Corollary 27 bounds the loss and complex exchange. | Use (J.4) twice with the actual driven budget. The conjugate need not solve the original shared equation. |
| [K](latex/fitted-reading.tex) | Sections K.1–K.4 finish the two detector proofs. | Keep both marked Hessians. Test the two frequency signs on arbitrary unit combinations. |

## Three responses on the same region

| Claim | Decisive check |
| --- | --- |
| Regular limit (3.3) | Follow Estimates 2–4 through Section 8. Keep the open hinge rows, both angular gains and the dependence on the driven field until Corollary 27. |
| Original detector, Theorem 2 | Verify Estimate 1 in the signed normalization. Retain both detector Hessians in (4.1). Apply Corollary 5 to the two terms separately. |
| Fixed mean, Theorem 1 | Eliminate the joint source exactly in (5.2). Use B.2 and K.1 to compare with (4.8). Only this comparison has the rate in (5.3). |
| Calibrated detector, Theorem 3 | Derive Proposition 6 at one strength. Check the two frequency signs, the signed fit at growing rank and its stability at other strengths in K.4. |

### Testing the fixed mean and the detector

1. In (5.1), include the term subtracting the empty mean. The formal source has derivative $-v_i$ at zero. Translate it before completing the square. In (5.2) use transposes throughout, including for signed complex moments. Test nonzero mixed covariance and a nonconstant covariance in the source. The test named “Holding one mean fixed” includes both.
2. In (5.3) the three error exponents are $700-1210$, $10-810-110+400$ and $10+800-1320$. Each is −510. A calibration at one strength would not supply the needed estimate at all strengths. Use the primitive bounds of Proposition 12 directly. The row statistic uses both spin arrays and may involve interior spins.
3. A polynomial of the unscaled common record with identity derivative adds only a Hessian acting on two zero common legs in the third tree. A new record with the same first derivative can give a different fourth if it uses transverse information. For a finite example let $q,x_1,\dots,x_4$ be independent signs. For $\delta>0$ hold the mean of $q+\delta(q^2+c(x_1x_2+x_3x_4))$ fixed. The mean shift is $\delta$, the variance $1+2c^2\delta^2$, the two nonzero distinct pair rows $c\delta$ and the mixed covariances zero. The unscaled identity behind (5.2) gives a fourth derivative of $-c^2\delta^2/(1+2c^2\delta^2)$. Dividing by $\delta^2$ distinguishes $c=0$ from $c=1$ in the limit. This is a counterexample to inferring invariance from first derivatives alone in a general signed problem. It uses no EPRL dynamics.
4. Equation (6.5) instead changes the readings and leaves the original generating function intact. Count four choices of slot and six assignments. The sign average tests this coefficient with distinct indices. Claiming uniqueness or substituting the fitted readings into (5.1) would change the question.

## Three points to challenge in the proofs

- **Branch selection, Lemma 11.** Check that a last edge admits a higher neighbor or past tetrahedron, including parents where the edge is several steps long. For a missing link triangle the mixed coefficient on a boundary edge survives even when the edge basis reverses orientation. The test uses independent heights within a single colored star. It gives a generic palette for fixed nonzero $\gamma$ and the stated apertures. It supplies no contour information outside them.
- **Moving solution, Proposition 25.** In the undivided polynomial $U(s)$ test the cubic and quartic cancellations before the quadratic one. In the latter $J'{}^\top RHd$ can differ from $J'{}^\top d$. The two-dimensional check below gives 21 and 31 respectively. Only after the projection estimate may the difference be dropped in the limit.
- **Boundary loss, Corollary 27.** Apply (8.12) with $K_AK_B=D^{3/2}p_B$ to both lines of (J.4). Each pair must be internally separated. The second test repeats the pair and conjugates the final response alone. Replacing $H_{\rm r}\bar z$ by $\overline{H_{\rm r}z}$ or inferring the complex exchange from positivity alone fails even on a complex scalar.

## Where the Einstein interaction enters

Proposition 24 proves item 1 of Estimate 2. Four steps connect the spin derivatives to the finite-region calculation.

1. **Local spin phase, C.1.** Start with the normalized wedge on the oriented geometric branch. Check the boost sign against the boundary fan in Lemma 20. Vary matching lengths while allowing nonzero spin gradients. In straight coordinates the edge sample is linear, so differentiating the matched action gives the metric vertices without additional derivatives of the sample. Verify the unrestricted spin row separately by differentiating the gradient.
2. **Regular exchange, C.2.** Check the zero-frequency kernel and the order of the two cubic currents on the displacement directions. Inverting on six metric directions requires a non-null pair sum. In transferring the inverse to a finite region, test the multiplier as well as the field at the buffer. A small residual there is insufficient without a bound on the finite inverse.
3. **Linear waves, D.4–D.5 and E.1.** The causal sine response fixes the packet factors once the two linear predictions are supplied. Test those predictions and the incident error bounds on the actual prepared solves. A weak pairing with smooth metric tests alone cannot justify replacing the waves in the contact.
4. **Remainders, E.2–E.3 and H.2.** Check the phase column of (E.2), the reciprocal response, the narrow frequency strips and the exterior drive for both masks. The proof needs these estimates for the same family. A non-null principal pair does not preclude a nearly null remainder.

For items 2 and 3 follow the corrected drive from H.4 through J.4. The state and the signed normalization require separate arguments in A, B and K.1.

## Quantitative checks

### Exterior loss and strip bounds

The strip gain $\sqrt{\rho/D}$ in Estimate 3 requires control on the boundary graph. Horizontal slices alone do not give it. A useful check is to keep $K_AK_B=D^{3/2}p_B$ explicit on both lines of (J.4). Verify the interior gain also for two derivatives contracting one tensor and for derivatives falling on the mask.

Use the corrected drive of (H.5), with the nonspin stationary lift in the full loss norm. Keep $p_B=E_g+D^{1/5}$ through the boundary proof. With $\rho=D^{1/100}$ the signed volume is bounded by $D^{-1/2}\rho^3 p_B$ up to slack. On the same pair, conjugate only the last retained slot. Keep $H_{\rm r}\bar z$ in the acceleration term. The small errors in (J.1)–(J.3) give

$$
E_g^2\lesssim D^{-47/100}(E_g+D^{1/5}).
$$

Absorption yields $E_g\lesssim D^{-27/200}$, then a complex cross pairing of size $\lesssim D^{-27/100}$. An order-one replacement of the incoming remainder would prevent this deduction. A counterexample to the ordered conjugate estimate would also invalidate it. The uniform estimate rests on the analytical argument in the manuscript.

### Extension across the final cap

Use mesh coordinates and the strain $\mathcal S$ of Section 8. Suppose $C_e=\mathcal S w+B^0+E'$ on a patch through the future, with $\|E'\|_2\lesssim p$. Suppose $hT(hY)$ differs inside from $B^0+\mathcal S V_c$ by $O(p)$ up to slack. If $w-V_c$ continues across the graph with $H^1$ norm $\lesssim p$ in a unit exterior collar, taper it to zero there. The tapered strain has exterior norm $\lesssim p$ since the taper derivative is bounded. Subtract it from $C_e$, which vanishes outside. The result differs from the zero extension of $hT(hY)$ by $\lesssim p$. If $C_e-\psi*C_e$ also equals a global strain plus an error of this size, Estimate 4, item 3, follows. This requires a compatible displacement over the patch. Independent facetwise rigid motions do not supply one.

### Local detector force and frequency estimates

For Estimate 1, item 3, consider the periodic spin Schur Hessian $L_s$ with weak cost. Let $G$ span the internal motions and ten integrated metric columns on a smooth low-momentum chart. Choose a complementary frame $B$ orthogonal to $G$ in the spin metric. For a smooth cutoff $\lambda$ supported on this chart and equal to one near zero, test

$$
v=B(B^*L_sB)^{-1}B^*\lambda a^0,\qquad g=a-L_s v .
$$

Here $a^0$ uses area exponent zero. The star denotes transpose at opposite momentum. Check uniform invertibility through zero, decay outside the detector tube and projection to the finite section. In particular $R a=v+R g$ on the retained slots must hold up to rapid error.

The table assumes the estimates in the two middle columns for laboratory shells $r=L^x$, with $\delta_r=\lVert g_r\rVert_2/h$ and $q=d/2+2/5$. Its last column is the power of $L$ after pairing with the reciprocal field for a unit loss test.

| Output band | $\delta_r$ | Reciprocal factor | Product exponent |
| --- | --- | --- | --- |
| Small ball through zero | $L^{-d}$ | $hM^{3/2}$ | $3/2-d/2$ |
| Fixed annuli | $L^{3/4-d/2}$ | $\sqrt D$ | $5/4-d/2$ |
| Large, prepared | $L^{-d+3x/2}$ | $L^{(1-x)/2}$ | $1/2-d+x$ |
| Upper transition and above | $L^{-1/2}$ | $L^{d-2x}$ | $d-2x-1/2$ |

The last two exponents at $x=q$ are $9/10-d/2$ and $-13/10$. Their slopes bound the respective sides up to constant enlargements of the transition. Dyadic summation permits a loss norm $\lesssim L^{-13/10}$. A transfer argument also needs $\|H_0 R_b g\|_2\lesssim h$ globally and an $O(h^2)$ bound beyond a macroscopic gap, allowing slack. The table alone gives neither that projection estimate nor the mixed transfer.

## Nonzero continuum target

For the right-angle table in Section 2, the two factors of $\mathrm i$ from Fourier differentiation give a minus sign. To reproduce both rows by hand, insert $g=\bar g+\sum_j s_j a_j$ in the density in Section 8. Work with commuting variables satisfying $s_j^2=0$, setting $\partial_\mu g=\mathrm i\sum_j s_j k_{j,\mu} a_j$. With $B=\bar g^{-1}(g-\bar g)$ expand the inverse as $(1-B+B^2)\bar g^{-1}$ and the volume as

$$
1+\tfrac12\operatorname{tr}B+\tfrac18(\operatorname{tr}B)^2-\tfrac14\operatorname{tr}(B^2).
$$

These degrees suffice because the two connections each carry a differentiated field. Read the $s_1s_2s_3s_4$ coefficient for the contact. For $J_{ij}$ keep legs $i,j$ and add one symmetric test tensor at momentum $-k_i-k_j$. Extract the cubic coefficient for each component, halving the result for off-diagonal symmetric tests. The three squared exchange momenta are $-4,2,2$ in table order. Trace reversal gives the three signed entries. Setting the first leg to a pure displacement tests cancellation in the full sum. The value $9/4$ precedes the packet integral and the factor $\mathrm i\gamma$ in (2.3).

## Two checks on the calibration

**A fixed list.** In (K.5), split the integral of the product of the two identical unit-integral switches at equal times. Symmetry gives the diagonal factor $1/2$. Invert the two oriented blocks with the indicated row ordering. At fixed rank, setting $r=0$ in the three comparison exponents in K.4 gives −20, −20 and −15. Then repeat at $r=1/25$ and check that all remain negative. Recomputing the inverse after dropping a packet can change the fit.

**Measured cumulants.** Proposition 12 gives the absolute signed errors of second and scaled third cumulants. Converting three indices to Euclidean norms and applying three record maps can cost $P^{3(10+15)}$. The larger error exponent is then $-1240+75=-1165$ before the small rank losses. Check the mark hypotheses in K.1 and the growing-rank propagation in K.4 separately. No bound on a Monte Carlo sample size follows.

## How to audit the normalization

In Section 3 check that the section constraint sees spins alone. Inserting the stationary lift in all external slots and the private inverse on the internal line accounts for all three private exchanges in the reduced fourth vertex. When testing the detector, a spin end annihilates the private inclusion. In Section 8 the operation $\operatorname{Pol}$ averages the four placements of the mask in the contact. For a pair product each split appears eight times in 24 permutations. The second factor in $6=3\cdot 2$ comes from the mixed prediction and error term. The same polarization appears in (H.7).

Keep the four distinct label assignments separate up to equation (8.12). Its bound still contains $K_AK_B$. This allows Corollary 27 to use the boundary argument with the actual driven budget before deriving its upper bound.

## Tests that distinguish the claims

1. Repeat the open-angle swap with an unrestricted test column. Deleting the open rows before transposition breaks the identity on the small stellar subdivision.
2. In the last strip estimate replace the graph gain by a global gradient norm. The remaining error is then allowed to grow. A vanishing boundary trace by itself is insufficient.
3. In the finite example of Section 4, the residue vanishes but the scaled fourth tends to −1/2. Agreement between two strengths alone cannot identify the Einstein value.
4. In the calibration rule differentiate the entire polynomial, including the half-step argument. A misplaced extra factor can pass endpoint checks. The replay also checks an interior value of the parameter.
5. Hold the calibration fixed while varying the weak strength. Changing the detector separately at each strength tests a different statement.
6. Restrict a calibrated detector to a shorter list, then compare with fitting again on the shorter list. The latter can change the reading of a shared packet. Also check that the separated-packet limit is taken only after undoing the projection. Small spectral tails can spoil exact angular separation.

In test 3 the angle-shift program integrates the example with a product rule exact through degree three in each active variable. For variance $v$ place mass $v/[2(1+v)^2]$ at each of $\pm(1+v)$ and the remaining mass at zero. Vanishing odd moments and the second moment $v$ prove the rule.

## Additional exact checks

The following block supplements the twenty archived programs. Paste it into Julia 1.12.3, or save the block as `review.jl` and run `julia --startup-file=no --check-bounds=yes review.jl`. Expect **138 passes** in nine groups of 42, 18, 20, 8, 24, 3, 12, 5 and 6. The first four cover the two-strength formula, pair splitting, the parent walls and free graph. The reflected sign average is an algebraic control only. No repeated-packet limit is used. The remaining groups check the fixed mean with a scalar polynomial, four distinct duals, the transverse record example and parts of the three proof checks above. They cannot establish genericity, uniform signed errors or asymptotic decay.

~~~julia
using Test, LinearAlgebra

@testset "Two strengths and reflected slots" begin
    for (c1, c2) in ((1//2, 3//2), (2//1, 1//4)), p in (-3, 0, 5), f in (-2, 1)
        D1, D2 = p/c1 + f, p/c2 + f
        @test (D1-D2)/(inv(c1)-inv(c2)) == p
        @test (c1*D1-c2*D2)/(c1-c2) == f
    end
    for mu in ([-2, 1], [2, -3], [1, 1]), s in (-1, 1)
        W = [-im*s*(a-b) for a in mu, b in mu]
        z = [1-im, 1+im] .* (1//2)
        mixed = transpose(z)*W*conj(z)
        @test mixed == s*(mu[2]-mu[1])
        @test transpose([1, 2])*W*[1, 2] == 0
        row = [2+im, -1+3im]
        @test transpose(row)*conj(row) + 2*mixed^2 == sum(abs2, row) + 2*abs2(mixed)
    end
end

@testset "Splitting a pair correction" begin
    for t in (0//1, 1//3, 1//1), skew in (-2, 0, 3)
        w, u = 2+im, 1-2im
        d1, d2 = -w*(1//2)+skew, -w*(1//2)-skew
        @test w + t*(d1+d2) == (1-t)*w
        B(x) = u + x*(2*d1+3*d2)
        H(x) = x*B(x/2)
        step = 1//7
        @test (H(t+step)-H(t-step))/(2*step) == B(t)
    end
end

@testset "The two unperturbed parents" begin
    for (base, volume, lower) in (([0 1 2; 1 2 0; 2 0 1], 9, [15,114,297]),
                                  ([2 2 1; 0 0 2; 1 -1 0], 8, [15,7,124]))
        basis = Rational{BigInt}.(base)
        @test abs(det(basis)) == volume
        normals = volume .* transpose(inv(basis))
        for m in 1:7
            a = normals * [Int((m >> i) & 1) for i in 0:2]
            margin = minimum(36*dot(a,collect(v))^2 - dot(a,a)
                for v in Iterators.product((-1,1),(-1,1),(-1,1)))
            @test margin >= lower[count_ones(m)]
        end
        # Bound (1 + 6 sqrt(3)) sqrt(3) by 20.
        @test 400*sum(abs2,normals) < (64*volume)^2
    end
    @test 100^2 < 3*58^2
    @test 5*100^2 < 238^2
end

@testset "Free cap and loss margins" begin
    ell, lambda = big(1)//100, big(3107)//1000
    alpha, beta = 1361//2000, 2721//4000
    @test 3//2*(inv(lambda-1)+inv(2lambda-1)) < 1
    @test (1733//1000)^2 > 3 && (1415//1000)^2 > 2
    C = ((1+ell+ell^2)*lambda+(1+ell*(1415//1000))^2)/2
    @test (1-ell*(1733//1000))^2 - alpha^2*C > 1//1250
    @test 17//25 < beta < alpha
    @test -6 + 15*(1-beta) == -963//800
    @test -6 + 15*(1-beta) + 1//2 == -563//800
    power = -1//2 + 3//100
    @test (power + 1//5)/2 == -27//200
    @test power + 1//5 == -27//100
end

@testset "Holding one mean fixed" begin
    for σ in (2//1, 7//3), δ in (0, 2, -3), e in (0, 1), f in (1, 3)
        u = δ/σ
        B = f-2*e*u
        s(t) = -u*t-B*t^2/(2σ)
        w(t) = 5t^4//24 + (σ+e*t)*s(t)^2/2 + (δ*t+f*t^2//2)*s(t)
        @test w(-2)-4w(-1)+6w(0)-4w(1)+w(2) == 5-3B^2/σ
    end
end
@testset "Four distinct duals" begin
    for l in ((2,-1,3,4), (1,2,0,5), (-1,2,-1,1))
        total = 0//1
        for x in Iterators.product(ntuple(_ -> (-1,1),4)...)
            g = sum(l .* x)
            total += sum(l[i]*g^3*prod(x[j] for j in 1:4 if j != i) for i in 1:4)//(16*24)
        end
        @test total == prod(l)
    end
end
@testset "Record alone or transverse information" begin
    # Exact means on five independent signs. The four readings are x[1:4].
    states = collect(Iterators.product(ntuple(_ -> (-1,1),5)...))
    avg(f) = sum(f(x) for x in states) / (32//1)
    for δ in (1//4, 1//10), c in (0,1)
        q(x) = x[5] + δ*(x[5]^2 + c*(x[1]*x[2]+x[3]*x[4]))
        u(x) = q(x)-avg(q)
        Σ = avg(x -> u(x)^2)
        B(i,j) = avg(x -> u(x)*x[i]*x[j])
        @test Σ == 1+2c^2*δ^2
        @test all(avg(x -> u(x)*x[i]) == 0 for i in 1:4)
        @test -(B(1,2)*B(3,4)+B(1,3)*B(2,4)+B(1,4)*B(2,3))/(δ^2*Σ) ==
              -c^2/(1+2c^2*δ^2)
    end
end
@testset "Missing triangle and moving solution" begin
    for (i,j,k) in (([1,0],[0,1],[2,-3]), ([1,2],[3,1],[-1,4]),
                    ([3,1],[1,2],[-1,4]))
        solve(u,v,a,b) = transpose(hcat(u,v) .// 1) \ [a,b]
        function area(a,b)
            x,y,z = solve(i,j,a,b), solve(j,k,b,2), solve(k,i,2,a)
            det(hcat(y-x,z-x))
        end
        @test area(1,1)-area(1,0)-area(0,1)+area(0,0) == 2/det(hcat(i,j) .// 1)
    end
    H, R = Diagonal([0,2]), Diagonal([0,1//2])
    d, j, w = [5,7], [2,3], [0,4]
    row(t) = j + 2t*w + t^2*H*d
    exch(t) = 3*dot(row(t),R*row(t))
    u(t) = exch(t) - 3t^4*dot(d,H*d) - 12t^3*dot(w,d)
    @test all(u(t)==exch(0)+12t*dot(j,R*w)+6t^2*(21+2dot(w,R*w)) for t in -3:3)
    @test dot(j,d) == 31 && dot(j,R*H*d) == 21
end
@testset "Bilinear exchange and positive loss" begin
    a = 2//1 + im
    z = (1+2im)/a
    @test real((1+2im)*conj(z)) == 2abs2(z)
    @test real((1+2im)*z) != 2abs2(z)
    @test a*conj(z) != conj(a*z)
    power = -1//2 + 3//100
    @test (power + 1//5)/2 == -27//200
    @test power + 1//5 == -27//100
    @test -14 + 2*(-963//800) + 15*(2721//4000) < 0
end
~~~

## Provenance

The arguments and tests above require only this paper and the companion files. The identifiers below locate the underlying research notes for historical comparison.

The one-return verification corresponds to research revision `b50ee97137b91809f60ff88b2a107e5f1237dcf0`. Its analytical notes cover the mesh (R2196), inverse and transmission (R2197–98), frequency and interior comparison (R2200–01), exterior fields and transport (R2203–04, R2206), volume and decay (R2207, R2209), signed localization (R2211), measurements and uniform calibration (R2212, R2214).

The fixed-mean calculation and distinct-packet ambiguity come from R2223 at `a4cdac851b1ab39739de13c7d4df7bdfb6fa300a`. R2227 at `a3c45a2b5b02348c43a35938d94704af2152d37b` gives the polynomial stability argument and the transverse counterexample. Both concern a single region. The manuscript and this guide include the derivations and controls needed to review them.

The original mathematical source snapshot is `f3d5608bbb78ca3c62ffb961151ede628caee559` of the separate research repository under `experiments/113-bulk-tensors/`. The source identifiers through R2177 refer to that snapshot. The public papers repository has its own Git history.

- **Normalization and experiment.** R1889 §4 and R1892 §5 give the pointwise example and its passage to smooth packets. R1889 (2), R1892 (2) and R2056 (2) specify the Einstein kernel and packet factors. R2065 (1)–(2) prescribes the two-quadrature phase. R2077 (1) fixes the nonlinear deficit reading. R2153 §1 specifies the area histories. R2161 §§1–2 sets the fine scales and prepared band.
- **From the geometric phase to the exchange.** R840 §1 and R879 fix the pole and seam conventions. R881 supplies the infinitesimal reconstruction and R982 §3 the angle identity. R1866 §§1–3 treat the nonlinear Regge action and R1881 the private elimination and straight coordinates. R1041 and R1889 §§2–3 give the periodic kernel and quotient calculation. R1132 and R2057 supply the moving-star and corrected-leg cancellations. R2056 §§3–4 and R2101 §§4–5 motivate the transmitted factors and replacement bounds. D.4 keeps the required linear comparison explicit.
- **Interior and exterior.** R2105 supplies the interior comparison in the earlier scaling. R2161 (2)–(3) rechecks the powers for the fine family. R2162–66 treat the displacement terms and the driven source. R2167 (2) fixes the signed first-derivative density. R2168–71 concern the cap strips, flux and interior localization. R2171 (11) gives the last integral.
- **Future surface.** R982 §3 gives the area-angle reciprocity argument. R2143 §4 and R2144 §3 concern the matched lift and clamp. R2172 (2)–(15) are the basis for Sections 5–6. The article uses ρ for the strip width to distinguish it from the weak weight b.
- **Measurement.** R2155 §6 supplies the finite model. R2173 (1)–(10) treats the nonlinear detector at the fine scales. R2174 (3a), (6)–(8) supplies the dual construction and the finite transport proof. R2175 (2)–(6) gives the growing space and oriented calibration in Theorem 3. The paper uses one fixed window per side.
