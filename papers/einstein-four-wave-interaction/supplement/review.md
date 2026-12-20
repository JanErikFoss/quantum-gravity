# Guide for mathematical review

[Paper overview](../README.md) · [Computational controls](README.md)

The claim to audit is Theorems 1–3 for the **same** prepared family at $d=14$. The state, spin norm, real counting integral and spin apertures are specified. Independent review of the proof is pending. The research register numbers at the end give provenance.

Start with page 1 and the proof guide on page 18 of the [manuscript](../recovering-the-einstein-four-wave-interaction-in-lorentzian-eprl-spin-foams.pdf). To check for circular reasoning, read the second line of (J.4) first. Its right side may use polynomial growth of the driven field and the lower bound on its budget. The improved upper bound must come afterwards.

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

## Which claims depend on which estimates?

| Claim | What the paper derives | What needs an independent check in the EPRL family |
| --- | --- | --- |
| Lemmas 5–7 | A common test gives a weak equation through the future. Tangential curvature and two normal primitives recover a strain with a small error. | Match the geometric tests on both copies, check the signed open angles and justify a single displacement extension across the graph. |
| Boundary estimate (3.3) | Reinstating the full Einstein cubic controls the boundary pairing at absolute precision. | Estimates 1–3, especially the linear waves and finite response at the finer scales, the spin mask, simultaneous angular gains and the graph work estimate. |
| Theorem 2 and Corollary 8 | The private exchange decays and the common product leaves a pole and a finite term. | Estimate 4, including absolute errors after empty normalization, the projected detector residual through the exterior and the private force with both detector Hessians present. |
| Theorem 1 | The mixed derivative at fixed mean equals the subtracted statistic (7.8) up to an absolute error of order $P^{-510}$ with slack. | Verify the finite identity (7.11), then the uniform moment bounds from B.2 and K.1. Only the comparison in (7.12) has that rate. |
| Proposition 9 | At tree order a quadratic and cubic change of each reading cancels the common product and preserves the complementary interaction. | Check the full two-sign covariance matrix for overlapping windows. Each dual uses both signs locally. The coefficients are calibrated with both histories. |
| Theorem 3 | A single detector on each mesh accepts any fixed smooth packet list. A spectral projection is used only on the correction. | Estimate 5, especially the operator norm of each oriented response block, the record norm and stability of the signed calibration at growing rank. |
| Repeated packet (below) | For a reflected list the three splits give a sum of squares. A projected timing response would force a divergent scaled fourth. | Prove that response at positive strength and check the separate bounds for repeated directions. Angular separation excludes this test from Theorem 1. |
| Moving the output (below) | In the Gaussian example the even difference measures the variance of the relative record. | Applying it to a spin foam needs the paired free covariances, negligible wave–record contractions, the connected remainder and the actual cut metric. |

## From the original reading to the two positive results

1. In (7.10), include the term subtracting the empty mean. The formal source has derivative $-v_i$ at zero. Translate it before completing the square. In (7.11) use transposes throughout, including for signed complex moments. Test nonzero mixed covariance and a nonconstant covariance in the source. Both are present in the first new test set below.
2. In (7.12) the three error exponents are $700-1210$, $10-810-110+400$ and $10+800-1320$. Each is −510. A calibration at one strength would not supply the needed estimate at all strengths. Use the primitive bounds of Proposition 12 directly. The row statistic uses both spin arrays and may involve interior spins.
3. A polynomial of the unscaled common record with identity derivative adds only a Hessian acting on two zero common legs in the third tree. A new record with the same first derivative can give a different fourth if it uses transverse information. For a finite example let $q,x_1,\dots,x_4$ be independent signs. For $\delta>0$ hold the mean of $q+\delta(q^2+c(x_1x_2+x_3x_4))$ fixed. The mean shift is $\delta$, the variance $1+2c^2\delta^2$, the two nonzero distinct pair rows $c\delta$ and the mixed covariances zero. The unscaled identity behind (7.11) gives a fourth derivative of $-c^2\delta^2/(1+2c^2\delta^2)$. Dividing by $\delta^2$ distinguishes $c=0$ from $c=1$ in the limit. This is a counterexample to inferring invariance from first derivatives alone in a general signed problem. It uses no EPRL dynamics.
4. Equation (8.7) instead changes the readings and leaves the original generating function intact. Count four choices of slot and six assignments. The sign average tests this coefficient with distinct indices. Claiming uniqueness or substituting the fitted readings into (7.10) would change the question.

## Three points to challenge in the proofs

- **Branch selection, Lemma 11.** Check that a last edge admits a higher neighbor or past tetrahedron, including parents where the edge is several steps long. For a missing link triangle the mixed coefficient on a boundary edge survives even when the edge basis reverses orientation. The test uses independent heights within a single colored star. It gives a generic palette for fixed nonzero $\gamma$ and the stated apertures. It supplies no contour information outside them.
- **Moving solution, Proposition 25.** In the undivided polynomial $U(s)$ test the cubic and quartic cancellations before the quadratic one. In the latter $J'{}^\top RHd$ can differ from $J'{}^\top d$. The two-dimensional check below gives 21 and 31 respectively. Only after the projection estimate may the difference be dropped in the limit.
- **Boundary loss, Corollary 27.** Apply (6.7) with $K_AK_B=D^{3/2}p_B$ to both lines of (J.4). Each pair must be internally separated. The second test repeats the pair and conjugates the final response alone. Replacing $H_{\rm r}\bar z$ by $\overline{H_{\rm r}z}$ or inferring the complex exchange from positivity alone fails even on a complex scalar.

## Where the Einstein interaction enters

Proposition 24 proves item 1 of Estimate 1. Four steps connect the spin derivatives to the finite-region calculation.

1. **Local spin phase, C.1.** Start with the normalized wedge on the oriented geometric branch. Check the boost sign against the boundary fan in Lemma 20. Vary matching lengths while allowing nonzero spin gradients. In straight coordinates the edge sample is linear, so differentiating the matched action gives the metric vertices without additional derivatives of the sample. Verify the unrestricted spin row separately by differentiating the gradient.
2. **Regular exchange, C.2.** Check the zero-frequency kernel and the order of the two cubic currents on the displacement directions. Inverting on six metric directions requires a non-null pair sum. In transferring the inverse to a finite region, test the multiplier as well as the field at the buffer. A small residual there is insufficient without a bound on the finite inverse.
3. **Linear waves, D.4–D.5 and E.1.** The causal sine response fixes the packet factors once the two linear predictions are supplied. Test those predictions and the incident error bounds on the actual prepared solves. A weak pairing with smooth metric tests alone cannot justify replacing the waves in the contact.
4. **Remainders, E.2–E.3 and H.2.** Check the phase column of (E.2), the reciprocal response, the narrow frequency strips and the exterior drive for both masks. The proof needs these estimates for the same family. A non-null principal pair does not preclude a nearly null remainder.

For items 2 and 3 follow the corrected drive from H.4 through J.4. The state and the signed normalization require separate arguments in A, B and K.1.

## Quantitative checks

The following checks isolate steps at which the verification for this family could fail.

### Exterior loss and strip bounds

For the corrected exterior drive $g$ of (H.5), suppose $P_0=\operatorname{Re}H_0\ge 0$ in real coordinates. Take $E_g=\|P_0^{1/2} R_0g\|_2$ and $p_B=E_g+D^{1/5}$. If the driven real-part identity and directional estimate yield

$$
E_g^2\lesssim 1+D^{2/5}(E_g+D^{1/5}),
$$

then the quadratic inequality gives $E_g\lesssim D^{2/5}$. With $K_A=\sqrt h\,D$ one gets $K_AK_B\lesssim D^{19/10}$. A bound $D^{-11/10}K_AK_B$ still allows growth as $D^{4/5}$. Check both angular gains in the interior, including two derivatives contracting a single tensor and derivatives of the mask. The strip gain $\sqrt{\rho/D}$ in Estimate 2 requires control at a graph. Bounds on horizontal slices alone do not imply it.

**Bound used in Appendix J.** Use the corrected drive of (H.5), with the nonspin stationary lift in the full loss norm. Keep $p_B=E_g+D^{1/5}$ through the boundary proof. With $\rho=D^{1/100}$ the signed volume is bounded by $D^{-1/2}\rho^3 p_B$ up to slack. On the same pair, conjugate only the last retained slot. Keep $H_{\rm r}\bar z$ in the acceleration term. The small errors in (J.1)–(J.3) give

$$
E_g^2\lesssim D^{-47/100}(E_g+D^{1/5}).
$$

Absorption yields $E_g\lesssim D^{-27/200}$, then a complex cross pairing of size $\lesssim D^{-27/100}$. An order-one replacement of the incoming remainder would prevent this deduction. A counterexample to the ordered conjugate estimate would also invalidate it. The uniform estimate rests on the analytical argument in the manuscript.

### Extension across the final cap

Use mesh coordinates and the strain $\mathcal S$ of Section 4. Suppose $C_e=\mathcal S w+B^0+E'$ on a patch through the future, with $\|E'\|_2\lesssim p$. Suppose $hT(hY)$ differs inside from $B^0+\mathcal S V_c$ by $O(p)$ up to slack. If $w-V_c$ continues across the graph with $H^1$ norm $\lesssim p$ in a unit exterior collar, taper it to zero there. The tapered strain has exterior norm $\lesssim p$ since the taper derivative is bounded. Subtract it from $C_e$, which vanishes outside. The result differs from the zero extension of $hT(hY)$ by $\lesssim p$. If $C_e-\psi*C_e$ also equals a global strain plus an error of this size, Estimate 3, item 3, follows. This requires a compatible displacement over the patch. Independent facetwise rigid motions do not supply one.

### Local detector force and frequency estimates

For Estimate 4, item 3, consider the periodic spin Schur Hessian $L_s$ with weak cost. Let $G$ span the internal motions and ten integrated metric columns on a smooth low-momentum chart. Choose a complementary frame $B$ orthogonal to $G$ in the spin metric. For a smooth cutoff $\lambda$ supported on this chart and equal to one near zero, test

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

## The continuum target and separate controls

### Nonzero continuum target

For the right-angle table in Section 2, the two factors of $\mathrm i$ from Fourier differentiation give a minus sign. To reproduce both rows by hand, insert $g=\bar g+\sum_j s_j a_j$ in the density in Section 4. Work with commuting variables satisfying $s_j^2=0$, setting $\partial_\mu g=\mathrm i\sum_j s_j k_{j,\mu} a_j$. With $B=\bar g^{-1}(g-\bar g)$ expand the inverse as $(1-B+B^2)\bar g^{-1}$ and the volume as

$$
1+\tfrac12\operatorname{tr}B+\tfrac18(\operatorname{tr}B)^2-\tfrac14\operatorname{tr}(B^2).
$$

These degrees suffice because the two connections each carry a differentiated field. Read the $s_1s_2s_3s_4$ coefficient for the contact. For $J_{ij}$ keep legs $i,j$ and add one symmetric test tensor at momentum $-k_i-k_j$. Extract the cubic coefficient for each component, halving the result for off-diagonal symmetric tests. The three squared exchange momenta are $-4,2,2$ in table order. Trace reversal gives the three signed entries. Setting the first leg to a pure displacement tests cancellation in the full sum. The value $9/4$ precedes the packet integral and the factor $\mathrm i\gamma$ in (2.3).

### A repeated packet under reflection

This conditional test lies outside the separated-packet theorem. Consider $X,X,X^\circ,X^\circ$, where $\circ$ reflects the ket onto the conjugate bra. Suppose reflection conjugates the rows in (7.1) in a real common frame. Then $W_{X^\circ X^\circ}=\overline{W_{XX}}$ and $W_{X X^\circ}$ is real by symmetry. The three bilinear splits at $b>0$ give

$$
S_L(b)=\|W_{XX}(b)\|^2+2\|W_{X X^\circ}(b)\|^2 .
$$

Let $X_{\rm e},X_{\rm l}$ read one ket profile with zero area powers using two real unit-integral windows with different first moments $\mu_a=\int u\chi_a(u)\,du$. Set $r_{\rm t}=hT/(MD)$. Suppose a real unit common direction $e_L$ and fixed real $\Lambda\ne0$ satisfy the additional dynamical condition

$$
e_L^\top W_{X_a X_j^\circ}(b)
=-\mathrm i r_{\rm t}(\mu_a-\mu_j)\Lambda+o(r_{\rm t}),
\qquad a,j\in\{\mathrm e,\mathrm l\}.
$$

For $X=(X_{\rm e}+\mathrm i X_{\rm l})/(1+\mathrm i)$, conjugating the bra coefficients gives $r_{\rm t}(\mu_{\rm l}-\mu_{\rm e})\Lambda+o(r_{\rm t})$. Real coefficients cancel the signal. Assume (7.5) for this list, with contacts inside the braces, pair forces and inverse on the complement bounded respectively by $P^{32},P^{19},P^{20}$ up to slack. These bounds need a separate proof for repeated directions. The terms outside the common exchange then cost at most $P^{10+38+20}$ up to slack after scaling. Reflection makes the fourth real, so for some $c_0>0$ and large $L$,

$$
\frac{J}{h^2}\kappa_4(X,X,X^\circ,X^\circ)
\ge c_0\frac{r_{\rm t}^2}{b h^2}\asymp P^{100-5/(d+1)} .
$$

Neither the timing condition nor this conditional divergence settles (7.6).

### What would prove transmission through an extra region?

Keep four separated readings in the first region. Suppose the original and extended experiments both admit (1.2) with the same $\mathcal E,h,b_0$ and respective pairings $S_{1,L},S_{2,L}$. Subtract the expansions and apply the two-strength argument of Corollary 8 to the difference. The scaled fourth is unchanged up to $o(1)$ at two distinct fixed strengths exactly when

$$
(S_{2,L}-S_{1,L})(0)=o(b_0h^2),\qquad
(S_{2,L}'-S_{1,L}')(0)=o(h^2).
$$

A common bias can persist. The second expansion needs a new argument because the former output now carries internal motions.

For a candidate second experiment, R2188 §§1–4 in research commit `7f2c9e91f8347ac5b4de0ac1ec1e70acf0921e73` treats the original four separated readings inside the first region. It uses the same preparation and incident normalization, both layer clamps, equal bulk strain coefficients and independent layer costs. The interface spin is summed once on each history. Both costs count it. The joint geometry, clearance, collar estimates, chart compatibility and signed errors for both experiments require independent verification.

In the joined problem let $V_s,V_a$ be orthonormal in the combined spin metric $\mathcal W$ and span the joint and relative motions of the cut and output. Write $V=(V_s,V_a)$. Use (7.7) with $M_e=b\sqrt J(\mathcal W V e)^\top u$ in the joined spin coordinates $u$. With the two blocks of measured rows, test the numerator $\sum_{ij|kl}\sum_{\alpha=s,a}\widehat W_{\alpha,ij}^\top\widehat W_{\alpha,kl}$. Each region uses its own signed empty normalization. Apply (7.9) to the difference of the two quotients.

A crucial distinction is that the earlier layer costs need not stay quadratic in the joint coordinates. For weak cost $Jb\Phi$ in the negative exponent, replace $T_3$ in the joined pair force by $T_3-b\Phi^{(3)}$. Differentiating the rows at zero includes the explicit derivative $-\Phi^{(3)}$ as well as the derivatives of both legs. Dropping that term can change the finite part after division by $b$. Retain the strong fourth contact when eliminating the private displacements. Tests at positive strength avoid extrapolating a signed integral to zero.

The separate research check `julia --check-bounds=yes joined_radiation_check.jl` under `experiments/113-bulk-tensors/` at that commit exercises these signs, motion frames and scale powers in 90 assertions. It supplies no estimate of the actual discrepancy. Theorems 1–3 require only the original region.

### Moving the output in a Gaussian model

This separate control explains why a shared final label matters. On two histories use $Z,\bar Z$ for a centered circular Gaussian four-vector of unit covariance. Let $(R_+,R_-)$ be a centered real Gaussian pair of bounded variances, independent of $Z$. Rotate the component pairs $(1,3),(2,4)$ by $thR_\pm/\sqrt J$ with the same orientation. Let $K(t)$ be the fourth cumulant in slots $1^+,2^+,3^-,4^-$ times $J/h^2$. Conditional on the records, only the split $13|24$ contributes. Both covariances are the sine of the relative angle, up to a common sign. Subtract the disconnected products and use the bounded Gaussian moments to get

$$
\frac{K(1)+K(-1)-2K(0)}2=\frac J{h^2}\operatorname{Var}\!\left(\sin\frac{h(R_+-R_-)}{\sqrt J}\right)
=\operatorname{Var}(R_+-R_-)+o(1).
$$

At a shared output the two records coincide. At an internal cut take $R_\pm=k^\top x_\pm$ with cost $\tfrac c2\sum_\pm x_\pm^\top Hx_\pm$, $H>0$, plus terms depending only on the sum $x_++x_-$ and the new output. Then $(x_+-x_-)/\sqrt2$ has covariance $(cH)^{-1}$, so the test gives $2k^\top H^{-1}k/c+o(1)$. This identity alone cannot determine the unrotated interaction on a joined foam.

## Two checks on the calibration

**A fixed list.** The algebra in Proposition 9 works for any invertible finite witness matrix with the stated dual identities. For independent profiles let $N$ be the positive definite free Gram. If the ordered block is $H_{ij}=N_{ij}\int_{u<v}\chi_i(v)\chi_j(u)\,du\,dv$ with real windows of integral one, then $H+H^*=N$ by exchanging the time variables. Thus its least singular value is at least $\lambda_{\min}(N)/2$. An asymptotically triangular response with this block, a transposed Gram on the other diagonal and a bounded off-diagonal block has bounded inverse. The fixed-list strength comparison uses the proof of Theorem 3 at rank exponent zero. Its three error exponents are −20, −20 and −15. Recomputing the inverse after removing a packet may change the resulting detector.

**Measured cumulants.** Proposition 12 gives the absolute signed errors of second and scaled third cumulants. Converting three indices to Euclidean norms and applying three record maps can cost $P^{3(10+15)}$. The larger error exponent is then $-1240+75=-1165$ before the small rank losses. Check the mark hypotheses in K.1 and the growing-rank propagation in K.4 separately. No bound on a Monte Carlo sample size follows.

## How to audit the normalization

In Section 3 check that the section constraint sees spins alone. Inserting the stationary lift in all external slots and the private inverse on the internal line accounts for all three private exchanges in the reduced fourth vertex. When testing the detector, a spin end annihilates the private inclusion. In Section 4 the operation $\operatorname{Pol}$ averages the four placements of the mask in the contact. For a pair product each split appears eight times in 24 permutations. The second factor in $6=3\cdot 2$ comes from the mixed prediction and error term. The same polarization appears in (H.7).

Keep the four distinct label assignments separate up to equation (6.7). Its bound still contains $K_AK_B$. This allows Corollary 27 to use the boundary argument with the actual driven budget before deriving its upper bound.

## Tests that distinguish the claims

1. Repeat the open-angle swap with an unrestricted test column. Deleting the open rows before transposition breaks the identity on the small stellar subdivision.
2. In the last strip estimate replace the graph gain by a global gradient norm. The remaining error is then allowed to grow. A vanishing boundary trace by itself is insufficient.
3. In the finite example of Section 7, the residue vanishes but the scaled fourth tends to −1/2. Agreement between two strengths alone cannot identify the Einstein value.
4. In the calibration rule differentiate the entire polynomial, including the half-step argument. A misplaced extra factor can pass endpoint checks. The replay also checks an interior value of the parameter.
5. Hold the calibration fixed while varying the weak strength. Changing the detector separately at each strength tests a different statement.
6. Restrict a calibrated detector to a shorter list, then compare with fitting again on the shorter list. The latter can change the reading of a shared packet. Also check that the separated-packet limit is taken only after undoing the projection. Small spectral tails can spoil exact angular separation.

In test 3 the angle-shift program integrates the example with a product rule exact through degree three in each active variable. For variance $v$ place mass $v/[2(1+v)^2]$ at each of $\pm(1+v)$ and the remaining mass at zero. Vanishing odd moments and the second moment $v$ prove the rule.

## Additional exact checks

The following block supplements the twenty archived programs. Paste it into Julia 1.12.3, or save the block as `review.jl` and run `julia --startup-file=no --check-bounds=yes review.jl`. Expect **138 passes** in nine groups of 42, 18, 20, 8, 24, 3, 12, 5 and 6. The first four cover the two-strength and reflection formulas, timing, pair splitting, the parent walls and free graph. The remaining groups check the fixed mean with a scalar polynomial, four distinct duals, the transverse record example and parts of the three proof checks above. They cannot establish genericity, uniform signed errors or asymptotic decay.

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

## Research provenance

The fixed-mean identity and four distinct slots are developed in R2223, research commit `a4cdac851b1ab39739de13c7d4df7bdfb6fa300a`, building on the elimination in R2072 for a different return. The polynomial stability argument is given directly in Section 7.3. The two-constraint analysis in R2225, research commit `df9bb323b854f92eb9f7682592ace44f8c7503de`, concerns a change of filling in a separate experiment. Its extra hypotheses and records are outside Theorem 1.

The one-return verification corresponds to research revision `b50ee97137b91809f60ff88b2a107e5f1237dcf0`. Its analytical notes cover the mesh (R2196), inverse and transmission (R2197–98), frequency and interior comparison (R2200–01), exterior fields and transport (R2203–04, R2206), volume and decay (R2207, R2209), signed localization (R2211), measurements and uniform calibration (R2212, R2214). All are included as mathematical arguments in the manuscript. The research checkout is unnecessary for reviewing that chain. The extra-region and time-window notes below concern other experiments.

The original mathematical source snapshot is `f3d5608bbb78ca3c62ffb961151ede628caee559` of the separate research repository under `experiments/113-bulk-tensors/`. The source identifiers through R2177 refer to that snapshot. The public papers repository has its own Git history.

- **Normalization and experiment.** R1889 §4 and R1892 §5 give the pointwise example and its passage to smooth packets. R1889 (2), R1892 (2) and R2056 (2) specify the Einstein kernel and packet factors. R2065 (1)–(2) prescribes the two-quadrature phase. R2077 (1) fixes the nonlinear deficit reading. R2153 §1 specifies the area histories. R2161 §§1–2 sets the fine scales and prepared band.
- **From the geometric phase to the exchange.** R840 §1 and R879 fix the pole and seam conventions. R881 supplies the infinitesimal reconstruction and R982 §3 the angle identity. R1866 §§1–3 treat the nonlinear Regge action and R1881 the private elimination and straight coordinates. R1041 and R1889 §§2–3 give the periodic kernel and quotient calculation. R1132 and R2057 supply the moving-star and corrected-leg cancellations. R2056 §§3–4 and R2101 §§4–5 motivate the transmitted factors and replacement bounds. D.4 keeps the required linear comparison explicit.
- **Interior and exterior.** R2105 supplies the interior comparison in the earlier scaling. R2161 (2)–(3) rechecks the powers for the fine family. R2162–66 treat the displacement terms and the driven source. R2167 (2) fixes the signed first-derivative density. R2168–71 concern the cap strips, flux and interior localization. R2171 (11) gives the last integral.
- **Future surface.** R982 §3 gives the area-angle reciprocity argument. R2143 §4 and R2144 §3 concern the matched lift and clamp. R2172 (2)–(15) are the basis for Sections 5–6. The article uses ρ for the strip width to distinguish it from the weak weight b.
- **Measurement.** R2155 §6 supplies the finite model. R2173 (1)–(10) treats the nonlinear detector at the fine scales. R2174 (3a), (6)–(8) supplies the dual construction and the finite transport proof. R2175 (2)–(6) gives the growing space and oriented calibration in Theorem 3. The paper uses one fixed window per side.
- **Changing the final surface.** R2177 (2)–(6) motivates the Gaussian control in this guide. Its cut record is $R=\sqrt{b_0/J}(j_f-Js_{0,f})$. The difference sector of the doubled minimum cost has precision $c(A+D)$ in the notation of that study. The example uses $H=A+D$ and $k$ equal to the spin-ratio derivative. For a shared output the two records are identical. At an internal cut they are separately summed. The full claim requires simultaneous geometry of the two slabs and absolute estimates at all three rotation settings. Only the Gaussian calculation is used here. R2176 changes the preparation using information from the whole stack and does not settle this test with the earlier factors held fixed.

**Later source checks.** Research commit `18a4521024408aa2c51c120e95649f9c1a746b47` records the earlier loss argument used in Corollary 27 as R2180 in `CORRECTED_DRIVE_LOSS.md`. Research commit `6a6c5811089d8d798fde4c22996a7842f9402d44` includes the later-layer analysis through R2181. R2178 separates two exchanges in the joined problem. R2179 concerns two choices of area standard on a repeated direction. R2181 tests the intrinsic response of one repeated packet to smooth relative displacements on the cut. These experiments are outside the separated-quartet comparison in Theorems 1–3. Their conclusions cannot be substituted into the two conditions of Corollary 8.

**Skew freedom and timing.** In research commit `176dd359e3e692567cbd5bc5e47feb369951fe52`, R2182 §2 gives the freedom to split a symmetric force between the slots of a pair. Proposition 9 retains this algebraic freedom. Theorem 3 fixes the symmetric split and does not rely on a choice of a moving laboratory. R2183 §§3–4 motivates the conditional timing example above. Its prediction involves an actual displacement gradient. The example assumes the projected row directly at the physical strength, so it needs no continuation of a measured amplitude to zero weight. The estimate of the remaining terms follows by multiplying the explicitly assumed powers. No conclusion for four separated directions follows from this example.

**Related two-slab tests.** R2185 in research commit `6be8eecb6c7bf5c869658ea32d49c04e23954e6b` finds a loss of transmission for a reflected difference of two time windows under its joint hypotheses. R2186 in `a8b1b88bb43b5ca172b99bb12d0a70d7af7feeb2` constructs a different reading using an equation of motion and the contact with the earlier readings, with one change per history at a known strength. Both concern a different experiment. Neither evaluates (7.6) for the original four separated packets.

Independent review should test the uniform estimates on the same refining family. The older calculation with h = L⁻⁴ has its own exterior problem. Theorem 3 concerns packet lists at fixed apparatus settings. The unmodified common exchange, physical choice of the apparatus and its behavior through an additional dynamical region remain separate problems.

### Changing all four time windows

Theorem 3 fixes one early and one late window. The following test concerns a separate extension with a fixed finite choice of time windows, at one **known** positive strength per mesh. It is useful because preservation under a window change and propagation through a new region are different tests.

For a check at tree order, write $S$ for the action in local coordinates centered at a nondegenerate stationary point, $X_i$ for reference readings and $v_j$ for constant directions. Suppose that $D_{v_j}X_i$ and $D_{v_j}D_{v_k}S$ are constant through degree two in the coordinates. For $N_j=-D_{v_j}S$, take the stationary value $G(t,u)$ of $S+\sum_i t_i X_i+\sum_j u_jN_j$. Stationarity in direction $v_j$ gives, at the sourced point,

$$
\partial_{u_j}G
=\sum_i t_i D_{v_j}X_i-\sum_k u_k D_{v_j}D_{v_k}S .
$$

The sourced displacement starts at first order. Thus the right side is linear up to terms of degree at least four. Every connected tree of order three or four containing a change $N_j$ vanishes, including repeated changes on the same side. Multilinearity preserves the fourth tree on replacing any subset of readings $X_i$ by $X_i+N_j$. The condition on the paired action derivatives controls the contacts between changes. A condition on the readings alone misses them.

R2187 in research commit `9b6ce2b070d6ba10a038b22e807f8108d368cbf9` gives a proposed realization. Check joint rank of the local reading and Hessian rows, uniform control of the right inverse for a fixed number of separated windows, locality and signed remainders. The construction permits a profile adjustment of order $h^2T$ up to slack. The operators can depend on the choice of windows. Under these extra hypotheses, the scaled fourth for the changed readings follows that of the reference apparatus up to $o(1)$ on each region separately. It inherits the calibrated value on the original region if Theorem 3 applies. This comparison alone cannot establish transmission of that value to the enlarged region or settle the unmodified detector test.

For this extension only, use the research revision above in `experiments/113-bulk-tensors/`. Run `julia --check-bounds=yes window_equation_check.jl` and `julia --check-bounds=yes window_products_check.jl` for 449 and 52 checks respectively. These fixtures test the finite algebra and powers. They are separate from the paper's companion and are unnecessary for Theorems 1–3.
