# What two stationary contributions can repair under refinement

[Manuscript](../README.md) · [Supplement](README.md)

These excerpts preserve original notation and historical cross-references. Commands and paths inside them refer to the originating workspace. SHA-256 covers the cited lines joined by LF without a final newline.

## SPINFOAM_SLAB_OVERLAPPING_REFINEMENT.md lines 2592-2665

Source file · output/SPINFOAM_SLAB_OVERLAPPING_REFINEMENT.md

SHA-256 · ae2562caf4e1ddce88d4526ce28f1a4703da1a20887628e00dbb202797f08d0a

````text
## 62. Interference constrained by the first derivative

Can a second fine contribution repair both the mean and the response? At the §61 reference point the answer is negative under a specific restriction. Keep the coarse contribution fixed, retain the principal fine contribution and allow additional fine terms with arbitrary complex weights and means but the same intrinsic log Hessian as the principal fine term. Require a nonzero total amplitude and invertible responses. This is a deliberately favorable test for interference through differences of means. The conditional contacts in §§55–59 do not establish any additional unconditional amplitude.

### Two contributions

Write A and B for coarse and fine principal spin response matrices and d for coarse minus fine principal mean. These are derivatives of the complex log amplitude in the same standardized source variables. The means include determinant and density derivatives obtained from the four axial samples per direction at both radii in §61. The norm of the fine gradient correction is 0.00174350 and the two numerical estimates differ by 2.23 × 10⁻¹³. For the coarse correction the corresponding numbers are 0.00023175 and 1.29 × 10⁻¹³.

Differentiating a log of a sum twice gives the weighted mean of the component log Hessians plus the weighted centered second moment of the component log gradients. Products use transpose. Complex weights pᵢ are component amplitudes divided by the total at zero source. Their derivatives are already accounted for by the centered moment.

With secondary fraction p, exact matching of the mean forces its separation from the fine principal mean to be d/p. The resulting response is B + wL where L = ddᵀ and w = (1−p)/p. For F = (W/‖W‖₂)⁻¹U with U an orthonormal basis of the 19 edge directions in area units, set

    K(C) = Fᵀ(C⁻¹−I)F,   D = K(B)−K(A),   H = B⁻¹,
    g = FᵀHd,   q = dᵀHd,   G = ggᵀ.
    K(B+wL)−K(A) = D−αG,   α = w/(1+qw).

By complex least squares the best α is ⟨G,D⟩/‖G‖² and the best w for spin agreement is c = −⟨L,B−A⟩/‖L‖². These norms and inner products are Hermitian Frobenius diagnostics. Keeping the spin discrepancy at or below baseline restricts w to |w−c| ≤ |c|. In the α plane this is a disk with center c/(1+2 Re(cq)) and radius equal to its center's modulus, since the denominator is positive here. Project the unconstrained α onto that disk. The resulting parameters avoid the inverse singularity.

| Choice at radius 0.05 | Relative edge precision discrepancy | Relative spin response discrepancy |
|---|---:|---:|
| Principal only | 21.4458% | 2.5287% |
| Match mean and optimize edge precision | 13.4772% | 3.2880% |
| Match mean and optimize spin response | 18.5678% | 2.2649% |
| Match mean and optimize edge precision without worsening spin response | 15.5347% | 2.5287% |

The edge optimum would require p ≈ 0.002798 − 0.000131i and a mean separation of norm 7.125. These are fitted requirements. There is no evidence here that a saddle realizes them. At tree level the final row's edge entry ranges from 15.45% to 15.55% across u = −1, 0, 0.05, 1.

### More contributions

With m fine terms including the principal, write X for the columns of the m−1 secondary mean differences from the principal. The centered moment has range in X and rank at most m−1. The inverse identity for B plus this moment shows that the induced precision change has range in FᵀHX. Without mean matching the optimal rank-one edge residual is 4.6662% by the singular value tail. We constructed a complex symmetric rank-one spin update reaching this bound and verified it by direct inversion.

With mean matching, d belongs to the span of X, so projecting the precision difference on the left perpendicular to g removes at least one dimension of that possible range. The singular value tail of the projected D after m−2 terms is a lower bound, divided by ‖K(A)‖ for relative units. For m = 3, 4, 5 these bounds are 4.278%, 2.003% and 0.631%. Thus even a 1% edge target requires at least five total fine terms in this model. Sufficiency is open. The 1% threshold is illustrative.

### Allow different intrinsic Hessians

If the weighted intrinsic response is B+E, write HF = QR with orthonormal columns in Q. The precision change from E alone in the transformed coordinates is

    R⁻ᵀ[K(B+E)−K(B)]R⁻¹ = −Qᵀ E (I+HE)⁻¹ Q.

For exact edge agreement with two contributions the right side must cancel the transformed D up to rank one. Let x be the Frobenius singular value tail of R⁻ᵀD R⁻¹ after its leading singular value. Then ‖E‖F ≥ x/(1+x‖H‖₂), by the inverse norm bound for ‖H‖₂‖E‖F < 1. Above that threshold the inequality already holds. The resulting necessary intrinsic change is at least 0.01980 in standardized response units. This remains a necessary condition even if mean matching is dropped. Different intrinsic Hessians, additional coarse terms and changes of boundary identification remain live possibilities. The next discriminating calculation is a search for unconditional secondary roots with their own gradients and Hessians before estimating any contour weights.

### Reproduction

Use the §60 and §61 files. The three suites passed 123, 48 and 282 checks respectively, including numerical inverse identities, complex weight tests and cross-checks of the diagonal second derivatives.

    julia --project=vendor/Effective-Spinfoam  --threads=6 -O1 test_interference_rank.jl ../output/SPINFOAM_MATCHED_CHARTS.jls ../output/SPINFOAM_TRANSFER.jls ../output/SPINFOAM_FULL_RESPONSE.jls ../output/SPINFOAM_FULL_RESPONSE_B.jls
    julia --project=vendor/Effective-Spinfoam  --threads=6 -O1 test_interference_means.jl ../output/SPINFOAM_MATCHED_CHARTS.jls ../output/SPINFOAM_TRANSFER.jls ../output/SPINFOAM_FULL_RESPONSE.jls ../output/SPINFOAM_FULL_RESPONSE_B.jls
    julia --project=vendor/Effective-Spinfoam  --threads=6 -O1 test_interference_local.jl ../output/SPINFOAM_METRIC_JOINT_SECOND_SADDLE.jls ../output/SPINFOAM_MATCHED_CHARTS.jls ../output/SPINFOAM_LOOP_MATRIX ../output/SPINFOAM_LOOP_MATRIX_B ../output/SPINFOAM_TRANSFER.jls ../output/SPINFOAM_FULL_RESPONSE.jls ../output/SPINFOAM_FULL_RESPONSE_B.jls


## 63. The known second saddle and a bound over complex weights

The held-source continuation near line 747 already found a second unconstrained fine saddle in the quadratic face approximation. We used that checkpoint as a physical-coordinate seed in the matched §60 charts with degree-eight Wick corrections. This tests a specific candidate with a different intrinsic response, outside the equal-Hessian assumption of §62.

At u = 0 the updated point moved by 1.06 × 10⁻¹⁰ in coordinate infinity norm and remained 0.07948 from the principal. The relative action is −0.0211898 − 8.0804141i. Solving independently from the projected seed at u = −1, 0, 0.05, 1 gave residuals below 4 × 10⁻¹². These checks are numerical, with Hessian condition numbers near 1.4 × 10⁸. Central differences at two source sizes in three directions gave maximum gradient error below 1.9 × 10⁻⁹ and maximum response-vector error below 2.1 × 10⁻¹² at the reference point.

### Can any complex amplitude fraction repair the discrepancy?

Use the principal stationary responses A and B as in §62. Let D be the secondary minus principal fine response, v the corresponding mean difference and d the coarse minus principal fine mean. At the reference, ‖D‖F = 0.0114230 and ‖v‖ = 0.0311804. For arbitrary complex secondary fraction z the predicted fine response and mean residual are

    C(z) = B + z(D+vvᵀ) − z²vvᵀ,     r(z) = d − zv.

The best mean fraction p = v†d/(v†v) is −0.59966 − 0.01855i. It leaves 34.33% of the original mean residual and increases the edge discrepancy to 23.04%. Even relaxing the coefficients of D and vvᵀ to independent complex numbers leaves at least 1.893% relative spin discrepancy by orthogonal projection.

To treat all fractions, impose ‖r(z)‖ ≤ f ‖d‖. Completing the square gives z = p + Rt, |t| ≤ 1, with R² = (f²‖d‖² − ‖r(p)‖²)/‖v‖². The following lower bounds and feasible examples bracket the optimal relative edge discrepancy on each disk at u = 0.

| Maximum remaining mean error f | Lower bound | Feasible edge discrepancy |
|---|---:|---:|
| 100% | 21.43654% | 21.43668% |
| 75% | 21.90382% | 21.90510% |
| 50% | 22.41937% | 22.42449% |

The baseline is 21.43801%. Across the four sampled geometries the possible improvement is less than 0.0016 percentage points when the mean may not worsen. This statement uses stationary derivatives only. It does not constrain extra saddles, other images, changing the coarse amplitude or different boundary identifications.

````

## SPINFOAM_SLAB_OVERLAPPING_REFINEMENT.md lines 2666-2685

Source file · output/SPINFOAM_SLAB_OVERLAPPING_REFINEMENT.md

SHA-256 · 5245b4442c17077e161aadd674a91a81ca3efe6beda8288c80296d5dc857ec88

````text
### Disk calculation

Let M = K(B)−K(A) with F and K from §62. Project K(C(z))−K(A) onto M/‖M‖F using the real part of the Hermitian inner product. This bounds the norm below. Factor C(p+Rt) = C(p)(I+T₁t+T₂t²). In the twelve tests η = ‖T₁‖₂ + ‖T₂‖₂ < 0.042, so the projected function is harmonic throughout the disk and takes its minimum on the boundary.

Compute the degree-12 Taylor polynomial of C⁻¹F with Y₀ = C(p)⁻¹F, Y₋₁ = 0 and Yⱼ = −T₁Yⱼ₋₁−T₂Yⱼ₋₂. The two remaining coefficients of the product residual give the error bound

    ‖F‖₂ (‖T₁Y₁₂ + T₂Y₁₁‖F + ‖T₂Y₁₂‖F) / (1−η).

For projected polynomial coefficients bⱼ subtract (π/8192)² Σ j²|bⱼ|/2 from the sampled minimum on 8192 phases. This uses the vanishing first derivative at a periodic minimum. Evaluate the original inverse directly at the selected phase for a feasible value. The 432 checks include 33 direct inversions per disk. The analytical estimates control truncation and angular discretization. Floating point and input uncertainties have no interval enclosure.

### Local amplitude diagnostic

The action, determinant and density in a common chart give a formal relative amplitude ±(1.11331 − 0.25964i), with modulus 1.14318. Neither sign has been assigned by a global contour calculation. Holding the prefactor fixed gives mean residual ratios 1.808 and 6.949 and relative edge discrepancies 20.01% and 17.96%, respectively. This illustrates why testing the response alone can be misleading.

The first source derivative of the prefactor requires only the stationary tangent. We reused the microscopic fluctuation calculation with a selectable seed and an optional linear path through the saddle. The full Newton path remains the default for second derivatives. Principal gradient norms reproduce §62 at radii 0.05 and 0.025. At the secondary saddle the 0.05 trial failed the guard on the norm of the relative Hessian change. The 0.00005 and 0.000025 estimates differed by 1.076 × 10⁻⁸, slightly above the 10⁻⁸ gradient target. We therefore tested intermediate radii while retaining both guards.

At radii 0.0005 and 0.00025 the secondary correction has norm 0.00136379 and differs by 1.15 × 10⁻⁹ between runs. Including all three local prefactor gradients leaves at least 34.63% of the initial corrected mean error for arbitrary secondary fraction. The two formal amplitude signs yield 1.810 and 6.871 times the initial corrected mean error. The secondary prefactor Hessian has yet to be included in the disk test. A useful next distinction is whether the first-derivative mismatch survives projection onto physically matched edge variations, including changes of boundary data beyond spin sources.

### Reproduction

````
