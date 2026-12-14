# Directional curvature response from independent internal areas

[Manuscript](../README.md) · [Supplement](README.md)

These excerpts preserve original notation and historical cross-references. Commands and paths inside them refer to the originating workspace. SHA-256 covers the cited lines joined by LF without a final newline.

## SPINFOAM_SLAB_OVERLAPPING_REFINEMENT.md lines 2885-2921

Source file · output/SPINFOAM_SLAB_OVERLAPPING_REFINEMENT.md

SHA-256 · 3efdfef4d5971ce451b9a51b618c386ee4387cae2e4e6410e7de43f1069da13f

````text

### Numerical action and perturbative prediction

At (0,−1) we obtain the following absolute errors in c.

| γ | Shifted c | Flat coefficient error | Local quadratic error | Through order six |
|---|---|---:|---:|---:|
| 0.0003125 | 1.000133 + 0.001537i | 5.12e−5 | 1.05e−7 | 1.14e−11 |
| 0.1 | 0.828591 + 0.424359i | 0.01315 | 0.00821 | 5.38e−8 |
| 0.3 | 0.289653 + 0.479294i | 0.01044 | 0.01476 | 6.70e−7 |
| 1 | 0.037183 + 0.149586i | 0.00203 | 0.01050 | 8.58e−7 |

The local quadratic approximation loses to the flat coefficient in the last two rows. Higher orders improve substantially. With H the geometric saddle Hessian, z₁ = −H⁻¹d. To compute zⱼ, extract the order-j gradient coefficient on the lower-order solution polynomial and solve with −H⁻¹. The stationary action coefficient of order j+1 is dᵀzⱼ/(j+1). The scan uses 12 phases on the unit source circle with a 16-phase radius 0.72 check at the reference shape. The maximum observed errors over the 28 cases at orders two through six were 0.01507, 0.000789, 0.0000785, 0.00000694 and 0.000000919. These are comparisons with numerical stationary solutions, not uniform error estimates.

### Shifted boundary derivatives

At a displaced stationary point the first derivatives in external ray coordinates need not vanish. The area and ray second derivatives therefore both enter the Hessian. For a tetrahedron with base normals N and L the pseudoinverse of Nᵀ, use the local representative

    N(x) = [L G(x) Lᵀ]^(−1/2) L G(x)

where G is its length-dependent normal Gram matrix. The inverse square root is expanded around the identity through second order. We lift these derivatives to the horizontal spinor chart of §66. The spinor coordinate denominator has zero first derivative at the center. The area and Gram second derivatives were computed separately from length data.

After eliminating the microscopic and bulk variables at the shifted saddle, let M and g denote the Hessian and gradient in exterior area and ray coordinates in Regge units. For their common map y(x) with tangent Y the pullback is

    Yᵀ M Y + Σ gⱼ Hessian(yⱼ).

Let Q be the difference of these pullbacks and D the classical Hessian difference. We fit one complex scalar α by Frobenius least squares solely to test the scalar hypothesis. At (0,−1), the residual ‖Q−αD‖/‖D‖ is about 0.0000792, 0.0230, 0.0270 and 0.00848 in order of increasing γ. Thus a single rescaling misses a directional contribution away from flatness.

### Numerical checks

The initial scale test failed at relative errors up to 0.00011. Promoting only the reference spinors did not resolve it. One extra Newton correction with the extended-precision wedge residual brought the maximum relative Euler identity error to 2.73 × 10⁻¹¹. The largest norm of Q applied to the dilation vector divided by ‖D‖ was 2.23 × 10⁻¹⁰. Rebuilding nearby geometries and solving with four source steps at v = −1 and offsets ±0.02, ±0.01 verified the curvature-direction second derivative within 8.90 × 10⁻⁸ of the corresponding classical derivative at all four γ values. This checks a contraction, not every matrix element. The shared ray code reproduced the §66 checkpoint byte for byte after extension.

### Targeted falsification of the scalar approximation

For γ = 0.3 at (0,−1) select the unit eigenvector of Im(Q−αD) with largest absolute eigenvalue. This is an intentionally sensitive direction selected from the analytical matrix. Independently rebuild the geometry at offsets ±2 × 10⁻⁵ and ±10⁻⁵ in that direction and extrapolate centered action differences. The resulting second derivative was 2.86525682 + 5.29176887i versus 2.86525665 + 5.29176898i from the microscopic pullback. The difference from α times the rebuilt classical derivative was −0.341105 − 0.220826i, or 6.75% of the direct complex response magnitude in that direction. The two methods differ by 5.02 × 10⁻⁷ of that residual. This rejects exact scalar transport for the chosen local model. The size is not a typical-direction estimate.

The next question is whether curvature dependence of the bulk deficit slopes and inverse bulk Hessian predicts this directional term across different shapes and refinements. The fixed flat scalar by itself cannot do so.
````

## SPINFOAM_SLAB_OVERLAPPING_REFINEMENT.md lines 2936-2982

Source file · output/SPINFOAM_SLAB_OVERLAPPING_REFINEMENT.md

SHA-256 · 924aee1b94b51f94130ba60cf6d0bb7923d369f989632f3271b54774c193df44

````text
## 68. Directional response from action gradients and the intermediate triangulation

### Local prediction

Write S for the signed Regge action difference, A for the complex stationary action difference in Regge units and c = A/S. At nonzero S define p = ∇S, D = ∇²S, G = ∇A, Q = ∇²A and L = (G−cp)/S. All derivatives use squared lengths divided by the corresponding flat squared lengths. The product rule gives

    Q = cD + pLᵀ + Lpᵀ + S ∇²c.

The mixed term has rank at most two. Simply dropping the final term failed a scale check. In fact c is homogeneous of degree zero in the fractional coordinates x measured from zero squared lengths, so (∇²c)x = −L. The unprojected truncation applied to x equals SL. We verified this relation and projected the mixed term on both sides with Π = I − xxᵀ/(xᵀx). The resulting approximation is the exact Hessian minus S Π(∇²c)Π, assuming smooth local branches and exact homogeneity. This is a prediction from local action and gradient data. It still requires the shifted saddle at that shape.

For all 28 cases the error was smaller by factors of 13.47–121.09 than the minimum over arbitrary complex multiples of D. The largest error divided by ‖D‖F was 0.001722. At γ = 0.3 and (0,−1) the normalized error fell from 0.02698 to 0.001581. All matrix norms below are Frobenius norms. The reduction is empirical. It does not bound derivatives of c near other zeros of S.

### Prediction without the target saddle

For each γ use only the flat coefficient c₀ from §66 and the two gradients L at (0,±0.5). Average the gradients and project off the uniform scale vector to give ℓ. Set n = 1/19 in every component and dx = x−1. Use the homogeneous function

    ĉ(x) = c₀ + ℓᵀdx/(nᵀx).

Differentiate Sĉ twice, including the second derivatives of the denominator. Only classical data enter at the new shape. For the other five previously studied geometries and four γ values, all 20 predictions beat the best fitted scalar multiple of the classical Hessian. The worst error was 0.006941 in units of ‖D‖. These were retrospective checks within a known two-parameter family. We separately generated new shapes below.

### Decomposing the two moves

For each geometry, the route through F replaces two 4-simplices by four, then three by three. It gives an intermediate configuration with the same exterior data and five bulk areas. The first move preserves the classical stationary Regge action and boundary gradient to within 10⁻⁴⁰. We matched the exterior spinors, checked the parity character and solved the intermediate independent-area saddle and its full moving-normal boundary response. We divide the difference from the original Hessian by the norm of the final correction Q−D. This avoids dividing by the zero classical change of the first move.

Across 28 cases the first move's correction has 1.26–2.36% of the norm of the total correction, with the remaining move at 98.16–98.81%. These norms do not add. The real Hermitian cosine between the two corrections ranges from 0.688 to 0.996. The first move contributes a larger fraction in some directions. After projecting matrices orthogonally off D, its norm is 2.44–19.15% of the projected total. The action-gradient approximation also improves the first move's Hessian relative to its best fit along D, using S of the complete refinement as the denominator.

The alternative intermediate G passed local simplex-signature checks but failed the test for a stationary, action-preserving move. At the reference shape its signed classical action changed by −0.00024433 and its derivative with respect to the internal squared length was −0.22463. We excluded that construction at all eight centers. This does not rule out a different orientation or branch. Neither the two-move split nor a three-to-three move establishes convergence under repeated subdivision.

### Four new geometries

Use seed 6819 and project each random displacement perpendicular to the two original packet directions and the flat curvature gradient. Add this displacement to the indicated curvature coordinate, with u = 0. Each prediction was evaluated before solving the new shifted saddles. The four γ values are those of §67. These are nearby geometries of the same complex.

| v | Added fractional displacement norm | Worst gradient-model error | Worst error relative to best scalar |
|---:|---:|---:|---:|
| −0.75 | 0.0005 | 0.002441 | 0.144 |
| 0.75 | 0.002 | 0.010229 | 0.530 |
| −1.25 | 0.005 | 0.008151 | 0.292 |
| 0.25 | 0.005 | 0.001322 | 0.632 |

The two maxima in a row need not occur at the same γ. All 16 cases beat the best scalar fitted to their actual Hessian. The worst normalized error was about 1.023% of ‖D‖. No claim of universality follows from four new shapes.

### Exploratory second-order extension

After seeing these results we tested adding ξᵀKξ/2 to ĉ, with ξ = x/(nᵀx)−1. K is the average of the two calibration Hessians of c restricted to constant mean scale. We obtain each from (Q−cD−pLᵀ−Lpᵀ)/S at the two half steps. This uses more training information than the preceding model. Dividing by S amplified the tiny radial errors of Q and two scale checks failed at γ = 0.0003125. We now enforce the known degree-one identity Qx = 0 by projecting Q before division. The change is below 10⁻⁸ of ‖D‖ on the training points. The same scale tests then pass.

All 16 errors decreased further, to between 3.76% and 44.46% of the gradient-model errors. The worst normalized error was 0.003110. This comparison is exploratory on the same four shapes. A fresh test on a different complex is needed. Neither predictor addresses the global contour, spin lattice, loop corrections or the gravitational continuum limit.

````

## SPINFOAM_SLAB_OVERLAPPING_REFINEMENT.md lines 2995–3279

Source file · output/SPINFOAM_SLAB_OVERLAPPING_REFINEMENT.md

SHA-256 · 5d8c15afc006b3eee79e6f1b63c9acb7f9f62385d4ff4a83c88cadc54d485093

````text
## 69. Isolating the three-to-three move

### A different boundary problem

We removed the surrounding simplices of the §68 refinement and retained the two configurations of the three-to-three move. Each configuration has three Lorentzian 4-simplices on the same six vertices, 15 boundary edges, 18 exterior triangles, nine exterior tetrahedra and one internal triangle. All edge lengths are fixed by the boundary. Thus this calculation removes the internal edge elimination. The two complexes still share a local building block with the preceding test and the reference embedding comes from the same fixture.

We generalized the boundary-normal and stationary-point code to use the actual numbers of exterior faces and edge coordinates. The original §66 moving-normal and §67 shifted boundary runs reproduced their serialized results byte for byte. All new comparisons keep the orientation and logarithm conventions of §67 and do not include packet, determinant, spin-lattice or cycle weights.

### Test of the prediction method

For each γ we calibrated the §68 gradient and quadratic models again on this complex. Use the reference flat rank-one Hessian direction w, normalized to unit length with largest component positive. Displacements are 0.0003 v w plus an orthogonal random vector of norm h using seed 6915. Calibration uses (v,h) = (0,0), (−0.5,0), (0.5,0). Test cases use (−1,0), (1,0), (−0.75,0.0005), (0.75,0.002), (−1.25,0.005) and (0.25,0.005). We stored the stationary results before scoring them. No test result enters either set of calibration coefficients.

Across the six test shapes and four values of γ the gradient prediction beat the best scalar fit in 18/24 cases and the quadratic prediction in 20/24. The quadratic prediction improved on both the gradient model and the constant reference coefficient in 24/24. The largest error was 0.01998 times the classical Hessian norm. The scalar comparator has access to the target Hessian for fitting. These results test transfer of the procedure with new calibration, not a universal coefficient.

### A failure near another flat geometry

All four losses of the quadratic method to a fitted scalar occurred at the last shape. The classical action difference there was 1.25 × 10⁻¹⁰, compared with 5.32 × 10⁻⁶ to 1.71 × 10⁻⁵ at the other five shapes. Despite a relatively large displacement in length space this point lies very close to the locus of flat embeddings. We projected onto that locus by zeroing the determinant of the five-vector Lorentzian Gram matrix along w. The displacement needed was 8.75 × 10⁻⁷ in fractional squared-length units. We verified vanishing bulk deficits, action and force differences and a rank-one classical Hessian at the projected points.

For each projected geometry we independently computed the scalar using only the signed deficit slopes and the microscopic fixed-boundary bulk area Hessian of each side, as in §66. We also recomputed the full moving-ray form. Across eight projected geometries and four γ values, the two predictions differed by at most 6.09 × 10⁻¹⁰ in units of the classical Hessian norm. The following table gives the imaginary component of the coefficient multiplying the classical refinement Hessian.

| γ | Original flat shape | Flat projection of last shape |
|---:|---:|---:|
| 0.0003125 | +0.000179 | −0.000063 |
| 0.1 | +0.053183 | −0.021002 |
| 0.3 | +0.107932 | −0.058580 |
| 1 | +0.031207 | −0.061525 |

At γ = 0.3 the individual imaginary contributions change from 0.177551 and 0.285483 to 0.249172 and 0.190592. Both remain positive. Their **difference** changes sign. In the convention exp(ikS) with positive k, this reverses which side has the stronger local quadratic damping. It does not imply amplification of either individual contribution. At sampled fractions 0.5 and 0.75 along the straight displacement followed by flat projection, the differences are +0.03775 and −0.00588. No global continuity or uniqueness of a crossing is assumed.

Using the nearby flat coefficient reduced the last shape's normalized error at γ = 0.3 from 0.01998 to 0.000824. It improved all four cases at this shape and none of the other 20. This was a post hoc diagnostic using a fresh microscopic calculation. A rule selecting the appropriate expansion point would require new test data.

### Independent check through nonlinear actions

At the original and final projected flat shapes, rebuild both triangulations at ±10⁻⁶ and ±2 × 10⁻⁶ along each local rank-one direction. Solve the nonlinear independent-area stationary equations with three source steps. On the selected flat branch the zero-displacement action difference is zero. Use this value for the centered second difference and cancel the leading step-size error by Richardson extrapolation. Divide by the signed classical direction curvature. This procedure uses the actions without the moving-ray Hessian or deficit slope prediction. The eight resulting complex coefficients agree with that prediction to absolute error below 1.39 × 10⁻¹⁰. The coarsest differences alone deviated by up to 4.42 × 10⁻⁶.

This gives a numerical counterexample to an invariant ordering of the two local damping rates on this labeled move. The result concerns an isolated three-to-three replacement, with unchanged simplex count. It supplies no evidence for monotonicity under repeated subdivision. A useful next test is whether the sign reversal survives gluing the surrounding cells back on at both geometries, with their internal spins eliminated consistently. A literature comparison is still needed before any novelty claim.

### Reproduction

The standalone calculation uses the same Julia environment. The holdout, projected reference and nonlinear action suites passed 52, 640 and 176 checks. The tests count numerical consistency checks, not successful predictions. See the [prediction scores](SPINFOAM_ISOLATED_SCORES.txt), [projected coefficients](SPINFOAM_FLAT_ANCHORS.txt) and [rebuilt actions](SPINFOAM_DAMPING_SIGN.txt).

    julia --project=vendor/Effective-Spinfoam  --threads=6 -O1 isolated_three_move.jl ../output/SPINFOAM_ISOLATED_THREE.jls
    julia --project=vendor/Effective-Spinfoam  --threads=6 -O1 test_isolated_transfer.jl ../output/SPINFOAM_ISOLATED_THREE.jls
    julia --project=vendor/Effective-Spinfoam  --threads=6 -O1 test_flat_anchors.jl ../output/SPINFOAM_ISOLATED_THREE.jls ../output/SPINFOAM_FLAT_ANCHORS.jls
    julia --project=vendor/Effective-Spinfoam  --threads=6 -O1 score_isolated_predictions.jl ../output/SPINFOAM_ISOLATED_THREE.jls ../output/SPINFOAM_FLAT_ANCHORS.jls
    julia --project=vendor/Effective-Spinfoam  --threads=6 -O1 test_damping_sign.jl ../output/SPINFOAM_ISOLATED_THREE.jls ../output/SPINFOAM_FLAT_ANCHORS.jls


## 70. How neighboring simplices change relative damping

### Controlled attachments

Keep the six vertices of §69 and restore all subsets of three surrounding 4-simplices, identical on the two sides. Bits 1, 2 and 4 denote the cells in lexicographic order of F.cells minus S.near. Use the original flat shape (t = 0) and the flat projection of case 9 (t = 1). Transport vertex 5 using its original affine coordinates in simplex (1,6,8,9,10). If d contains its five vertices' pairwise squared intervals, the new squared intervals to vertex 5 are dλ − (λᵀdλ)/2. We check Lorentzian signatures and spacelike facets. This is one choice of how to extend the isolated geometry.

For zero or one attachment each side has one bulk triangle. Two attachments give two bulk triangles and 20 exterior edges. All three give five bulk triangles, 24 exterior triangles and 19 exterior edges. In the last case (9,10) becomes internal. We eliminate it separately on each classical side by a Schur complement. Varying the attachment changes the boundary problem. Magnitudes from different rows need not represent changes in a common observable.

### Testing a matrix prediction

Let D be the classical Hessian difference (after minus before) in fractional squared intervals. In every case D is numerically rank one with positive trace. Let T be the Jacobian of bulk deficit angles along the classical solution on one side. We obtain T by centered differences at step 10⁻²⁵ in 320-bit arithmetic and include the stationary edge response where needed. K is the bulk area block returned by pure_quadratic after the microscopic variables have been eliminated. In the §69 convention the stationary quadratic correction on that side is

    R = (iγ/2) Tᵀ K⁻¹ T
    Q_pred = D + R_after − R_before.

This follows by completing the square in the bulk fluctuations with linear source (iγ/2) T δx and converting the exponent back to action units. The transpose is bilinear. There are no fitted parameters. We compare with the full boundary Hessian Q computed with moving coherent normals. The two calculations share microscopic inputs.

The first attempt projected each T onto the leading direction of D. This failed for every pair of attachments. At γ = 0.3 even the best complex multiple of D misses 6.0–9.9% of ‖D‖ in Frobenius norm for the six pair cases. Keeping the entire T reduces the maximum ‖Q − Q_pred‖/‖D‖ over all 64 cases below 3 × 10⁻⁹. The original scalar trial is preserved in the ATTACHMENT_SUBSETS log. Use ATTACHMENT_MATRIX for the corrected scan.

### Which side damps more

Each entry lists the resolved eigenvalues of Im(Q)/tr(D) at γ = 0.3. A positive value means greater local damping after the move along that direction. A negative value means the reverse. The comparison is between two local saddle actions. Negative differences alone imply no instability.

| Mask | t = 0 | t = 1 |
|---|---:|---:|
| 0 | +0.107932 | −0.058580 |
| 1 | +0.114595 | −0.048635 |
| 2 | +0.068401 | −0.099500 |
| 4 | +0.098830 | −0.074661 |
| 3 | −0.049737, +0.016754 | −0.066314, +0.008388 |
| 5 | −0.000216, +0.036170 | −0.000256, +0.020297 |
| 6 | −0.234306, +0.016783 | −0.350086, +0.011718 |
| 7 | +0.373523 | +0.367265 |

Across γ = 0.0003125, 0.1, 0.3 and 1, the two-neighbor cases have opposite signs in 21/24 tests. The conjecture that they always have opposite signs failed at γ = 1 for mask 3 at t = 0 and mask 5 at both endpoints. With all neighbors present the single resolved sign stays positive at both endpoints. In a separate control we shifted each of the first four affine coordinates by ±0.002, compensating with the fifth, while keeping the core fixed. The matrix prediction remained positive across 16 placements times four γ values. At γ = 0.3 the coefficient ranged from 0.366629 to 0.373960.

For mask 3 at t = 0 and γ = 0.3 we rebuilt the nonlinear stationary actions along both predicted eigenvectors at fractional steps ±10⁻⁶ and ±2 × 10⁻⁶. Richardson extrapolation of the centered second differences gave imaginary parts −0.04973656447 and +0.01675355577. The two complex directional errors were below 7 × 10⁻¹¹. Thus a change of boundary direction alone can switch the ordering at fixed geometry.

### Scope and next test

This rules out a single scalar multiplying the classical move difference for this family. A reduced description should retain correlations between bulk curvature directions. Test whether those correlations can be computed by gluing smaller blocks without rebuilding the full microscopic Hessian, then validate on unrelated complexes and longer refinement sequences. A publication claim would need a comparison with existing effective-action formulas, independent geometries and reproducible convergence tests. The present local calculation leaves integration cycles, measures, spin sums, continuum observables and recovery of GR open.

Run from the research directory after generating the isolated bank in §69. Each scan writes a fresh bank. The actions test prints its results.

    julia --project=vendor/Effective-Spinfoam  --threads=6 -O1 glued_three_move.jl ../output/SPINFOAM_ISOLATED_THREE.jls ../output/SPINFOAM_GLUED_THREE.jls
    julia --project=vendor/Effective-Spinfoam  --threads=6 -O1 test_attachment_subsets.jl ../output/SPINFOAM_GLUED_THREE.jls ../output/SPINFOAM_ATTACHMENT_MATRIX.jls
    julia --project=vendor/Effective-Spinfoam  --threads=6 -O1 test_spectator_placements.jl ../output/SPINFOAM_ISOLATED_THREE.jls ../output/SPINFOAM_SPECTATOR_PLACEMENTS.jls
    julia --project=vendor/Effective-Spinfoam  --threads=6 -O1 test_attachment_actions.jl ../output/SPINFOAM_GLUED_THREE.jls


## 71. Joining simplex responses through shared tetrahedra

Can we compute the bulk area kernel K in §70 using separate simplex solves? For the direct stationary Hessian in our current spinor coordinates there is a simple rank bound. Let a and b denote the left (conjugate sheet) and right spinors. For disjoint cell variables x and y, the normalization logs have zero mixed derivative. The remaining cross derivative is

    ∂x∂y log(aᵀb) = det[a, ∂x a] det[b, ∂y b] / (aᵀb)².

Expanding the two determinants proves this identity wherever the contraction is nonzero. Each triangle thus supplies at most one complex outer product. A shared tetrahedron has four triangles. The bound applies to the cross block before eliminating cells, for a pair sharing one tetrahedron, in coordinates that respect the cell split. It makes no assertion about four physical degrees of freedom or the rank after coarse graining.

### Calculation

Fix the tetrahedral gauge by pivoted QR of the transposed generators, pinning one independent set of coordinates. This preserves the partition into cells. Use the new terms_only option to skip both dense microscopic Hessians. Accumulate local Hessians Hᵢ and bulk area sources Jᵢ from the wedge jets. For cross blocks use the determinant formula, checking each against the mixed jet. Factor each link by complex SVD at relative threshold 10⁻¹², keeping the conjugate of the right singular vectors so the product uses ordinary transpose.

Write H = A + U S Uᵀ with A block diagonal in the Hᵢ and S exchanging the two ends of every link. For invertible local blocks and interface system, Woodbury gives

    P = Uᵀ A⁻¹ U
    C = Uᵀ A⁻¹ J
    K = Jᵀ A⁻¹ J − Cᵀ (S + P)⁻¹ C.

Every product involving A⁻¹ is a sum of local solves with at most 44 rows. In the six-cell example nine tetrahedra give a 72-variable interface solve in place of a 237-variable joint solve. This counts solve dimensions. Global geometry matching, gauge pivot selection and the dense interface solve still cost work. No speedup benchmark is implied.

### Tests and limitations

We compared both sides of all 64 §70 cases with the saved dense orthogonal-gauge calculation. All links had numerical rank four. Across 128 comparisons the maximum relative Frobenius error of K was 3.66 × 10⁻¹². For the single-side R of §70 the largest error divided by tr(D) was 4.15 × 10⁻¹². These tests reuse the §70 angle derivatives T so they isolate the microscopic computation. An earlier run with direct mixed jets and forward pivot ordering also agreed within 4.2 × 10⁻¹².

As a control, capping every link at its three largest singular values gave normalized R errors from 8.30 × 10⁻⁵ to 3.56 in the determinant run. This truncation is coordinate dependent. We have ruled out that prescription at the tested accuracy. Optimized reductions of the final observables remain possible.

Next test the same construction at displaced complex saddles, where the local blocks and area sources shift. Check invertibility and the response to changing the cut before using it in a refinement study. The present algebra assumes the shared geometry and a common stationary branch. It does not construct an amplitude by summing over boundary states, control the continuum limit or establish physical unitarity.

From the research directory after §70, run

    julia --project=vendor/Effective-Spinfoam  --threads=6 -O1 test_cell_interfaces.jl ../output/SPINFOAM_GLUED_THREE.jls ../output/SPINFOAM_ATTACHMENT_MATRIX.jls

The detailed log is SPINFOAM_CELL_INTERFACES_ANALYTIC.txt.


## 72. Curved stationary points and a cubic damping test

### Using the interface solve throughout Newton iteration

We now solve the nonlinear stationary equations in §71's pinned coordinates. At each iteration rebuild the local Hessians, mixed area derivatives J and four couplings per shared tetrahedron at the displaced complex spinors and areas. Include the microscopic gradient g as an extra source column. If f denotes the area residual and H the microscopic Hessian, the area update is

    δa = K⁻¹ (f − Jᵀ H⁻¹ g)
    δx = −H⁻¹ (g + J δa).

The stored local solves and the interface solution give both products without assembling H. We monitor the microscopic residual including pinned coordinates. The dense comparison uses an orthogonal slice and three continuation steps, the interface solver a coordinate slice and two steps. They share wedge data and the extended-precision action evaluator. Coordinates on the two slices need not agree.

We used masks 0, 3, 5 and 6 at t = 0, moving both ways along the unit leading direction of D with largest component positive. The original displacement 0.0003 violated the Lorentzian determinant condition for a simplex of mask 3 on the negative side. We retained the geometry checks and reduced both signs to 0.00003 for the whole comparison. The four γ values of §70 and two sides give 64 comparisons. Largest absolute bulk angle per side ranged from 0.00294 to 0.02026. The shift changed K by up to 8.13% of its final norm.

Eight raw area comparisons exceeded 10⁻⁷ relative error at small γ. We retained the raw comparison and added one correction to each area solution using an extended-precision residual and the corresponding double-precision Newton system. This specifically tests cancellation in the residual. The kernel and action comparisons use the uncorrected roots.

| Quantity | Maximum relative discrepancy |
|---|---:|
| K at the shifted saddle | 6.27 × 10⁻¹⁰ |
| Area displacement, raw | 3.24 × 10⁻⁷ |
| Area displacement, corrected | 8.65 × 10⁻⁹ |
| Complex stationary action correction | 1.28 × 10⁻⁸ |

### What happens when the leading damping difference cancels?

For each of masks 3 and 5, take the two-dimensional row span of the two T matrices at t = 0. Bisect on γ in [0.3,1] for a zero of the smaller eigenvalue of Im(R_after − R_before)/tr(D) restricted to that span. Use its unit eigenvector v with largest component positive. The resulting γ is specific to this geometry and attachment. No uniqueness of the root is assumed.

For each displacement h v compute the real part of the difference ΔF of stationary exponent corrections, after minus before, and define

    d(h) = −4 Re(ΔF) / (γ tr(D) h²)
    c₃(h) = [d(h) − d(−h)] / (2h).

The constant term in d vanishes at the selected root, leaving an odd term if the damping difference has a cubic contribution. The magnitude and sign of c₃ depend on the normalization and orientation of v. Compare four calculations at each signed step. The first two solve the stationary equations in different gauges. The third evaluates the quadratic approximation rebuilt at each new geometry. The fourth evaluates the full exponent at the first linearized displacement from the geometric saddle. In all comparisons we keep the same orientation and logarithm conventions.

Under smoothness and a nonsingular gauge-fixed Hessian the linearized displacement differs from the true displacement by O(h²). Stationarity then gives an O(h⁴) action error. Consequently the full action on that trial point should retain the cubic coefficient. A quadratic truncation of the exponent need not retain it.

| Mask | γ at cancellation | h | Interface | Dense | Quadratic | Full at linear step |
|---|---:|---:|---:|---:|---:|---:|
| 3 | 0.7400085972 | 0.000040 | 0.220142 | 0.220142 | −4.10773 | 0.210315 |
| 3 | same | 0.000005 | 0.220121 | 0.220121 | −4.02293 | 0.219924 |
| 5 | 0.3242679136 | 0.000040 | −0.239709 | −0.239709 | −16.18111 | 12.33281 |
| 5 | same | 0.000005 | −0.239709 | −0.239710 | −15.54680 | −0.040097 |

All four entries after h are estimates of c₃(h). At each of the four step sizes, halving from 0.000040 to 0.000005, the converged solutions give opposite signs of d for opposite displacements. Both sides individually damp. Mask 3 gives a counterexample to inferring even the sign of the cubic response from a quadratic approximation recalculated on each geometry. Mask 5 exposes the large finite-step error of the linear trial point. Even at the smallest step the trial estimate misses the cubic coefficient by about 83%. As a post hoc check, extrapolating the trial estimates by [4c₃(h) − c₃(2h)]/3 at h = 0.000005 gives 0.220118 and −0.239510 respectively. The latter differs from the dense estimate by about 0.08%. This estimates the local cubic coefficient only. It does not correct the action at finite displacement.

These are two deliberately selected cancellations on related complexes. The values of γ have no established physical significance. The two gauges share the same model and numerical building blocks. A useful next test is to derive the cubic term from local derivatives and propagate it across a different triangulation with a stationary internal edge. Continuum observables and the weights of competing saddles remain open.

Run after §70. The paired scan emits SPINFOAM_CURVED_REFINED.jls. The text logs are SPINFOAM_CURVED_REFINED.txt and SPINFOAM_DAMPING_CROSSINGS.txt.

    julia --project=vendor/Effective-Spinfoam  --threads=6 -O1 test_curved_interfaces.jl ../output/SPINFOAM_GLUED_THREE.jls ../output/SPINFOAM_CURVED_REFINED.jls
    julia --project=vendor/Effective-Spinfoam  --threads=6 -O1 test_damping_transition.jl ../output/SPINFOAM_GLUED_THREE.jls


## 73. Separating the cubic terms

### Local calculation

Use the §72 normalization and path h v. Let F(h) = iγ θ(h)/(2h) be the scaled bulk source from the deficits and K(h) the bulk area kernel on the geometric branch before the saddle shifts. On each side set a = K(0)⁻¹F(0) and x = −H⁻¹Ja using the §71 interface solves. The first-order stationary displacement is h(x,a). In the exponent correction the coefficient of h³ is

    aᵀ F′(0) − aᵀ K′(0) a / 2 + C(x,a).

The first two terms follow by differentiating FᵀK⁻¹F/2. The last is the cubic coefficient of the microscopic action at fixed geometric data along (x,a). Corrections to the displacement starting at second order drop out because the first-order stationary equation cancels their contribution. This assumes a smooth local branch and invertible reduced Hessians. All contractions are bilinear.

For each spinor leg write exp(tM)(u + t p), where M² = z I. The coefficients through degree three are u, p + M u, M p + z u/2, z(p/2 + M u/6). Convolve the two legs of each pairing and normalize by its constant term. For 1 + b t + c t² + d t³ the second and third log coefficients are c − b²/2 and d − b c + b³/3. Combine the three log pairings with the original wedge weights to obtain L₂ and L₃. Sum A L₃ + a_face L₂ over wedges, setting a_face to zero for exterior areas. This computes C analytically without differencing two nearly equal stationary actions.

The geometric derivatives remain numerical. Use centered differences at 2 × 10⁻⁶ and 10⁻⁶ and Richardson extrapolation. The dense orthogonal-gauge comparison solves the full nonlinear equations at ±10⁻⁵ and ±5 × 10⁻⁶ and extrapolates the odd part as in §72. Neither the nonlinear reference nor any fitted coefficient enters the prediction. Both calculations use the same geometry and spinor conventions.

### Three checks

The table gives the after-minus-before differences multiplied by −4/(γ tr D). Masks 3 and 5 reuse the two zero directions from §72. Mask 7 uses γ = 0.3 and the leading direction of the reduced classical difference, with largest component positive. It tests the cubic coefficient in the presence of a nonzero quadratic term. On each side we independently solve the interior Regge equation for edge (9,10) at every displaced boundary, requiring absolute gradient below 10⁻⁴⁰. This is a classical length equation. The complex saddle still varies the five bulk areas independently.

| Mask | Source derivative | Kernel derivative | Local cubic | Sum | Dense extrapolation |
|---|---:|---:|---:|---:|---:|
| 3 | 3.943636 | −7.965226 | 4.241711 | 0.220121 | 0.220121 |
| 5 | 10.813564 | −26.350449 | 15.297176 | −0.239709 | −0.239710 |
| 7 | 9.258007 | −47.337762 | −1.755336 | −39.835091 | −39.835053 |

The local term reverses the predicted sign for mask 3. For mask 5 it cancels most of the other two terms. For mask 7 the kernel derivative dominates. Absolute discrepancies are 7.25 × 10⁻⁷, 6.23 × 10⁻⁷ and 3.86 × 10⁻⁵. Reversing the row order for gauge pivot selection changed the local cubic differences by less than 5 × 10⁻¹¹.

### Predicting finite displacements

For a separate test, rebuild the unshifted kernel at each of the eight §72 displaced geometries. Use the actual source iγθ/2 in place of F(0) to compute the first linear step there. Compare the quadratic action alone and the quadratic action plus the local cubic evaluated on that step against the saved §72 nonlinear interface results. This tests an expansion in the area drive at each geometry. The calculations share interface code. These are retrospective comparisons on related geometries.

| Relative error | Quadratic median | Cubic median | Quadratic maximum | Cubic maximum |
|---|---:|---:|---:|---:|
| Complex exponent correction on one side | 0.001758 | 0.00001381 | 0.03998 | 0.0004477 |
| Difference in damping between sides | 0.01713 | 0.0003263 | 0.2982 | 0.009448 |

Adding the cubic reduced error in 64/64 individual corrections and 32/32 damping differences. Both approximations got all 32 signs right. This sample is distinct from the deliberately tuned cancellations above. No general sign guarantee follows, especially when the denominator of the relative error approaches zero.

Next test transfer to a genuinely different triangulation and a range of curvature scales. A useful falsifier would be systematic failure of the cubic approximation as more internal faces are joined even at fixed small deficits. These tests leave the full amplitude, continuum limit and recovery of GR open.

From the research directory use the §72 log and saved bank. The log must contain the two ZERO lines for masks 3 and 5 in order. The scripts accept the original Windows UTF-16LE log or UTF-8. Output logs are SPINFOAM_CUBIC_RESPONSE.txt and SPINFOAM_CUBIC_SCORE.txt.

    julia --project=vendor/Effective-Spinfoam  --threads=6 -O1 test_cubic_response.jl ../output/SPINFOAM_GLUED_THREE.jls ../output/SPINFOAM_DAMPING_CROSSINGS.txt
    julia --project=vendor/Effective-Spinfoam  --threads=6 -O1 score_cubic_action.jl ../output/SPINFOAM_GLUED_THREE.jls ../output/SPINFOAM_CURVED_REFINED.jls


## 74. Growing regions at matched peak curvature

### Geometry and controls

Join a triangulated disk with a three-edge circle. The disk triangles are consecutive triples of the vertices (0,i−4,(−1)ⁱ,0) for i from 1 through n+2. The circle has vertices ±(0.05,0.4,0.37,0) + (0,0,0,1) and (0,0,0,−1), in time-first Minkowski coordinates. Each triangle joined to each circle edge gives a 4-simplex. For n = 1 through 6 this yields 3n simplices, n−1 internal edges and 4n−3 internal triangles. We checked the bulk inventory and zero initial deficits. The original trial with no y offset failed a spacelike facet test and was discarded before scoring.

Multiply each exterior squared interval by 1 + h sin(17i + 11j), labeling the circle vertices 11 through 13. Solve the coupled interior Regge equations at 320-bit precision, requiring gradient norm below 10⁻³⁵. Check Lorentzian signatures and positive definite tetrahedral Gram matrices. Calibrate h along this path so the maximum absolute deficit agrees with the requested magnitude to relative tolerance 10⁻⁶. A negative target indicates negative h. This controls the peak, while the distribution of deficits and boundary shape vary. Growing the disk changes the boundary. This experiment does not refine the same physical region.

At γ = 0.3 compare the quadratic and cubic approximations from local solves against a nonlinear dense solve in the orthogonal gauge. As in §73 errors are relative to the complex stationary exponent correction. The shared wedge and geometry code limits independence. The larger regions motivated replacing exhaustive parity enumeration with binary row reduction followed by enumeration of only the kernel. A check against brute force for 300 seeded cases through 14 bits and a 50-bit full-rank check passed. Cost still grows exponentially with the nullity.

### Matched results

Relative error at positive h, expressed as fractions of the magnitude of the dense stationary exponent correction.

| Simplices | Internal edges | Bulk triangles | Cubic at 0.0005 | Cubic at 0.002 | Quadratic at 0.006 | Cubic at 0.006 |
|---:|---:|---:|---:|---:|---:|---:|
| 3 | 0 | 1 | 2.10e-7 | 3.52e-6 | 0.02166 | 0.0000361 |
| 6 | 1 | 5 | 7.98e-7 | 1.25e-5 | 0.01468 | 0.0001097 |
| 9 | 2 | 9 | 1.01e-5 | 1.15e-4 | 0.000329 | 0.000500 |
| 12 | 3 | 13 | 1.95e-5 | 2.59e-4 | 0.01219 | 0.001692 |
| 15 | 4 | 17 | 1.97e-5 | 2.69e-4 | 0.01349 | 0.001844 |
| 18 | 5 | 21 | 1.76e-5 | 2.62e-4 | 0.01326 | 0.001967 |

At 0.006 the cubic error increased about 55-fold between the smallest and largest regions. The final three sizes stay close at 0.002. Six sizes cannot establish asymptotic scaling. In particular the kernel condition number reaches order 10⁷ and the shapes change as we grow the region.

### A counterexample and a fourth-order diagnostic

At nine simplices and positive h with peak deficit 0.006, adding the cubic term makes the prediction worse. To understand the cancellation, let M denote the full gauge-fixed joint Hessian including bulk areas, z the first-order joint displacement and b₂ the coefficient of t² in the gradient evaluated at t z. The next stationary coefficient is

    F₄(z) − b₂ᵀ M⁻¹ b₂ / 2.

The second term results from solving for the order-two displacement −M⁻¹ b₂ and substituting back. We extract the direct quartic and gradient coefficient by even differences of the extended-precision wedge action and gradient along z. Repeating the extraction at half the step changes the result by less than 6 × 10⁻¹² relative to the nonlinear action for the four cases below. The diagnostic uses the dense gauge-fixed system.

| Peak deficit | Quadratic | Through cubic | With direct fourth term only | Full fourth order |
|---:|---:|---:|---:|---:|
| 0.0005 | 8.16e-4 | 1.01e-5 | 8.89e-6 | 8.87e-8 |
| 0.001 | 1.41e-3 | 3.58e-5 | 3.02e-5 | 6.08e-7 |
| 0.002 | 2.09e-3 | 1.15e-4 | 8.59e-5 | 3.66e-6 |
| 0.006 | 3.29e-4 | 5.00e-4 | 1.38e-4 | 3.95e-5 |

The direct fourth term at 0.006 largely opposes the cubic contribution. This makes the quadratic truncation accidentally accurate. Including the shift of the stationary point improves the fourth-order estimate in all four cases. These are selected diagnostic tests on one region.

### Coverage and breakdown

The targets were +0.0005, +0.001, +0.002, +0.006, +0.012 and −0.006 for each n. The cubic approximation improved 34 of 35 resolved cases. The missing case is n = 3 at +0.012. We followed it separately by solving for h and the internal intervals together with the peak deficit prescribed. At peak 0.01149780159 the smallest simplex volume factor √(−det G) was 4.88 × 10⁻⁸ compared with 0.192 at peak 0.0002. The minimum facet determinant was still 0.350. Further trials failed the Lorentzian condition as the adaptive step fell below 10⁻⁹. This suggests a degenerating simplex on this branch. It does not exclude a different solution. The adaptive diagnostic logs STOP on this outcome. A successful script exit does not imply the target was reached.

A next test should keep the external region and boundary data fixed while changing its triangulation. Compare the nonlinear responses and use the fourth-order term to estimate local truncation error. No continuum or publication claim follows from the size sweep.

Run from the research directory. In order the logs are SPINFOAM_PARITY_KERNEL.txt, SPINFOAM_DISK_SWEEP.txt, SPINFOAM_DISK_QUARTIC.txt and SPINFOAM_DISK_ADAPTIVE.txt.

    julia --project=vendor/Effective-Spinfoam  --threads=6 -O1 test_overlap_parity.jl
    julia --project=vendor/Effective-Spinfoam  --threads=6 -O1 test_growing_disks.jl
    julia --project=vendor/Effective-Spinfoam  --threads=6 -O1 test_disk_quartic.jl
    julia --project=vendor/Effective-Spinfoam  --threads=6 -O1 test_disk_angle_path.jl 3

````

## SPINFOAM_SLAB_OVERLAPPING_REFINEMENT.md lines 3281–3329

Source file · output/SPINFOAM_SLAB_OVERLAPPING_REFINEMENT.md

SHA-256 · e4647c10f5a19d878703230c4575f1bf5f2776e8b97cc7acdf173ec12d5c4f6a

````text
## 75. Fixed boundary and the response of a shared triangle

### A controlled family

Take the five-triangle disk of §74, changing the two ring offsets (0.4,0.37) to (0.6,0.4) so the additional tetrahedra are spacelike. All ten configurations use these same coordinates. Label disk triangles from 1 to 5 along the strip. For an interval [l,r] containing triangle 3, join each boundary edge of this subdisk to the filled ring triangle (8,9,10). Outside the interval retain the disk triangles joined to the three ring edges. The ring plane intersects the disk at its origin inside triangle 3. Moving an endpoint inward replaces two simplices with four, adding one internal edge. The nine intervals give a 3 by 3 array. A final three-to-three move on [3,3] gives the original disk triangulation, denoted [1,0].

Each boundary has the same tetrahedra, 31 edges and 42 triangles. At the initial flat embedding the sum of √(−det G) is 4 in all ten cases, all bulk deficits vanish and the Regge actions agree. We compare h = ±10⁻⁶ and +5 × 10⁻⁶ using §74's sine displacement of the exterior squared intervals. All interior length equations are solved separately. The comparison checks equal exterior intervals, matches boundary spinors with ray mismatch below 10⁻²⁵ and verifies the projected boundary parity class. The dense orthogonal-gauge solve uses γ = 0.1, 0.3 and 1.

### Isolating the response

For the nine interval triangulations, only the ring triangle has nonzero classical deficit. The other deficits and changes of the ring deficit are below 10⁻³² in the tests, including an additional h = 10⁻²⁰ check. Thus there is one driving term. The independent bulk area variables still respond together. Write r for the ring index and u for all remaining bulk indices. At quadratic order the exponent correction is

    F₂ = −γ² θᵣ² χ / 8
    χ = (K⁻¹)ᵣᵣ = 1 / (Kᵣᵣ − Kᵣᵤ Kᵤᵤ⁻¹ Kᵤᵣ).

We verified the two inverse formulas numerically. Setting the u area shifts to zero instead gives χ_fixed = 1/Kᵣᵣ. This last operation is a diagnostic change to the model. With s the derivative of the ring deficit along the sine displacement, compare the coefficient iγs²χ/4 across the nine configurations. Each spread below is the largest absolute complex difference from [1,5], in units of the action divided by h².

| γ | All bulk areas free | Extra areas held fixed | Largest mixed difference with areas free |
|---:|---:|---:|---:|
| 0.1 | 0.008071 | 0.064888 | 0.000658 |
| 0.3 | 0.018254 | 0.190282 | 0.001320 |
| 1 | 0.021539 | 0.574754 | 0.000711 |

The mixed difference of a quantity f is f(l,r) − f(l,5) − f(1,r) + f(1,5). It tests whether the left and right changes act additively. The response remains sensitive to the triangulation, although permitting the extra areas to adjust reduces the spread by factors of approximately 8, 10 and 27. The tenth configuration changes the triangle supporting curvature. Its classical response already differs, so it is excluded from this one-source comparison.

Across 90 finite-displacement solves, the maximum relative error of the cubic approximation to the complex exponent correction was 2.18 × 10⁻⁶. Within the nine interval configurations the largest absolute change in the classical action divided by h² was below 5 × 10⁻⁸⁰. The largest change after including the local saddle correction was 0.02255 in the same units. We add the exponent correction divided by iγ/2 to the classical action. These are fixed-boundary stationary values with the same orientation.

### A new boundary direction

Use the exterior fractional displacement h cos(13i − 7j) with the §74 vertex labels and h = ±10⁻⁶. For each configuration, evaluate −8F/(γθᵣ)² from the nonlinear interface solve at both signs and average. Here F denotes the full stationary exponent correction. Compare the resulting change from [1,5] to each of the four combined refinements against three estimates from the flat kernels. The full estimate uses χ of the combined triangulation. The other two estimates use only [l,5], [1,r] and [1,5]. They impose zero mixed difference on χ or on 1/χ respectively. Errors are relative to the magnitude of the change, rather than to the total coefficient.

| γ | Largest error using full χ | Adding changes in χ | Adding changes in 1/χ |
|---:|---:|---:|---:|
| 0.1 | 6.55e-7 | 8.15% | 4.29% |
| 0.3 | 7.78e-7 | 7.23% | 3.66% |
| 1 | 3.47e-6 | 7.84% | 6.38% |

Adding inverse responses was closer in 12/12 cases, but neither independent sum reproduces the combined refinement. The full estimate requires the combined kernel. The new boundary tests transfer of a scalar response to another small displacement, not inference of the combined kernel from its parts.

### Interpretation and reproduction

The natural next calculation is to retain interface variables between the two regions until after gluing and test whether this predicts the mixed difference from reusable blocks. The common classical response helps isolate this correction. This is a finite family of local moves, with no continuum sequence or sum over saddles. For comparison, [Dittrich, Kamiński and Steinhaus](https://arxiv.org/abs/1404.5288) and [Borissova and Dittrich](https://arxiv.org/abs/2303.07367) study the obstruction to local invariant measures in four-dimensional Regge calculus. Our test concerns the curvature-dependent stationary exponent, a different contribution from the one-loop measure. See also the [effective action derivation](https://arxiv.org/abs/2611.25033) and [numerical tests](https://arxiv.org/abs/2611.25031). Novelty remains unestablished.

Run from the research directory. The text logs have the same stems as the output banks.

    julia --project=vendor/Effective-Spinfoam  --threads=6 -O1 test_fixed_disk.jl ../output/SPINFOAM_FIXED_DISK.jls
    julia --project=vendor/Effective-Spinfoam  --threads=6 -O1 test_ring_kernel.jl ../output/SPINFOAM_RING_KERNEL.jls
    julia --project=vendor/Effective-Spinfoam  --threads=6 -O1 test_ring_transfer.jl ../output/SPINFOAM_RING_KERNEL.jls ../output/SPINFOAM_RING_TRANSFER.jls

````

## SPINFOAM_SLAB_OVERLAPPING_REFINEMENT.md lines 3331–3435

Source file · output/SPINFOAM_SLAB_OVERLAPPING_REFINEMENT.md

SHA-256 · b04e6d5c540e07e923e010704bb95d0f967368247d48d21054bf9383c35c7381

````text
## 76. Combining refinements through two tetrahedra

### What the separate regions predict

The scalar addition tests in §75 missed a mixed contribution. To test whether it can be recovered, cut the interval configurations through tetrahedra (3,8,9,10) and (4,8,9,10). The cuts intersect at the ring triangle. On each cut take the four outward normals ordered by lexicographic face label. Five of the six pairwise dot products provide coordinates near this geometry, with the last fixed by the vanishing Gram determinant. Keep the ring area as the eleventh coordinate. All other internal areas can vary.

Let H be the joint sewn Hessian including the bulk area columns and a zero area-area block. Pin independent gauge coordinates by pivoted QR and let Y be the differential of the retained coordinates on that slice. The Schur complement in those coordinates is

    A = (Y H⁻¹ Yᵀ)⁻¹,    χ = −e_lastᵀ A⁻¹ e_last .

Here the subscript denotes the last diagonal entry. We checked that the full Gram differential and area couplings annihilate the rotation gauge directions. At fixed cut data the left and right changes affect separate terms of the stationary action. The prediction is

    A(l,r) = A(l,5) + A(1,r) − A(1,5).

The baseline and four single-sided triangulations supply the prediction. We only use the four combined configurations to check the result. Inputs are reduced from complete single-sided calculations, so this test does not yet demonstrate faster execution. At γ = 0.1, 0.3, 1 all 12 predicted matrices agreed with direct reduction within 3.5 × 10⁻¹³ relative Frobenius error. The largest error of χ relative to the change from baseline was 2.27 × 10⁻¹¹. This explains how nonadditivity arises when eliminating the shared variables.

### A smaller geometric description

At each γ the two left changes of A concatenated side by side have numerical rank three. The two right changes also have rank three and the four together have rank five at absolute singular value threshold 10⁻⁸. We tested a geometric basis independent of the singular vectors. For each cut take the differentials of

    log |[12][34]/([13][24])|,    log |[14][23]/([13][24])|,

where [ij] is the antisymmetric spinor pairing. Its squared modulus for unit spinors is (1 − nᵢ·nⱼ)/2. This uses established tetrahedral shape coordinates, related to [Freidel, Krasnov and Livine's holomorphic description](https://arxiv.org/abs/0905.3627). The differential of the omitted Gram entry follows from aᵀ δG a = 0 with a the four face areas, since closure gives G a = 0 at the geometric point. This only uses closure at the expansion point.

Let B map the 11 variations to these four differentials and the area variation. Reduce each input separately to (B A⁻¹ Bᵀ)⁻¹ and then combine. The maximum relative error in the change of χ was 2.62 × 10⁻¹¹. This tests sufficiency for the measured family. No minimality or universal rank claim follows.

### Cubic calculation and change of cut

We moved the cuts to vertices 4 and 5 with the same ring and used both signs of the §75 cosine displacement at magnitude 10⁻⁶. We recomputed the five inputs at each displaced geometry. We use the fixed linear combinations B of the Gram coordinates at each expansion point. The coordinates are therefore linearized cross ratios, without taking the nonlinear logarithms at a displaced saddle.

For a unit source on the ring choose y = −A_combined⁻¹ e_last. For each input with five-variable Hessian A and coordinate Jacobian J = B Y, lift this same y to x = H⁻¹ Jᵀ A y. Write g₂ for the coefficient of t² in the retained coordinates along t x, including the normalization of the spinors. In these coordinates the cubic stationary term is

    C(y) = C_wedge(x) − (A y)ᵀ g₂.

Indeed the order-two correction x₂ obeys J x₂ = −g₂. Its cross term xᵀ H x₂ gives the second term above. Combine the three values of C with the same plus, plus, minus signs. This needs only directional contractions of the local wedge expansion of §73. The unit-source sign convention gives χ + 2 f C as the response through cubic order, where f = iγ θᵣ/2.

| Comparison over 24 tests | Largest relative error |
|---|---:|
| Quadratic response against direct kernel | 1.31 × 10⁻¹² |
| Cubic coefficient against direct vertex contraction | 9.07 × 10⁻¹² |
| Cubic coefficient omitting coordinate correction | 0.02665 |
| Quadratic response against nonlinear solve | 2.63 × 10⁻⁴ |
| Through cubic against nonlinear solve | 7.98 × 10⁻⁸ |
| Change from baseline, quadratic against nonlinear | 0.001356 |
| Change from baseline, through cubic against nonlinear | 1.13 × 10⁻⁶ |

The final two rows compare the predicted response difference with the saved §75 nonlinear difference, dividing by its magnitude. The cubic error in that change was smaller in every comparison. Direct coefficients and nonlinear references share microscopic assumptions with the prediction. We use the common measured ring deficit when converting unit-source coefficients to finite-displacement responses.

### Implication for the goal

The five coordinates reproduce the triangulation dependence. They do not erase it. A purely scalar description discards information needed to combine these refinements. A useful next test is whether the response of an individual replacement can be computed on an isolated patch and transported to a new surrounding geometry with matching intrinsic cut data. That would remove the need to reduce complete single-sided triangulations and test whether a correction constructed on a patch transfers without retuning. Neither the full state sum nor the continuum limit has been controlled.

From the research directory after §75, run these commands in order. The logs are SPINFOAM_RING_INTERFACE.txt, SPINFOAM_RING_RANK.txt, SPINFOAM_RING_CROSS.txt and SPINFOAM_RING_GAP.txt.

    julia --project=vendor/Effective-Spinfoam  --threads=6 -O1 test_ring_interface.jl ../output/SPINFOAM_RING_KERNEL.jls ../output/SPINFOAM_RING_INTERFACE.jls
    julia --project=vendor/Effective-Spinfoam  --threads=6 -O1 inspect_ring_rank.jl ../output/SPINFOAM_RING_INTERFACE.jls
    julia --project=vendor/Effective-Spinfoam  --threads=6 -O1 test_ring_cross_ratios.jl ../output/SPINFOAM_RING_INTERFACE.jls
    julia --project=vendor/Effective-Spinfoam  --threads=6 -O1 test_ring_cubic.jl ../output/SPINFOAM_RING_TRANSFER.jls


## 77. Transporting an isolated patch correction

### Constructing the patch

In §76 the inputs for each side came from whole triangulations. Here the left calculation uses only cells with vertices in {1,2,3,4,8,9,10} and their own intervals. The coarse patch has three 4-simplices. The two alternatives have five and seven. The tetrahedra (3,8,9,10) and (4,8,9,10) are open ends, and the ring triangle is on the patch boundary. Promote the two ends' eight spinor rays to variables by recomputing the affected end wedges. Retain their 16 real tangent coordinates and the common ring area, pin the internal rotation gauges and eliminate private variables and internal areas. Use the pseudoinverse of the Gram differential on each cut to choose representatives for the eleven coordinates of §76.

Write Pₗ for the resulting patch Hessian. The proposal is to store Δₗ = Pₗ − P₁ and update an ambient coarse Hessian A by A + Δₗ before computing the susceptibility χ = −eᵀ A⁻¹ e, where e selects the ring area. Only differences between patches with the same ends enter, so common boundary conventions cancel. The matrix update agreed with the independently assembled whole-region difference to relative error below 2.56 × 10⁻¹¹ for the original 18 combinations of left replacement, right triangulation and γ. We supplied no whole-region matrices to the patch solver.

### Changing the surroundings

We truncated the disk to n = 3, 4 and 5 triangles, leaving ring labels 8–10 unchanged, and shifted the first spatial coordinate of vertex 5 by +0.12, −0.08 and +0.15 respectively. The right endpoint of the interval is n. For each geometry we changed only the squared interval (3,5) by a fractional h of +10⁻⁵, −10⁻⁵ or +10⁻⁴. This produces a nonzero deficit at the ring while keeping the left patch fixed. The calculation verifies unchanged local intervals, matching boundary data, equal classical actions within 10⁻⁴⁵ and other bulk deficits below 10⁻³⁵. Together with two replacements and three γ values this gives 54 comparisons.

For each new coarse background we used the same saved patch matrices. Reduce A to five variables using §76's B and add (B⁺)ᵀ Δₗ B⁺ there, where B⁺ denotes the pseudoinverse. For scoring, assemble the refined triangulation independently. All errors below divide by the magnitude of the change between fine and coarse responses.

| Quadratic test | Largest relative error |
|---|---:|
| Reuse the original change of scalar susceptibility | 1.110 |
| Predict from the reduced coarse matrix and patch update | 3.44 × 10⁻¹¹ |
| Subtract the patch update from the full refined Hessian and recover the coarse response | 2.90 × 10⁻¹¹ |

The smallest scalar error was 0.0771. The inverse check is algebraic once additivity holds. It shows how to match the coarse response at this order. It does not select a preferred physical action or establish refinement invariance of the unmodified theory.

### Cubic transfer

We also retained the lifts from the eleven Gram and area coordinates into each patch. With y = −(A + Δₗ)⁻¹e, the combined cubic prediction is

    C_ambient(y) + C_patch,l(y) − C_patch,1(y).

Each C includes the second-order coordinate correction of §76. The isolated calculation promotes the external ring area to a source coordinate and includes the end wedges with the varying open rays. Unlike the five-coordinate quadratic test, this calculation uses all eleven coordinates. It evaluates directional contractions with reusable lifts, without constructing a tensor table. The independent direct vertex contraction on the combined geometry agreed within 1.48 × 10⁻¹¹ relative error across the 54 tests.

Against nonlinear stationary solutions, the largest relative error in the change of response was 0.014971 at quadratic order and 0.0001681 through cubic order. The cubic improved all 54 predictions. This is a comparison with the nonlinear interface solver on the same microscopic model. It is separate from the machine precision checks of the expansion coefficients.

### What has to be recalculated?

In a control, we changed the first spatial coordinate of vertex 1 by +0.16 or −0.12. This changes the patch on the side away from the cut, including its external boundary. Both cut tetrahedra retain exactly the same intrinsic intervals. We used the original five-triangle disk with right endpoint 4 or 5, two left changes and three γ values. On these flat geometries we probed susceptibility to a unit source rather than dividing by a zero deficit. In the 24 tests, using the old Δₗ caused relative errors of 1.72% to 7.44% of the response change. Recomputing only the two isolated patches forming the difference gave maximum error 3.38 × 10⁻¹¹. Thus the two cut shapes alone cannot determine which update to use.

These tests support reuse under changes outside a fixed patch. They do not cover overlapping replacements with changing cut geometry, multiple independent curvature sources, prefactors, or the sum over spins and stationary branches. A next falsifier is to compose isolated replacements in different orders with a shared, changing cut and check the resulting boundary action against direct elimination.

Run in the research directory after §76. Output logs are SPINFOAM_OPEN_PATCH.txt, SPINFOAM_PATCH_ENVIRONMENTS.txt, SPINFOAM_PATCH_CUBIC.txt and SPINFOAM_PATCH_INTERIOR.txt.

    julia --project=vendor/Effective-Spinfoam  --threads=6 -O1 test_open_patch.jl ../output/SPINFOAM_RING_INTERFACE.jls ../output/SPINFOAM_OPEN_PATCH.jls
    julia --project=vendor/Effective-Spinfoam  --threads=6 -O1 test_patch_environments.jl ../output/SPINFOAM_OPEN_PATCH.jls ../output/SPINFOAM_RING_INTERFACE.jls ../output/SPINFOAM_PATCH_ENVIRONMENTS.jls
    julia --project=vendor/Effective-Spinfoam  --threads=6 -O1 test_patch_cubic.jl ../output/SPINFOAM_PATCH_ENVIRONMENTS.jls
    julia --project=vendor/Effective-Spinfoam  --threads=6 -O1 test_patch_interior.jl ../output/SPINFOAM_OPEN_PATCH.jls

````
