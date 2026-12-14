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
