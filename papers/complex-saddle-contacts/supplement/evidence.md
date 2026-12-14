# A fold and two signed contacts in a Lorentzian saddle continuation

[Manuscript](../README.md) · [Supplement](README.md)

These excerpts preserve original notation and historical cross-references. Commands and paths inside them refer to the originating workspace. SHA-256 covers the cited lines joined by LF without a final newline.

## SPINFOAM_SLAB_OVERLAPPING_REFINEMENT.md lines 636-654

Source file · output/SPINFOAM_SLAB_OVERLAPPING_REFINEMENT.md

SHA-256 · ca929fbec5833f6e6385b637f1174e88e227ebae089157aba0e41abc382c1620

````text
### Numerical identification of the fold

The augmented Newton equations for \((h,s,v)\) include the hard gradient, the hard precision acting on \(v\), and one linear normalization of \(v\). Descending in the smallest hard singular value first puts the augmented solve in its local convergence region. For the negative-curvature geometry above, the solution is
\[
s_*=1.0384882743-0.3311144345i .
\]
The largest residual is \(2.20\times10^{-9}\). The bottom hard singular value is \(3.27\times10^{-10}\), while the next is \(0.31191\). In the solver's chosen normalization of \(v\), the mixed coefficient \(b\) is \(-1.08263+0.35489i\) and the cubic coefficient \(c\) is \(0.000333732+0.0000750054i\). The wedge-pairing disk estimate is \(0.1093\). The real scaled action at the fold is \(-2.61773\) relative to the principal saddle, so the fold lies well inside the active soft integration region.

Following the two roots on circles about \(s_*\) exchanges the conditional saddles after one circuit and returns to the starting root after two. This happens on all three radii below. At the smallest radius the two roots start \(7.13\) apart in the infinity norm of the Gaussian coordinates, and their one- and two-circuit endpoint mismatches with the expected roots are \(6.1\times10^{-5}\) and \(2.6\times10^{-5}\).

| Circle radius | Measured magnitude of action splitting | Cubic prediction |
| ---: | ---: | ---: |
| \(0.020\) | \(0.358491\) | \(0.350683\) |
| \(0.010\) | \(0.125164\) | \(0.123985\) |
| \(0.005\) | \(0.044022\) | \(0.043835\) |

The prediction is \((4/3)|b|\sqrt{2|b|/|c|}\,|s-s_*|^{3/2}\). The discrepancy decreases from \(2.23\%\) to \(0.43\%\) as the circle contracts. This gives numerical evidence for a simple fold, including the expected saddle exchange and \(3/2\) splitting. An Airy representation for the pair is now a specific route to test. The signed combination inherited from the original microscopic real cycle still needs to be determined. [Fold location and two-circuit tests](SPINFOAM_METRIC_JOINT_FOLD_NEGREF.txt) · [Chester, Friedman and Ursell's construction](https://doi.org/10.1017/S0305004100032655)

    julia --project=vendor/Effective-Spinfoam --threads=1 -O1 audit_overlap_metric_joint_fold.jl WIDTH CURVATURE .0003125 .125 FLAT 0 -1 2.45
````

## SPINFOAM_SLAB_OVERLAPPING_REFINEMENT.md lines 2279-2296

Source file · output/SPINFOAM_SLAB_OVERLAPPING_REFINEMENT.md

SHA-256 · 2f87f3af1cb05eeca9af90711080380e3495521a81b1da653251ba488f57ed93

````text
## 56. Matching the returning trajectory near the Stokes crossing

At x = 0.05404803763856271, the split trajectory agrees with the earlier trajectory via saddle 1. It remains 8.4228432113 chart units from the direct contact. This is numerical evidence for the proposed identification at a common selector. The last part of the continuation required a new initial guess, so branch identity over the entire interval is still conditional.

**How the comparison works.** The 80/48 scan reached x = 0.05404468166473 with sizeable flow residuals and stopped on the next large correction (3.71 in log clock). Extrapolate the incoming displacement in x from two earlier checkpoints, keeping the slow coordinate at 4.383090049187. Estimate the clock by square-root scaling in the distance from the crossing. Initialize the upper part by solving for the stable projection of the extrapolated entry with a free real terminal point. Then correct both intervals and their duration together. The calculation shares the stationary points, action, chart and boundary conditions with the earlier construction. It does not impose either earlier terminal vector. The saved matched path enters only in the comparison.

The outgoing grid uses t = s / (g + (1−g)s) for Chebyshev coordinate s and u = u₀ + (1−u₀)t. Differentiation and interpolation include the change of coordinate. Eighteen polynomial checks exercise the map and derivative. For the incoming comparison, locate the nearest sampled neighborhood on the new curve and minimize distance locally within it. All 193 old incoming nodes map in order. For the outgoing comparison, use 257 samples equally spaced in log u across the common flow time, with no time shift.

| incoming / outgoing panels | g | maximum incoming distance | maximum outgoing distance | terminal distance | outgoing midpoint residual |
|---|---:|---:|---:|---:|---:|
| 144 / 224 | 1 | 1.98e-7 | 3.47e-5 | 4.18e-9 | 4.50e-5 |
| 144 / 192 | 6 | 2.20e-10 | 1.64e-7 | 2.99e-11 | 2.42e-7 |
| 176 / 320 | 4 | 1.62e-10 | 2.77e-8 | 1.37e-12 | 2.83e-13 |

The first trial used scan index 8 and failed the trajectory, drift and flow checks. The second used index 11, so grid grading was not the only change. The last solve refined the second and moved its endpoint by 3.09e-11. Both graded runs passed all eight comparison checks. The final maximum incoming midpoint residual was 2.87e-12, join mismatch 1.43e-14 and phase variation below 5e-14. At the 176 incoming and 321 outgoing nodes the Wick tail estimate stayed below 3.69e-14 with margin above 170.

**Orientation sensitivity.** At 192/192 transport steps the graded solution gave −1. At 288/288 the same sign came with an unacceptable first-step direction cosine of 0.688. On the final solution, 128 incoming steps and 192 or 288 outgoing steps gave −1 with minimum cosine above 0.9999 and projected floors near 0.693. Starting at incoming grid coordinate 0.012 on the 144/192 solution gave −1 at 288/288 with minimum cosine 0.99998. This supports sensitivity near the initial saddle. It leaves the exact small-time error unbounded.

````

## SPINFOAM_SLAB_OVERLAPPING_REFINEMENT.md lines 2376-2398

Source file · output/SPINFOAM_SLAB_OVERLAPPING_REFINEMENT.md

SHA-256 · f5b45df28679b2d6eff7328c5fb115d3f5c0b9fcfe643f637c6e276c4d494008

````text
## 58. Two signed contacts under a boundary shape change

Rebuild the fine geometry with the packet displacement (flat × u + d × v)/8, v = −1. Hold the spin scale, gamma, packet width prescription, aperture 32, topology and the original conditional chart fixed. Recompute the geometry, microscopic frames, spin widths, phases and face weights. At u = 0 the reference areas, widths and carrier phases reproduced exactly. At u = 0.05 the edge ratios to the control range from 0.99983652 to 1.00010742 and area ratios from 0.99991117 to 1.00008708. Thus this is a small nonuniform deformation. The minimum singular value of the concatenated orthonormal chart and gauge bases at that shape is 0.999949. This checks local transversality to the gauge directions at the geometric origin.

**Crossing scan.** A direct jump from zero to 0.05 triggered the Newton step guard. Restart from the reference crossing and take smaller steps separately for positive and negative u. Solve both conditional stationary equations and equality of their phases simultaneously. All 23 samples passed the crossing checks. The real action gap stayed positive and the phase slope negative. The selector is the same chart coordinate throughout.

| u | crossing x | Re(S₁−S₃) | phase slope |
|---:|---:|---:|---:|
| −0.05 | 0.05283332286 | 3.925497 | −26.1047 |
| 0 | 0.05404811764 | 3.880887 | −26.1507 |
| 0.05 | 0.05525232818 | 3.836461 | −26.1955 |

**Real contacts.** The direct jump of the two-interval trajectory also failed its step guard. Continue instead through u = 0.005, 0.012, 0.025, 0.035 and 0.05, using the slope ratio to keep the positive phase gap approximately fixed. At the last shape, x = 0.05521636099444 and Δ = 0.0009419082. Refinement from 96/112 to 144/192 panels moved the returning endpoint by 4.33e-10 or less. The maximum midpoint flow residual was 1.16e-10. The sampled Wick tail estimate stayed below 3.66e-14 with margin above 170. The §57 prediction at t = 0.120006 gave a relative fast-vector error of 0.736% and normalized distance error of 6.26e-9 or less.

A solve from the linearized terminal condition stalled. Using the original direct orbit as the initial guess yielded a distinct solution on the new geometry. Its maximum midpoint residual was 1.49e-12 or less. Both trajectories start at exactly the same changed lower saddle in the calculation. Their terminal vectors are separated by 8.287665 chart units. The imaginary norms in microscopic variables are below 1.51e-17.

| Contact | Sign at 96 and 128 steps per interval | Projected floor at 128 |
|---|---:|---:|
| Direct | +1 | 0.14373 |
| Returning | −1 | 0.69320 |

These two contacts cancel in their signed subtotal. The test does not enumerate other intersections or resolve boundary contributions. It also does not establish a connecting orbit exactly at the new phase crossing. Both seeds come from the original geometry. A larger deformation, a separately constructed chart and a second triangulation would test the scope of this result. A physical amplitude still requires the omitted density and control of all contributing sectors.

````
