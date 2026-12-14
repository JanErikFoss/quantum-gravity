# Two tensor poles and a local gravitational cut

[Manuscript](../README.md) · [Supplement](README.md)

These excerpts preserve original notation and historical cross-references. Commands and paths inside them refer to the originating workspace. SHA-256 covers the cited lines joined by LF without a final newline.

## README.md lines 8528-8557

Source file · Quantum gravity research/README.md

SHA-256 · 2b77c8622a5cb9f020c79a0b3a23e9f1118dd545727c1ad2554d8ebbc8e4575c

````text
```powershell
& $julia --project=vendor/Effective-Spinfoam spinfoam_uniform_mesh_fast_determinant.jl --grids
```

#### Recovering the local two-graviton pinch from the microscopic kernel

The previous cut benchmark assumed on-shell graviton phase space. I now obtain the corresponding **local pinch contribution** by integrating loop energy with the regular-branch microscopic propagator. I rotate the tensor source separately for each internal momentum direction and use squared-length, nonmetric area and group-spinor Schur reductions on the periodic motif. The two metric polarizations are canonically normalized so that their leading inverse propagator is `(ω²−r²) I`. Here the external center-of-mass energy is 2 in the scaled units, the pinching radial momentum is `r=1`, and `λ` scales the lattice momentum compared to the inverse mesh length. The numerator is held at its on-shell value from the independently reconstructed four-graviton tree. This extracts the possible leading nonanalytic term. It is not an attempt to extend those trees to all off-shell momenta or to evaluate the entire loop.

At finite `λ`, evaluate the two-by-two inverse propagator near `ω=r` and form the affine matrices `L=∂ωK` and `P=−L⁻¹K(r)`, so the pole approximation is `[(ω−r)I−P]⁻¹ L⁻¹`. This includes noncommuting polarization matrices and uses the microscopic kernel separately at opposite spatial momenta. All measured eigenfrequencies of `P` are below the real axis. Closing the loop-energy contour for `i∫dω/(2π)` then gives

```text
[(E−2r)I−P₁⊗I−I⊗P₂]⁻¹ (L₁⁻¹⊗L₂⁻¹).
```

No delta function or cut rule is inserted. Freezing the leading dispersive and residue coefficients in the radial neighborhood, apart from the kinematic `1/r` per residue, makes the radial integral a matrix log difference. For a fixed half-window `R` containing the pinch, the logarithm difference tends to `−iπ I/2` as `λ→0` because the spectrum approaches zero from below and `Lᵢ→2I` at `r=1`. Taking `−2 Im`, the radial measure and the identical-particle factor then give `1/(32π)` times the angular integral of the canonical squared tree. This obtains the same leading coefficient as cutting the two massless lines. The analytic reduction is local to the two regular propagator poles. It says nothing about other pinch loci unless they are excluded separately. [Cutkosky's original discontinuity argument](https://doi.org/10.1063/1.1703676) · [One-loop gravitational cuts](https://arxiv.org/abs/hep-th/9811140)

For the measured window `|cos θ|≤0.6`, the loop result is `0.97675, 0.99409, 0.99851` of the predicted cut on matched angular nodes as `λ` is successively halved from 0.035 to 0.00875. At `|cos θ|≤0.8` the ratios are `0.97588, 0.99388, 0.99846`. Halving the fixed radial window retains the same limit, with larger finite-spacing tails. Using the holonomy-adjusted microscopic kernel changes the last ratios by around `8e−7` and `6e−7`, respectively. The angular calculation uses two azimuths at finite mesh spacing. At leading order the continuum check is azimuth independent. At the wider window the seven-node angular rule also has a visible error relative to the analytic angular integral. A twelve-node run at `λ=0.004375` resolves that effect and gives `4.15089363` and `8.45336182`, both within 0.04% of the analytic targets.

The direct real-energy quadrature gives an independent check of the pole fit. Along one oblique spatial axis at the pinching radius, keep the full frequency-dependent microscopic Schur kernels in the real integral for `(ω−1)/λ²∈[−320,320]`. The discrepancy from the affine result on the same window is 0.203% at `λ=0.035` and 0.059% at `λ=0.0175`. The window itself omits about 3.2% of the complex affine integral norm, so it is not used as an infinite-window cut. A direct two-dimensional real rectangle in scaled energy and radial momentum agrees with the same-node affine model to 1.35% and 0.36%, respectively. Its coarse quadrature is not accurate enough for an independent infinite-window normalization. As a radial check I also recompute the affine pencils at shifted radii instead of assuming the `r³` pole dependence.

I solve for the exact microscopic roots and residues at the pinching radius on both sides of one oblique pair of directions. At `λ=0.035` the shifts on the two lines are quite different, so treating them as identical scalar propagators would discard a measurable lattice effect. Nevertheless the sums of their residue matrices approach `I/2`. The exact-pole radial contraction with the shifts and residues held at that radius gives `0.99351` and `0.99837` of the directional target on the two scales. Around each positive-frequency pair, a sampled argument-principle contour has winding two in the TT determinant and winding zero in the eliminated five-edge and four-metric auxiliary blocks. This is a numerical contour check, not an all-frequency pole theorem. The non-TT dressing of those residues decreases by approximately four per halving. Finally the rounded cut is not a true jump on the real axis at fixed `λ`. Evaluating the two boundary values much closer to the real axis than the measured widths gives a tiny difference. Evaluating on opposite sides of the shifted cut gives a difference approaching the limiting jump as the widths go to zero. For the smaller tested `λ`, representative ratios of those two differences to the limiting jump are `2.74e−5` and `0.984`.

This demonstrates more than reconstructing the cut from two continuum amplitudes alone, because the energy pinch, sign and residue weights are extracted from the microscopic inverse. It does **not** yet compute the complete interacting one-loop spin-foam amplitude. The numerator is frozen from the regular tree, the contours are local, and the projected measure, other sectors, hard modes and UV subtractions are not included. A four-dimensional two-graviton cut would not by itself fix rational or analytic terms in the full amplitude, even if all its discontinuities matched. The one-loop all-plus amplitude is a useful independent test of those terms. [All-plus one-loop graviton amplitudes](https://arxiv.org/abs/hep-th/9809160)

```powershell
& $julia --project=vendor/Effective-Spinfoam spinfoam_uniform_mesh_loop_pinched.jl
& $julia --project=vendor/Effective-Spinfoam spinfoam_uniform_mesh_loop_pinched.jl --refine-angular
& $julia --project=vendor/Effective-Spinfoam spinfoam_uniform_mesh_loop_pinched.jl --holonomy
& $julia --project=vendor/Effective-Spinfoam spinfoam_uniform_mesh_loop_pinched.jl --direct-energy
& $julia --project=vendor/Effective-Spinfoam spinfoam_uniform_mesh_loop_pinched.jl --real-patch
````

## SPINFOAM_CUT_PRECISION_AND_NATIVE_LOOP_ENERGY.md lines 3-49

Source file · output/SPINFOAM_CUT_PRECISION_AND_NATIVE_LOOP_ENERGY.md

SHA-256 · 6250653cd5be4483b780ee4a8e4ecede1131c72a1360af9cdc8c11c4631e3b0b

````text
## Stabilizing the sewn two-graviton cut

At fine spacing the two Regge tensor poles almost coincide. Two different double-precision pole routines had given cut values that differed by about 1.5% at n=1024. Small full-pencil residuals did not resolve that disagreement. A nearly degenerate polarization basis and root location can both be inaccurate despite such residuals.

The new pole calculation assembles the bare Regge Hessians with 256-bit geometry, constrains the two transverse-traceless readouts, and takes the Hermitian 2×2 Schur response in the real frequency variable. A Cholesky factor of its frequency slope defines the physical local normalization. The two branches are then separately refined using the nonlinear determinant and its analytic frequency derivative. The pair center supplied by double precision is only a seed. The radial momentum is retuned using the new frequencies, so it still conserves energy with all four external frequencies on their own poles. The numerator is the previously assembled Regge tree. This is still a sewn-tree prediction for a cut, not a loop-derived discontinuity.

| Inverse spacing | Angular rule | Pole method | Lattice target | Matched Einstein target | Relative difference |
| ---: | ---: | --- | ---: | ---: | ---: |
| 512 | 3 × 6 | High precision | 0.0096125331 | 0.0096131167 | −0.00607% |
| 1024 | 3 × 6 | High precision | 0.0096141172 | 0.0096131167 | +0.01041% |
| 1024 | 5 × 10 | Double precision | 0.0096041878 | 0.0096461202 | −0.43471% |
| 1024 | 5 × 10 | Double precision, slope-orthogonalized diagnostic | 0.0097509829 | 0.0096437179 | +1.11228% |
| 1024 | 5 × 10 | High precision | 0.0096450685 | 0.0096437179 | +0.01400% |

All high-precision rows close real energy to better than 5e-16 on this grid. The fine-grid continuum integral changes by 0.00282% on doubling both angular node counts. The coarse angular rule is not sufficiently accurate for an absolute cut: its continuum reference moves by 0.321% on doubling. The quoted discrepancies compare the two theories on the *same* angular rule and incoming polarization. This controls the specific instability that moved the cut at n=1024. It does not establish a convergence order or prove that this probability sum exhausts the intermediate states.

Repeating the 3 × 6 runs with the *internal tree inverses* also assembled and solved at 256-bit precision changes the cut by only 1.12e-7 (n=512) and 3.41e-7 (n=1024) of the Einstein target. This separates the dominant external pole-basis effect from the much smaller effect of the ordinary double-precision internal solve. The small positive and negative residuals do not yet justify a fit to a convergence order.

## Direct two-line energy integral with the exact native stencil

For opposite real spatial momenta and one real total energy, project each native resolvent onto the two tensor readouts. Use the full holomorphic Laurent kernel, not an affine approximation to the pole. Keep the second line at the complementary energy. Its poles in the loop-energy variable are on the opposite side from those of the first line. Only a finite analytic patch around this pair is under study.

Three evaluations can be compared. The first is direct real-axis quadrature. The second closes the finite patch in the upper half-plane and subtracts the arc after computing the coupled matrix residue on an enclosing rectangle. The third encloses each pole separately in a small circle. The audit also reports what is lost if both resolvents are replaced by their individual pole parts. Dyadic panels on the real axis are necessary because resolving the peak without resolving the tails on larger scales is not sufficient at small widths.

The exact fixed-spatial-momentum stencil has only three temporal powers. Their matrices can be cached with a common sparse pattern. At real spatial momenta an additional optimization eliminates the passive coordinates once. The retained tensor readout then sees the same response through a smaller Schur pencil, still with its exact frequency dependence. These are numerical reductions, not infrared or polarization approximations.

| Inverse spacing | Response used in the patch | Real-axis vs closed contour | Separate pole circles vs enclosed pair | Relative error from discarding regular line parts |
| ---: | --- | ---: | ---: | ---: |
| 128 | Direct Schur pencil and dyadic real panels | 1.43e-6 | 1.72e-6 | 0.00365 |
| 256 | Direct Schur pencil and dyadic real panels | 3.14e-5 | 5.78e-5 | 0.000908 |
| 512 | Direct Schur pencil and dyadic real panels | 2.75e-4 | 0.00187 | 0.000294 |
| 512 | Cauchy reconstruction of the inverse TT response | 6.08e-13 | 6.38e-12 | 0.000227 |
| 1024 | Cauchy reconstruction with precise contour solves | 8.37e-12 | 1.15e-11 | 0.0000567 |

The direct fine run fails the 1e-4 audit. Its relative difference between real-axis quadrature orders is 1.30e-4 even after dyadic segmentation. Instead of evaluating the almost singular propagator at every real point, build its *inverse* TT Schur response on a contour safely away from the poles. Reconstruct that analytic matrix by its Cauchy coefficients and invert only the resulting 2×2 matrix near the poles. This differs from approximating the line by an affine pole. It retains frequency-dependent regular terms and samples the full Schur stencil. At n=512 two different reconstruction contours give real-axis integrals agreeing to 7.82e-6 relative. The 6.08e-13 closure in the table is an integration check inside a fixed reconstruction, not the accuracy of the original stencil. Between reconstructions the pole estimates can move by several nanounits while the smallest pole width is about 1.55e-6. The relative effects of that movement must be measured using the whole loop, not inferred from the raw matrix residual. [Imakura, Du and Sakurai, contour-integral eigensolvers](https://arxiv.org/abs/1510.02572)

At n=1024 the double-precision contour version fails the held-out inverse-response check. The corrected version assembles the fixed implemented Laurent coefficients and phase factors in BigFloat and uses a double-precision factor only to precondition iterative refinement of the full bordered solve. The maximum refined residual at the chart samples is 7.33e-30. The two independent radii then give integrated results within 4.17e-13, while changing the real-axis quadrature order changes the result by 9.08e-9. These are numerical checks of the implemented stencil, not uncertainties on the spin-foam model. The largest pole shift from the original estimate is 1.33e-8, compared with a smallest width of 3.87e-7.

Using the accepted energy calculation at each spacing, replacing the full lines by their two pole parts misses roughly four times less of the finite-patch matrix norm each time the spacing is halved. This is consistent with the inferred local pinch being dominated by the two poles as their widths shrink. It is not an exclusion test for all the other momenta, external energies or branches.

Earlier periodic tests in the workspace already contracted microscopic tree numerators with affine two-line energy and radial integrals. This test is different. It checks the non-affine, exact hybrid stencil against independent energy-integration routes before combining it with a numerator. It does not supersede the older radial or numerator tests.

These computations isolate the two tensor line factors of one pinch. They do not include the complete loop vertices, other possible poles over the whole momentum domain, gauge determinants, or a spin-foam measure. The positive cut test requires those ingredients or a derivation that excludes their contributions to the specified discontinuity. The use of an on-shell cut as a test of an independently calculated discontinuity follows the distinction in the original cutting rules. [Cutkosky, Singularities and Discontinuities of Feynman Amplitudes](https://doi.org/10.1063/1.1703676)

### Route from this check to a loop numerator

The useful next object is an off-shell transition between the two internal tensor lines, obtained as a mixed variation of the background Hessian. For an external pair \(u_1,u_2\), the second stationary variation of the background is \(y_{12}=-K^{-1}T_3(\cdot,u_1,u_2)\), so the mixed Hessian insertion is \(K_{12}=T_4(\cdot,\cdot,u_1,u_2)+T_3(\cdot,\cdot,y_{12})\). Eliminating the single-insertion intermediate lines gives the transition
````
