# Reproducing the manuscript and finite checks

[Proof audit and counterexamples](review.md) · [Paper overview](../README.md)

Extract the whole package and open a terminal in the supplement directory. No Git checkout is needed. Start with the analytical comparison in Appendix B and its independent Julia replay below. The next two commands check the older ordered comparison and the routed return. Julia 1.12.3 with its standard libraries suffices. See [local estimates](estimates.md) for the separate integral checks.

~~~sh
julia --startup-file=no --compiled-modules=existing --check-bounds=yes -t1 -O1 julia/envelopes.jl
julia --startup-file=no --compiled-modules=existing --check-bounds=yes -t1 -O1 julia/ordered_check.jl
julia --startup-file=no --compiled-modules=existing --check-bounds=yes -t1 -O1 julia/return_check.jl
~~~

Expect 113, 23 and 3,449 assertions respectively. The first suite brackets fourth roots with integers and checks the scalar bounds using rationals. Its examples with floating point concern synthetic probability laws only. The second suite prints a cumulative bound near 0.537618003 for the previous comparison. The last suite includes a negative control for inserting a projection too early.

## Exact revisions

The [earlier paper and source](https://github.com/JanErikFoss/quantum-gravity/tree/079887ffa3c261c43cc4985700a3cd0ccdb597f6/papers/refinement-spectral-gap) use the original 0.56 comparison. The old [code and local archive](https://github.com/JanErikFoss/quantum-gravity/tree/765c294d98320c43ab4124ef572ba1983f13f4e6/papers/refinement-spectral-gap/supplement) are preserved. This revision adds a short analytical proof, a 0.52 bound and leading-state concentration. The revised PDF pins the [Julia checks, local estimates guide and archive](https://github.com/JanErikFoss/quantum-gravity/tree/a49090e0f10cc63e0fe019fc9ed23e99ebb6312d/papers/refinement-growth-and-spectral-gap/supplement) at `a49090e0f10cc63e0fe019fc9ed23e99ebb6312d`. For a matching manuscript export the tree containing the revised PDF as described below.

To export the paper with this guide from a checkout of the repository, run the following at the repository root.

~~~sh
git archive --format=zip --output=refinement-growth-and-spectral-gap.zip HEAD -- papers/refinement-growth-and-spectral-gap
~~~

Extract into an empty directory and enter `papers/refinement-growth-and-spectral-gap/supplement`. The [figures](latex/figures.tex) are included as LaTeX. Rebuild with Tectonic 0.15.0 and its TeX bundle. Metadata may differ across builds.

## All twelve main suites

Run from this supplement directory with Julia 1.12.3. The checks use only standard libraries, fixed seeds and local includes. Run each entry point in its own process.

The clean replay used an empty first depot with the standard library path retained, one OpenBLAS thread and Julia options `--compiled-modules=existing --check-bounds=yes -t1 -O1`. The commands below use those same Julia options.

~~~sh
julia --startup-file=no --compiled-modules=existing --check-bounds=yes -t1 -O1 julia/adversarial.jl
julia --startup-file=no --compiled-modules=existing --check-bounds=yes -t1 -O1 julia/r261_sewing.jl
julia --startup-file=no --compiled-modules=existing --check-bounds=yes -t1 -O1 julia/r266_validate.jl
julia --startup-file=no --compiled-modules=existing --check-bounds=yes -t1 -O1 julia/r267_validate.jl
julia --startup-file=no --compiled-modules=existing --check-bounds=yes -t1 -O1 julia/r268_validate.jl
julia --startup-file=no --compiled-modules=existing --check-bounds=yes -t1 -O1 julia/r269_validate.jl
julia --startup-file=no --compiled-modules=existing --check-bounds=yes -t1 -O1 julia/r270_validate.jl
julia --startup-file=no --compiled-modules=existing --check-bounds=yes -t1 -O1 julia/r271_validate.jl
julia --startup-file=no --compiled-modules=existing --check-bounds=yes -t1 -O1 julia/r272_validate.jl
julia --startup-file=no --compiled-modules=existing --check-bounds=yes -t1 -O1 julia/ordered_check.jl
julia --startup-file=no --compiled-modules=existing --check-bounds=yes -t1 -O1 julia/envelopes.jl
julia --startup-file=no --compiled-modules=existing --check-bounds=yes -t1 -O1 julia/return_check.jl
~~~

| Entry point | Assertions | Scope |
| --- | ---: | --- |
| [Independent controls](julia/adversarial.jl) | 152 | Odd-spin paths, Gram reconstruction, overlap counterexamples, angular margins, signed vectors |
| [Nine-face sewing](julia/r261_sewing.jl) | 40,260 | Geometry using [copied labels](julia/r254_lift.jl) and competing tensor powers |
| [Reflection](julia/r266_validate.jl) | 559 | 186 base tests, 132 nested reflections, 180 tensor comparisons, 13 exponent and tree checks, 48 operator comparisons |
| [Occupation](julia/r267_validate.jl) | 4,154 | 3,942 seam and source checks, 212 checks of signs, degeneracy and response |
| [Midpoint](julia/r268_validate.jl) | 352 | Includes 186 repeated base checks, 18 connector, 28 ordering and 120 regional tests |
| [Reflected disks](julia/r269_validate.jl) | 81 | Doubled amplitudes and covariance witnesses |
| [Information](julia/r270_validate.jl) | 130 | Nuclear norm, truncation and conditional information |
| [Activity](julia/r271_validate.jl) | 106 | Recursion, rational entry test and cubic coefficient |
| [Large parameter](julia/r272_validate.jl) | 649 | Trace, fusion, support and first-join inequalities |
| [Analytical estimates](julia/envelopes.jl) | 113 | Scalar tails, compression, sector selection and concentration controls |
| [Previous gap comparison](julia/ordered_check.jl) | 23 | Independent three-dimensional recursion through dimension 40 |
| [Routed returns](julia/return_check.jl) | 3,449 | Full intermediate sum, fusion constraints and admissible children |

The tests share [disk contractions](julia/r262_disk.jl). The [reflected examples](julia/r265_caps.jl) and [source functions](julia/r267_response.jl) load through the entry points. Floating comparisons in the nested reflection test use absolute and relative tolerances of 1e-12. The finite grid illustrates the determinant argument. The proof in Section 3.2 uses the full compact set of unit vector pairs.

## Evidence and remaining checks

The base proof follows the separate research archive at revision `c7411d7200e717c2f19676e84d05d711936dff72`, including the corrected induction on the auxiliary sequence in Section 3.3. The archive identifiers below locate the derivations for review. No archive checkout is required for the Julia checks.

| Input | Research notes | What needs independent review |
| --- | --- | --- |
| H1 | R083, R178, R261, R265, R266 | Reconstruct the integrated Gram identity, normalization, channel order and end exchange with the stated dualities. |
| H2 | R250, R253, R262 | Verify the single-vertex Frobenius estimate with all channels open and the stated face weights. |
| H3 | R253, R262 | Check the absolute history majorant on both ends after subdivision and for fixed rims. |
| H4 | R254, R258, R261, R262 | Establish nonzero overlap after summing the signed histories for each maximizing connector, including zero and infinite cutoff. |
| Repeated factors | R266, R267 | Verify reflection with identical factors on each leaf and separate left and right vectors. |

These checks do not integrate a Lorentzian vertex, certify numerical values of the density constants or establish that physical boundary conditions select extremal eigenstates.

The extension uses R268–R270 as recorded at research revision `096c166c4681b151fba161929f07cbd40132e78e`. The [prescribed return](latex/midpoint.tex) needs the empty-column overlap (P) and, for regions, strip inputs (B). Review their sewn phases separately from H4. The [cut estimate](latex/information.tex) uses the absolute startup bound independently of adaptive reflection.

The [dilute interval](latex/factorization.tex) and [large-parameter estimate](latex/large-gamma.tex) follow R271–R272. The twelve test suites include 50,028 passing assertions, counting 186 repeated controls twice. The large-parameter suite embeds only the Fourier quadrature from R066 to avoid dependencies on the booster project. It omits the independent booster comparisons and other inherited R066 tests. Its first two inequalities check the corrected estimate 2 + 2√(7π) < 12 directly. Review the angular reanchoring, radial measure, sparse cycle factors and doubled complex normalization independently.

The [spectral argument](latex/spectral.tex) uses [scalar upper bounds](latex/envelopes.tex) and the same compression at each scale. [Leading-state concentration](latex/occupation.tex) and [vacuum-column factorization](latex/vacuum-product.tex) use different normalizations. Inspect the full chain in Sections 4–5 and Appendices A–C. The [analytical local reduction](latex/local-tail.tex) provides a sufficient test for (L) using the single-vertex Frobenius bound. The archived calculations use different, sharper estimates. [The guide to (L)](estimates.md) describes the remaining local verification.

## Scope of the reconstruction

The [foundation proofs](latex/foundations.tex) use R066–R067 for the unshifted representation and cycle projections, R081–R083 and R093 for ordered sewing, R116, R136, R138, R161 and R178 for scalar and wedge estimates, and R250–R253 for the angular and summability arguments. The [operator schedule](latex/schedule.tex) combines the trilinear comparison of R264 with the uniform rate of R266. Check the passage from the disk lower bound to the full relative error in this adaptation.

The paper uses one fixed vacuum routing map from R254. R255–R257 develop coherent routing and nonzero matching data. Those extensions require separate overlap, channel and carrier estimates. R258–R260 compare several choices of independent sites. The draft uses a direct binary newest-star lower bound and the unrestricted newest-star comparison from R261. It does not claim an estimate for every independently chosen set of older sites. The vacuum regional result omits the fixed matching extension of R268. The paper uses the reflected diagnostic of R269 and the general cut estimate of R270. The new comparison develops the R511 and R513 recursions. The leading-state concentration proof incorporates R2036 from research commit `de82142`. The previous draft at `f6f19b7` contains the historical sampled route at γ = 0.37 and the separate prepared-loop and fluctuation work. Those results are outside the proofs in this edition.

## Building the paper

Run from this directory with Tectonic 0.15.0 and its TeX bundle.

~~~sh
tectonic --outdir .. latex/regulator-independent-growth-spectral-isolation-and-typical-spin-occupation-in-lorentzian-eprl-refinement.tex
~~~
