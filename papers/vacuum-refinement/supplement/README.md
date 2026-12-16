# Reproducing the manuscript and finite checks

[Proof audit, counterexamples and remaining review](review.md) · [Paper overview](../README.md)

**Start here if you received a ZIP.** Extract the whole package and open a terminal in the supplement directory. No Git checkout is needed. The two commands below check the ordered propagation and routed return with Julia 1.12.3. The [local estimate guide](estimates.md) gives a separate procedure for the integral calculations. Rebuilding the PDF requires Tectonic and its TeX bundle.

~~~sh
julia --startup-file=no --compiled-modules=existing --check-bounds=yes -t1 -O1 julia/ordered_check.jl
julia --startup-file=no --compiled-modules=existing --check-bounds=yes -t1 -O1 julia/return_check.jl
~~~

Expect 23 assertions in the first run and 3,449 in the second. The ordered run prints a cumulative bound near 0.537618003. The second suite includes a negative control for inserting a projection too early.

## Exact revisions

The tested paper and Julia sources are in papers-repository commit `4285fabeb3f7eb9989ca6a19048902cc47702df4`. The code and corrected local-estimate archive are pinned at `43d81c97ecea51f02f4af9b3fe8de66174cae706`, the revision cited in the PDF. These are local Git identifiers. For a copy containing that history, the command below exports the verified manuscript and code without changing branches. It predates the final edits to this guide. Use the circulated package for the complete review documentation. A standalone copy of the supplement can skip this step.

~~~sh
git archive --format=zip --output=vacuum-4285fab.zip 4285fabeb3f7eb9989ca6a19048902cc47702df4 -- papers/vacuum-refinement
~~~

Extract the ZIP into an empty directory and enter `papers/vacuum-refinement/supplement`. The verified rebuild used Tectonic 0.15.0 with a cached TeX bundle. All 40 pages matched the saved PDF in extracted text and rendered pixels in the same PyMuPDF environment. PDF bytes may differ because of metadata. The [three diagrams](latex/figures.tex) are LaTeX source and require no artwork download.

## All eleven main suites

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
| [Spectral gap](julia/ordered_check.jl) | 23 | Directed ordered recursion, rim classes, final ratio |
| [Routed returns](julia/return_check.jl) | 3,449 | Full intermediate sum, fusion constraints and admissible children |

The tests share [disk contractions](julia/r262_disk.jl). The [reflected examples](julia/r265_caps.jl) and [source functions](julia/r267_response.jl) load through the entry points. Floating comparisons in the nested reflection test use absolute and relative tolerances of 1e-12. The finite grid illustrates the determinant argument. The proof in Section 6 uses the full compact set of unit vector pairs.

## Evidence and remaining checks

The base proof follows the separate research archive at revision `c7411d7200e717c2f19676e84d05d711936dff72`, including the corrected induction on the auxiliary sequence in Section 7. The archive identifiers below locate the derivations for review. No archive checkout is required for the Julia checks.

| Input | Research notes | What needs independent review |
| --- | --- | --- |
| H1 | R083, R178, R261, R265, R266 | Reconstruct the integrated Gram identity, normalization, channel order and end exchange with the stated dualities. |
| H2 | R250, R253, R262 | Verify the single-vertex Frobenius estimate with all channels open and the stated face weights. |
| H3 | R253, R262 | Check the absolute history majorant on both ends after subdivision and for fixed rims. |
| H4 | R254, R258, R261, R262 | Establish nonzero overlap after summing the signed histories for each maximizing connector, including zero and infinite cutoff. |
| Repeated factors | R266, R267 | Verify reflection with identical factors on each leaf and separate left and right vectors. |

These checks do not integrate a Lorentzian vertex, certify numerical values of the density constants or establish that physical boundary conditions select extremal eigenstates.

The extension uses R268–R270 as recorded at research revision `096c166c4681b151fba161929f07cbd40132e78e`. The [prescribed return](latex/midpoint.tex) needs the empty-column overlap (P) and, for regions, strip inputs (B). Review their sewn phases separately from H4. The [cut estimate](latex/information.tex) uses the absolute startup bound independently of adaptive reflection.

The [dilute interval](latex/factorization.tex) and [large-parameter estimate](latex/large-gamma.tex) follow R271–R272. The eleven test suites include 49,915 passing assertions, counting 186 repeated controls twice. The large-parameter suite embeds only the Fourier quadrature from R066 to avoid dependencies on the booster project. It omits the independent booster comparisons and other inherited R066 tests. Its first two inequalities check the corrected estimate 2 + 2√(7π) < 12 directly. Review the angular reanchoring, radial measure, sparse cycle factors and doubled complex normalization independently.

The [spectral argument](latex/spectral.tex) and [vacuum-column comparison](latex/vacuum-product.tex) use a deterministic local criterion for every real γ. Read the [estimate guide](estimates.md) for assumptions, coverage and the distinction between the 11 entry points above and the archived integral calculations.

## Scope of the reconstruction

The [foundation proofs](latex/foundations.tex) use R066–R067 for the unshifted representation and cycle projections, R081–R083 and R093 for ordered sewing, R116, R136, R138, R161 and R178 for scalar and wedge estimates, and R250–R253 for the angular and summability arguments. The [operator schedule](latex/schedule.tex) combines the trilinear comparison of R264 with the uniform rate of R266. Check the passage from the disk lower bound to the full relative error in this adaptation.

The paper uses one fixed vacuum routing map from R254. R255–R257 develop coherent routing and nonzero matching data. Those extensions require separate overlap, channel and carrier estimates. R258–R260 compare several choices of independent sites. The draft uses a direct binary newest-star lower bound and the unrestricted newest-star comparison from R261. It does not claim an estimate for every independently chosen set of older sites. The vacuum regional result omits the fixed matching extension of R268. The paper uses the reflected diagnostic of R269 and the general cut estimate of R270. Sections 14–15 use R511 and R513. The previous draft at `f6f19b7` contains the historical sampled route at γ = 0.37 and the separate prepared-loop and fluctuation work. Those results are outside the proofs in this edition.

## Building the paper

Run from this directory with Tectonic 0.15.0 and its TeX bundle.

~~~sh
tectonic --outdir .. latex/regulator-independent-growth-and-a-uniform-spectral-gap-in-refined-lorentzian-eprl-spin-foams.tex
~~~
