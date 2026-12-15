# Reproducing the finite checks

[Proof audit, counterexamples and remaining review](review.md) · [Paper overview](../README.md)

The tested paper and Julia sources are in papers-repository commit `c8d9dd6a87ad38bf87303dac0f11db7d266baba3`. The Julia sources are unchanged from `252c3b79c9b11b1c7ad6c860248813745c312f72`, the code revision cited in the PDF. These are local Git identifiers. For a copy containing that history, the following commands export the exact paper into a fresh directory without changing branches. A standalone copy of the supplement can skip this step.

~~~sh
git archive --format=zip --output=vacuum-c8d9dd6.zip c8d9dd6a87ad38bf87303dac0f11db7d266baba3 -- papers/vacuum-refinement
~~~

Extract the ZIP into an empty directory and enter `papers/vacuum-refinement/supplement`. The verified rebuild used Tectonic 0.15.0 with a cached TeX bundle. All 41 pages matched the saved PDF in extracted text and rendered pixels in the same PyMuPDF environment. PDF bytes may differ because of metadata. The [three diagrams](latex/figures.tex) are LaTeX source and require no artwork download.

Run from this supplement directory with Julia 1.12.3. The checks use only standard libraries, fixed seeds and local includes. Run each entry point in its own process.

The clean replay used an empty first depot with the standard library path retained, one OpenBLAS thread and Julia options `--compiled-modules=existing -t2 -O1`. The commands below use those same Julia options.

~~~sh
julia --startup-file=no --compiled-modules=existing -t2 -O1 julia/adversarial.jl
julia --startup-file=no --compiled-modules=existing -t2 -O1 julia/r261_sewing.jl
julia --startup-file=no --compiled-modules=existing -t2 -O1 julia/r266_validate.jl
julia --startup-file=no --compiled-modules=existing -t2 -O1 julia/r267_validate.jl
julia --startup-file=no --compiled-modules=existing -t2 -O1 julia/r268_validate.jl
julia --startup-file=no --compiled-modules=existing -t2 -O1 julia/r269_validate.jl
julia --startup-file=no --compiled-modules=existing -t2 -O1 julia/r270_validate.jl
julia --startup-file=no --compiled-modules=existing -t2 -O1 julia/r271_validate.jl
julia --startup-file=no --compiled-modules=existing -t2 -O1 julia/r272_validate.jl
julia --startup-file=no --compiled-modules=existing -t2 -O1 julia/r292_validate.jl
julia --startup-file=no --compiled-modules=existing -t2 -O1 julia/r292_checkboxes.jl
julia --startup-file=no --compiled-modules=existing -t2 -O1 julia/r293_validate.jl
julia --startup-file=no --compiled-modules=existing -t2 -O1 julia/r294_validate.jl
julia --startup-file=no --compiled-modules=existing -t2 -O1 julia/r292_all.jl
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
| [Opposite traces](julia/r292_validate.jl) | 219 | Radial and tail bounds, direct enumeration and rotations |
| [Interval controls](julia/r292_checkboxes.jl) | 19 | Direct profiles compared with grouped dimensions |
| [Boundary](julia/r293_validate.jl) | 1,241 | Sparse inputs, pinning, alternating pair and aging sectors |
| [Spin probe and fluctuations](julia/r294_validate.jl) | 1,045 | Support, Gram identities, signed sources and variance |
| [All interval pairs](julia/r292_all.jl) | Separate assertions | 4,278 comparisons followed by the rational profile and depth-eight test |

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

The [dilute interval](latex/factorization.tex) and [large-parameter estimate](latex/large-gamma.tex) follow R271–R272. The thirteen test suites include 48,967 passing assertions, counting 186 repeated controls twice. The large-parameter suite embeds only the Fourier quadrature from R066 to avoid dependencies on the booster project. It omits the independent booster comparisons and other inherited R066 tests. Its first two inequalities check the corrected estimate 2 + 2√(7π) < 12 directly. Review the angular reanchoring, radial measure, sparse cycle factors and doubled complex normalization independently. For γ = 0.37 read the [input ledger and pass criteria](reference.md) before interpreting the replay. The [conditional contraction](latex/reference.tex), [boundary estimates](latex/boundary.tex) and [fluctuation proof](latex/fluctuations.tex) distinguish the model inputs from the consequences of contraction.

## Scope of the reconstruction

The [foundation proofs](latex/foundations.tex) use R066–R067 for the unshifted representation and cycle projections, R081–R083 and R093 for ordered sewing, R116, R136, R138, R161 and R178 for scalar and wedge estimates, and R250–R253 for the angular and summability arguments. The [operator schedule](latex/schedule.tex) combines the trilinear comparison of R264 with the uniform rate of R266. Check the passage from the disk lower bound to the full relative error in this adaptation.

The paper uses one fixed vacuum routing map from R254. R255–R257 develop coherent routing and nonzero matching data. Those extensions require separate overlap, channel and carrier estimates. R258–R260 compare several choices of independent sites. The draft uses a direct binary newest-star lower bound and the unrestricted newest-star comparison from R261. It does not claim an estimate for every independently chosen set of older sites. The vacuum regional result omits the fixed matching extension of R268. The paper uses the reflected diagnostic of R269 and the general cut estimate of R270. Sections 14–16 follow R292–R294 at research revision `7cf1554370b5ede936d9c5e14ca1edc73f34e454`. The loop argument imports the R258 even-ring condition. The original growth proof is independent of these extensions.

## Building the paper

Run from this directory with Tectonic 0.15.0 and its TeX bundle.

~~~sh
tectonic --outdir .. latex/regulator-independent-growth-and-persistent-spin-occupation-in-refined-lorentzian-eprl-spin-foams.tex
~~~
