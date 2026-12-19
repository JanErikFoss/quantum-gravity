# Directional curvature · Evidence and replay

[Paper](../README.md) · [Research excerpts](evidence.md) · [Output rows](data/) · [Julia source](julia/)

## Rebuild the central result from coordinates

The [mask-3 calculation](julia/rebuild_directional_response.jl) starts from the rational coordinates in spinfoam_overlap_boundary_packet_geometry.jl. It needs neither private checkpoints nor archived action rows. Use a checkout of this collection, Julia 1.12.3 and Git. Start at the repository root with a new sibling directory. Keep the working directory outside this collection so that the shared source checker does not scan the external project.

~~~sh
julia --startup-file=no shared/verify.jl --assemble directional-curvature-response ../curvature-run
cd ../curvature-run
git clone https://github.com/qudx54632/Effective-Spinfoam.git vendor/Effective-Spinfoam
git -C vendor/Effective-Spinfoam checkout --detach ddfd832b8c2dc22d7a4df79d31a9d13371e0ede3
julia --startup-file=no --project=vendor/Effective-Spinfoam -e "using Pkg; Pkg.instantiate()"
julia --startup-file=no --project=vendor/Effective-Spinfoam -t1 -O1 rebuild_directional_response.jl
~~~

Use the unmodified [Effective-Spinfoam revision by Dongxue Qu](https://github.com/qudx54632/Effective-Spinfoam/tree/ddfd832b8c2dc22d7a4df79d31a9d13371e0ede3) with its tracked Project.toml, Manifest.toml and bundled LorentzianSimplexSolver. Initial setup requires network access unless dependencies are cached. The local test used an export of that commit with cached Julia dependencies. Only the historical sweeps below refer to the modified project.

The script builds the two fillings, checks their common exterior, fixes the after-minus-before sign and divides by the positive classical trace (about 220.1129082). At gamma 0.3 it selects the extreme eigenvectors of the imaginary response, then recomputes the stationary actions at the center and six displacements per direction. Each displaced point gets its own geometry and four continuation steps. Geometry uses 384-bit BigFloat arithmetic where applicable. The solver and assembled response still use double precision.

| Direction | Extrapolation at 2e−6 and 1e−6 | Extrapolation at 1e−6 and 5e−7 |
| --- | --- | --- |
| Minimum | 0.07944956714 − 0.04973656447 i | 0.07944956664 − 0.04973656470 i |
| Maximum | 0.02649879811 + 0.01675355577 i | 0.02649879808 + 0.01675355579 i |

The first pair gives distance 0.0279416330 to a rank-one matrix. The test checks both signs, the full complex responses and the distance by two formulas. The center magnitude was below 1e−33. The 7e−11 comparison in the paper refers to the first pair against the quadratic prediction. The shift between step pairs was below 6e−10. The script uses looser regression thresholds (1e−6 for raw differences and 1e−7 for extrapolation comparisons and distance) to allow numerical variation. Neither agreement bounds systematic errors in the shared wedge code, branch choice or matching conventions.

## Check the reported comparisons

From this supplement directory use Julia 1.12.3 with the standard library.

~~~sh
julia --startup-file=no julia/verify_comparisons.jl
~~~

The [verifier](julia/verify_comparisons.jl) reads numeric fields from plain text without executing log contents. It passed 65 checks. It recomputes counts, maxima, signs, the cubic sums and the fixed-boundary predictions from individual complex entries. It cannot establish the correctness of the underlying microscopic solver.

## How to read the files

Each text file contains selected result lines from the corresponding SPINFOAM log, with its prefix removed and encoding converted to UTF-8. The original line numbers and research commands are recorded in the evidence file.

| Records | Comparison |
| --- | --- |
| MOVING_NORMALS | Error of the matched boundary Hessian difference |
| EXTERNAL_SHAPES, CURVED_OFFAXIS | Independent boundary perturbations on the first complex |
| ISOLATED_PREDICTIONS, ISOLATED_SCORES | Results after recalibration on a second complex |
| ATTACHMENT_MATRIX, ATTACHMENT_ACTIONS | Full matrix versus scalar and direct nonlinear directional check |
| CELL_INTERFACES_ANALYTIC, CURVED_REFINED | Dense versus interface systems in two gauges |
| DAMPING_CROSSINGS, CUBIC_RESPONSE, CUBIC_SCORE | Tuned cancellations, derivative decomposition and finite displacements |
| DISK_SWEEP, DISK_QUARTIC, DISK_ADAPTIVE | Changing region size, the exception and the stopped continuation |
| FIXED_DISK, RING_KERNEL, RING_TRANSFER | Common exterior, relaxing other areas and changing perturbation |
| RING_INTERFACE, RING_CROSS, RING_GAP | Two cuts, geometric reduction and displaced cubic comparison |
| OPEN_PATCH, PATCH_ENVIRONMENTS, PATCH_CUBIC, PATCH_INTERIOR | Isolated updates, new surroundings and changed interiors |

## Check the transfer results

Run `julia --startup-file=no julia/verify_transfer.jl` from this directory for 82 additional checks. The [transfer verifier](julia/verify_transfer.jl) checks the parameter grids, recomputes quadratic errors from the complex changes and compares all 54 paired errors. The cubic errors and direct contraction discrepancies are archived solver outputs.

The [driver archive](julia/curvature_drivers.zip) collects the additional Julia sources for the experiments in research sections 69–77. Use an empty scratch directory. Extract this archive, the [paper dependencies](support.zip) and the [shared dependencies](../../../shared/support.zip) there. Copy in the individual Julia files from this supplement and the shared Julia directory. The commands in [the research excerpts](evidence.md) assume a sibling output directory and the modified solver project. Binary checkpoints and the solver project are outside the archive.

## Selection and failures

The first gradient fit used two local calibration gradients. The second-order variant was developed after examining the four additional shapes. For the isolated move both were recalibrated before scoring. A new flat expansion center was tried after observing poor transfer. Its improved error does not count as an independent prediction.

The early growing-disk development runs stopped with errors. The scored sweep uses the later 35-row bank, and preserves the failed positive 0.012 target for the nine-simplex region as missing. The adaptive log ends with STOP. No comparison at that target has been imputed.

## Original computations

The [shared project notes](../../../shared/README.md) describe the modified solver environment. The source archive contains selected research drivers and their explicit include dependencies. Some computations also require binary inputs that are absent here. Use the text replay for an independent check of the reported comparisons.

## Appendix calculations

- [Appendix A, affine dependence and the rank-one correction](../../../studies/overlapping-pachner-moves/supplement/README.md)
- [Appendix B, the moving-normal lift and the enlarged Hessian](../../../studies/moving-boundary-normals/supplement/README.md)

## Sensitivity check

The two-direction singular-value check uses both complex extrapolations in ATTACHMENT_ACTIONS.txt. It tests a scalar times a real form in the common phase convention. The lower bound concerns the normalized measured responses.
