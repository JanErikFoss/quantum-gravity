# Directional curvature · Evidence and replay

[Paper](../README.md) · [Research excerpts](evidence.md) · [Output rows](data/) · [Julia source](julia/)

## Check the reported comparisons

From this supplement directory use Julia 1.12.3 with the standard library.

~~~sh
julia --startup-file=no julia/verify_comparisons.jl
~~~

The [verifier](julia/verify_comparisons.jl) reads numeric fields from plain text without executing log contents. It passed 63 checks. It recomputes counts, maxima, signs, the cubic sums and the fixed-boundary predictions from individual complex entries. It cannot establish the correctness of the underlying microscopic solver.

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
