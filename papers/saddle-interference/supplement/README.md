# Saddle interference · Supporting calculations

[Read the paper](../README.md) · [Original research excerpts](evidence.md)

## Recompute the twelve disks

From this directory run Julia 1.12.3 with standard libraries.

~~~sh
julia --startup-file=no julia/verify_mixture.jl
~~~

[The verifier](julia/verify_mixture.jl) recomputes the complex mean projection, residual bound, minimum on 8,192 phases and feasible upper estimate. It compares the expansion against 33 direct inversions per disk. The [inputs](data/) are grouped by geometry parameter. Real columns precede imaginary columns. A and B are stationary responses, difference is the secondary change, gap and separation are mean differences, and W and J give the boundary identification.

## Input provenance

[The exporter](julia/export_mixture.jl) takes three trusted external Julia checkpoints in order MATCHED_CHARTS, TRANSFER and SECONDARY_RESPONSE, then a new output directory. Each original file has the SPINFOAM_ prefix and .jls suffix. Only the export requires those files.

The older [equal-response calculation](julia/test_interference_means.jl) and [fluctuation check](julia/test_interference_local.jl) address different assumptions. They require [supporting files](support.zip), [shared dependencies](../../../shared/README.md) and external data. The main disk calculation includes the measured intrinsic response difference.
