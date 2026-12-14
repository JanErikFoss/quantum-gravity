# Complex saddle contacts · Supporting calculations

[Read the paper](../README.md) · [Original research excerpts](evidence.md)

## Reproduce the fold table

From this directory using Julia 1.12.3 run

~~~sh
julia --startup-file=no julia/verify_fold.jl
~~~

[The verifier](julia/verify_fold.jl) reads the [fold root and three circle records](data/fold.txt). It compares the hard singular values, endpoint distances, complex action gaps and leading prediction. The order of the real and imaginary components follows the original driver.

## Scope of the trajectory evidence

The [augmented Newton solver](julia/audit_overlap_metric_joint_fold.jl) and [local connector](julia/audit_overlap_local_stokes_connector.jl) require the [assembled sources and external environment](../../../shared/README.md). The original continuation used saved seeds and trajectories. The [archived comparisons](evidence.md) include a failed grid, the change of seed and sensitivity near launch. The portable test starts from the saved root and circle output. It does not reconstruct the signed contacts.

[Supporting Julia files](support.zip)
