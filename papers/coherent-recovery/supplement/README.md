# Coherent recovery · Supporting calculations

[Read the paper](../README.md) · [Original research excerpts](evidence.md)

## Reproduce the matrix analysis

From this directory run `julia --startup-file=no julia/verify_maps.jl` with Julia 1.12.3, LinearAlgebra and DelimitedFiles. The [data](data/) are a fresh contraction for the reference case. Each tab-separated row lists all real parts followed by all imaginary parts. The three transfer matrices have unit Frobenius norm. The columns of tangent.tsv form the input basis.

For a fresh contraction, [export_reference.jl](julia/export_reference.jl) accepts the assembled research source directory containing audit_slab_overlap_channel.jl and an existing output directory. Use the original Effective-Spinfoam project with one Julia thread and startup files disabled. Keep the comparison directory separate from data. Singular vectors can change phase across platforms. Compare subspaces and distances. The asymmetric, alternate cutoff and spin-one controls are archived observations.

## Numerical checks

The original pair gives a lower bound of 0.4917. The optimized pair in the paper raises the exact conditional bound to 0.5.

## Julia sources for coherent recovery

- [audit_slab_overlap_channel.jl](../../../shared/julia/audit_slab_overlap_channel.jl)

[Shared dependencies and environment](../../../shared/README.md)

These files document selected calculations. The research excerpts retain the original commands and filenames where available. Some runs require external packages, saved states or additional inputs.

## Sensitivity check

The sensitivity check keeps the witness pair fixed and uses the smaller coarse and refined output norms. An operator perturbation of 0.001 is a hypothetical input to the bound. It is not an estimated solver error.
