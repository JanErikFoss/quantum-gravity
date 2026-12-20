# Coherent recovery · Supporting calculations

[Read the paper](../README.md) · [Original research excerpts](evidence.md)

## Reproduce the matrix analysis

From this directory run `julia --startup-file=no julia/verify_maps.jl` with Julia 1.12.3, LinearAlgebra and DelimitedFiles. The [data](data/) are a fresh contraction for the reference case. Each tab-separated row lists all real parts followed by all imaginary parts. The three transfer matrices have unit Frobenius norm. The columns of tangent.tsv form the input basis.

## Rebuild from the simplices

Start at the root of the collection with Julia 1.12.3, Git and three unused sibling paths. The assembly command unpacks the paper and shared Julia sources. The solver source must be at the indicated relative path even when its project is active.

~~~sh
julia --startup-file=no shared/verify.jl --assemble coherent-recovery ../recovery-run
git clone https://github.com/qudx54632/Effective-Spinfoam.git ../recovery-run/vendor/Effective-Spinfoam
git -C ../recovery-run/vendor/Effective-Spinfoam checkout --detach ddfd832b8c2dc22d7a4df79d31a9d13371e0ede3
julia --startup-file=no --project=../recovery-run/vendor/Effective-Spinfoam -e "using Pkg; Pkg.instantiate()"
julia --startup-file=no -t1 -O1 --project=../recovery-run/vendor/Effective-Spinfoam ../recovery-run/export_reference.jl ../recovery-run ../reference-maps
julia --startup-file=no -t1 -O1 --project=../recovery-run/vendor/Effective-Spinfoam ../recovery-run/export_reference.jl ../recovery-run ../wide-maps --wide
julia --startup-file=no studies/coherent-recovery/supplement/julia/verify_maps.jl ../reference-maps ../wide-maps
~~~

The [exporter](julia/export_reference.jl) uses the rational embedding and the local vertex implementation. The environment uses the unmodified upstream project and its tracked manifest. The review used a clean export of that revision with cached Julia packages. A first installation needs network access. No saved run or serialized input is required. The [verifier](julia/verify_maps.jl) can also run with just the first output directory.

Both rules retain 2, 94 and 97 histories. Before normalization the reference norms are 1.44159082, 161.215549 and 1135.26053. Contracting the two halves separately reproduces the coarse map to relative error below 2e−16 in both runs. The local rank test groups input positions 1, 2 and 5, corresponding to the three exterior tetrahedra of the unchanged simplex. The first tensor index varies fastest. The stacked local restriction has five resolved singular values and the final local restriction has eight.

| Map | Change in operator norm from (76, 13) to (100, 16) |
| --- | --- |
| Coarse | 2.81e−11 |
| Intermediate | 3.76e−9 |
| Final | 2.69e−9 |

The two rule parameters are radial node count and outer radius. With the same reference inputs the wider rule gives coarse distance 3.79e−12 and refined distance one to rounding. This tests quadrature sensitivity at fixed spin and shell cutoffs. It cannot exclude shared vertex errors or certify convergence. The older asymmetric, different-cutoff and spin-one observations in the [excerpts](evidence.md) remain separate historical controls. Singular vector phases can vary. The first, phase-dependent collision is diagnostic only.

## Numerical checks

The original pair gives a lower bound of 0.4917. The optimized pair in the paper raises the exact conditional bound to 0.5.

## Julia sources for coherent recovery

- [audit_slab_overlap_channel.jl](../../../shared/julia/audit_slab_overlap_channel.jl)

[Shared dependencies and environment](../../../shared/README.md)

These files document selected calculations. The research excerpts retain the original commands and filenames where available. Some runs require external packages, saved states or additional inputs.

## Sensitivity check

The sensitivity check keeps the witness pair fixed and uses the smaller coarse and refined output norms. An operator perturbation of 0.001 is a hypothetical input to the bound. It is not an estimated solver error.
