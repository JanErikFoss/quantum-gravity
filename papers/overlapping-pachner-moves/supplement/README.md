# Overlapping Pachner moves · Supporting calculations

[Read the paper](../README.md) · [Original research excerpts](evidence.md)

## Reproduce both classical comparisons

Use Julia 1.12.3. Make an empty scratch directory with sibling subdirectories called src and output. In src place [the driver](../../../shared/julia/audit_slab_overlap_regge.jl), [the affine check](julia/verify_affine.jl) and three files extracted from [support.zip](../../../shared/support.zip).

- audit_slab_pachner24_regge.jl
- spinfoam_slab_overlap_moves.jl
- spinfoam_slab_pachner24.jl

Run from src. The first command writes two area-direction CSV files in the scratch output directory.

~~~sh
julia --startup-file=no audit_slab_overlap_regge.jl
julia --startup-file=no verify_affine.jl .
~~~

The [classical log](data/regge.txt) records the action, gradients, Hessians and nonlinear tests through their diagnostics. The [affine log](data/affine.txt) records the exact squared norms of the two normals and the residuals after elimination. Its 96 checks use rational arithmetic for the affine relations and the vertex displacements. The two routines share the 384-bit numerical action derivatives.

The independent-area comparison is an archived summary in the [last excerpt](evidence.md). Neither of these commands runs the area calculation.
