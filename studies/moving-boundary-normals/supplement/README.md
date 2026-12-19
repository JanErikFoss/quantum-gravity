# Moving boundary normals · Supporting calculations

[Read the paper](../README.md) · [Original research excerpts](evidence.md)

## Check the paper with Julia 1.12.3

From this supplement directory, use LinearAlgebra, DelimitedFiles and Test. No solver installation is needed for these two commands.

~~~sh
julia --startup-file=no julia/check_blocks.jl
julia --startup-file=no julia/verify_normals.jl
~~~

The [matrix replay](julia/check_blocks.jl) performs 94 checks on eight freshly computed boundary responses. Change the tangent in the replay to explore different perturbations. The [geometric controls](julia/verify_normals.jl) perform 144 algebraic tests on twelve constructed examples and 28 checks against [archived error rows](../../../papers/directional-curvature-response/supplement/data/MOVING_NORMALS.txt) and the reported scaling law.

## Matrix format

Each numbered case in [blocks](data/blocks/) has a parameter pair (u, v), a 96 by 19 real ray map R, a 19 by 19 real Regge target D and a 115 by 115 complex difference matrix. The length and bulk files put all real columns before all imaginary columns. Case 4 includes the independent-area matrix and the classical mismatch axis. The reported one-sided error of 4.41 × 10⁻¹⁰ differs from the scalar fit residual of 5.07 × 10⁻¹⁰. The paper defines both.

## Rebuild the microscopic inputs

The [input file](julia/inputs.jl) gives the two prescribed directions and three scalar settings extracted from the original packet record. The driver starts from those five fields. It does not search for the directions. The [reconstruction log](data/reconstruction.txt) contains all 24 original GAP rows reproduced at printed precision, 186 boundary checks and 26 joint checks. The log also records the local saddle residuals. The agreement of the reduced responses does not bound the error in the full amplitude.

Use the [original modified Effective-Spinfoam environment](../../../shared/README.md). This dependency is external. The reconstruction was tested locally with that installation and one Julia thread. A clean checkout of the upstream dependency has not been validated.

1. From the repository root run `julia --startup-file=no shared/verify.jl --assemble moving-boundary-normals ../src` if the parent folder is your scratch directory. Otherwise replace ../src with the full path to a new src directory in your scratch space.
2. Place the modified solver project at src/vendor/Effective-Spinfoam, including its src and packages directories. The original code includes two derivative libraries by relative path. Use a depot with the project dependencies installed.
3. From the scratch directory run the commands below. Choose a fresh output folder for each run. Only export Julia objects created by a trusted run.

~~~sh
julia --startup-file=no --project=src/vendor/Effective-Spinfoam src/rebuild_normals.jl src results
julia --startup-file=no src/export_blocks.jl results exported
julia --startup-file=no src/check_blocks.jl exported
~~~

The [driver](julia/rebuild_normals.jl) rebuilds the matched charts, Regge derivatives, normal Gram derivatives and moving Hessians in separate Julia processes. The [exporter](julia/export_blocks.jl) converts the trusted local outputs to text. Small changes in numerical libraries can affect residuals near machine precision.
