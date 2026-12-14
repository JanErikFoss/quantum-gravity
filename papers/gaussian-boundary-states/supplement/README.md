# Gaussian boundary states · Supporting calculations

[Read the paper](../README.md) · [Original research excerpts](evidence.md)

## Verify the planes

From this directory run `julia --startup-file=no julia/verify_planes.jl`. The [verifier](julia/verify_planes.jl) uses DelimitedFiles, LinearAlgebra and Test. Its 86 checks passed with Julia 1.12.3.

Each [matrix](data/) has 72 rows and eight columns. The first 36 rows are real parts and the rest imaginary parts. Columns 1 through 4 describe configurations and columns 5 through 8 describe phase responses. Each complex vector has 24 spin and twelve shape components. The input files store round-tripping decimal representations of binary64 numbers.

The verifier converts the parsed binary64 entries to exact rationals for the trace signs and polynomial identities. The fit, excess and distances between subspaces use numerical linear algebra. The original records also discuss comparisons with a conditional metric. The present tables use the fixed reference chart throughout.

## Regenerate the six inputs

Use the [assembly guide](../../../shared/README.md) with gaussian-boundary-states. Put the original modified Effective-Spinfoam project in vendor/Effective-Spinfoam inside the assembled directory. From there run

~~~sh
julia --startup-file=no --threads=1 -O1 --project=vendor/Effective-Spinfoam export_planes.jl results
julia --startup-file=no verify_planes.jl results
~~~

The [exporter](julia/export_planes.jl) requires a new destination. It runs the [14 original controls](julia/test_spinfoam_continuum_micro_boundary_frame.jl) and then the [microscopic calculation](../../../shared/julia/spinfoam_continuum_micro_boundary_frame.jl). The regenerated spectra agree with the original diagnostics to the precision shown in the paper. A fresh numerical run can change the sign of the tiny axis 1 derivative. The verifier deliberately tests that sign for the supplied arrays. A failure after regeneration calls for comparing the two configuration planes before interpreting the result.
