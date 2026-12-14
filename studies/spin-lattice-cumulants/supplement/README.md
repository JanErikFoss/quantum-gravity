# Spin lattice cumulants · Supporting calculations

[Read the paper](../README.md) · [Original research excerpts](evidence.md)

## Portable numerical check

From this supplement directory run `julia --startup-file=no julia/verify_lattice.jl`. The [verifier](julia/verify_lattice.jl) uses Julia 1.12.3, LinearAlgebra, DelimitedFiles and Test. Its 52 checks include translation of the basis, parity and walls, character covariance, closure of the point set, the numerical fourth derivatives, the tail bounds and both background comparisons.

Each of [eight sites](data/8/) and [twelve sites](data/12/) has a 48-dimensional precision, four energy-normalized balanced drive columns, a reduced parity basis, an incidence matrix, integer wall rows with offsets in the last column, and an odd stride. Complex matrices list real columns followed by imaginary columns. The matrices already include the stride. The enumeration cutoff is 104.

[Primitive inputs](data/primitive.tsv) contain the selected source radii and logarithmic majorants from the [solver run](data/reconstruction.txt). The replay reconstructs the Cauchy estimate from those inputs and treats reciprocal terms below floating-point range as negligible. The full solver computes the majorants. The comparison does not certify roundoff. The smaller-background spaced signals are from the [archived study](evidence.md).

## Original computation

Use the [shared assembly instructions](../../../shared/README.md) with the folder name spin-lattice-cumulants. Place the modified Effective-Spinfoam project in vendor/Effective-Spinfoam under the assembled directory. Run the [16 original assertions](julia/test_translation_closed_spin_carrier.jl) there.

~~~sh
julia -O1 --project=vendor/Effective-Spinfoam test_translation_closed_spin_carrier.jl
~~~

The [exporter](julia/export_rings.jl) rebuilt the data from six trusted Fourier files generated in the original study. These intermediate Julia binaries are omitted. The following commands show the prescribed construction of the files for eight sites. The upstream Fourier construction has not been rerun in this review. Use a fresh directory because the builder skips existing files.

~~~sh
julia -O1 --project=vendor/Effective-Spinfoam build_native_boundary_carrier_bank.jl bank8 4 16 12 8 1 1 --pencil-incidence --right-incidence --local-right
julia -O1 --project=vendor/Effective-Spinfoam build_native_boundary_carrier_bank.jl bank8 4 16 12 8 1 1 --negative --pencil-incidence --right-incidence --local-right
julia -O1 --project=vendor/Effective-Spinfoam build_native_boundary_carrier_bank.jl bank8 4 16 12 8 2 2
~~~

Repeat the three commands replacing `bank8 4 16 12 8` with `bank12 6 16 12 12`. Then run the following with trusted local inputs.

~~~sh
julia -O1 --project=vendor/Effective-Spinfoam export_rings.jl bank8 bank12 exported
~~~

The exporter requires a new destination. It writes both spaced problems and the four primitive estimates, then the portable calculation can be run with `julia --startup-file=no verify_lattice.jl exported`. Keep the standard output as the solver record. A repeat export reproduced all 13 numerical files from the six stored Fourier inputs.
