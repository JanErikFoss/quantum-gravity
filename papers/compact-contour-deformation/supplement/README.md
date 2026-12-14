# Compact contour deformation · Supporting calculations

[Read the paper](../README.md) · [Original research excerpts](evidence.md)

## Check the comparison

From this directory run Julia 1.12.3 with standard libraries.

~~~sh
julia --startup-file=no julia/verify_contour.jl
~~~

[This check](julia/verify_contour.jl) reads the [first](data/first.txt) and [second](data/second.txt) quadrature records. It recomputes the gains, refinement ratios, second complex discrepancy and seven tile inequalities from [one](data/tiles1.txt) and [six](data/tiles2.txt) reference bounds. It does not regenerate microscopic overlap data.

## Analytic controls

The [collection verifier](../../../shared/README.md) also runs the [box determinant](julia/endpoint_phase_box_deformation_fixture.jl) and [logarithm bound](julia/endpoint_phase_section_log_bound_fixture.jl) examples from assembled sources. Both use the same helper functions as the benchmark.

For the [two-dimensional Jacobian control](julia/endpoint_exact_spin_section_fixture.jl), assemble compact-contour-deformation and activate the modified solver environment. Run the following command in the assembled directory.

~~~sh
julia --startup-file=no endpoint_exact_spin_section_fixture.jl
~~~

[Supporting Julia files](support.zip) · [Original section and limitations](evidence.md)
