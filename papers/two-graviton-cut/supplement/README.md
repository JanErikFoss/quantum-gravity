# Two-graviton cut · Supporting calculations

[Read the paper](../README.md) · [Original research excerpts](evidence.md)

## Check the reported comparisons

From this directory with Julia 1.12.3 run

~~~sh
julia --startup-file=no julia/verify_cut.jl
~~~

[The verifier](julia/verify_cut.jl) recomputes relative errors from [seven sewn-tree and five native energy records](data/cut.txt). It checks closure, the change under high-precision internal inverses and the scalar radial limit. The original regular-pair ratios remain [archived observations](evidence.md).

## Original calculations

[Assemble the sources](../../../shared/README.md) for two-graviton-cut and activate the modified solver environment. Representative commands follow.

~~~sh
julia spinfoam_uniform_mesh_loop_pinched.jl
julia audit_regge_two_tensor_cut.jl 1024 5 10 --precise
julia audit_regge_two_tensor_cut.jl 1024 3 6 --precise --precise-inverse
julia audit_native_exact_two_line_loop.jl 1024 --condensed --cauchy --precise-chart
~~~

The [regular pair](julia/spinfoam_uniform_mesh_loop_pinched.jl), [sewn tree](julia/audit_regge_two_tensor_cut.jl) and [native energy patch](julia/audit_native_exact_two_line_loop.jl) test different quantities. These expensive solver runs were not repeated for the portable check. The shell routines also used by the cubic study are in the [shared archive](../../../shared/support.zip).
