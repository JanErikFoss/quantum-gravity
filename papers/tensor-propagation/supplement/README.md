# Tensor propagation · Supporting calculations

[Read the paper](../README.md) · [Original research excerpts](evidence.md)

## Reproduce the scaling analysis

From this directory with Julia 1.12.3 run

~~~sh
julia --startup-file=no julia/verify_pole.jl
~~~

[The check](julia/verify_pole.jl) evaluates the successive orders, iteration ceiling at the smallest momentum, slopes and residual thresholds from [eight roots](data/roots.tsv). The final two slope columns are the real and imaginary components. [Original numerical rows](data/solver.txt) retain the solver output. The [holonomy comparison](data/holonomy.txt) uses the same frequencies.

## Recompute roots

[Assemble the sources](../../../shared/README.md) for tensor-propagation and activate the modified solver environment. In the assembled directory run

~~~sh
julia --startup-file=no spinfoam_uniform_mesh_bloch.jl 0.1 --dispersion
~~~

Use the rows with bare = false. The periodic driver constructs the microscopic correction and runs the complex search. [The metric reduction](../../../shared/julia/spinfoam_uniform_mesh_graviton.jl) supplies the tensor Schur complement. Running that file alone gives a different dispersion test.

The [historical phase enumeration](evidence.md) is separate from the numerical search.
