# Spectator memory · Supporting calculations

[Read the paper](../README.md) · [Original research excerpts](evidence.md)

## Reproduce the table

Run from this directory with Julia 1.12.3 and its standard libraries.

~~~sh
julia --startup-file=no julia/verify_memory.jl
~~~

[The verifier](julia/verify_memory.jl) rebuilds the vacuum, tangent frames and transfer blocks. It advances the impulse columns together, checks the two- and four-slab reference Grams and evaluates all 2,016 pairs for each rank and order. The rank-eight regression tolerance includes an absolute allowance of 3 × 10⁻¹³ for floating-point differences.

## Matrix inputs

Each TSV in [data](data/) contains the real columns followed by the imaginary columns. The four-dimensional input uses input.tsv and source.tsv. The 28 × 4 tensor.tsv specifies the observed axes. The map starts with incoming.tsv, alternates bulk8.tsv and bulk16.tsv in either order, and ends with last.tsv. The reference files are gram.tsv for 24 steps and direct48.tsv for the independent 48-step contraction. [The original summary](data/MEMORY.txt) records the six-mode results.

## Original calculation

[Assemble the sources](../../../shared/README.md) for spectator-memory. With the modified solver environment active, run [export_memory.jl](julia/export_memory.jl) with four trusted native compact unprobed checkpoint paths in step order 8, 16, 24, 48 followed by a new output directory. The files correspond to n = 240, 360 cells and J = 600000. The binary checkpoints are external. The exported matrices suffice for the verifier, which accepts an optional replacement data directory.

[The original driver](julia/audit_native_spectator_memory.jl) also compares a four-cut history and a basis using the next readout. Only the recursive method enters the main table. The independent verifier starts after kernel construction.
