# Higher-shell reconstruction · Supporting calculations

[Read the paper](../README.md) · [Original research excerpts](evidence.md)

## Reproduce the matrix table

From this directory with Julia 1.12.3 run

~~~sh
julia --startup-file=no julia/verify_shell.jl
~~~

[The verifier](julia/verify_shell.jl) uses only standard libraries. It recomputes each full Frobenius residual, uses a singular value decomposition for whitening, checks the frame and bounds, and compares both maxima with the rounded table. The original code diagonalizes the Gram matrix instead.

[Boundary labels](data/labels.tsv) index directories 1 through 5 in [data](data/). Each matrix file holds the real columns followed by the imaginary columns. The files exact, low, gain, order1 through order3 and forecast contain the full projected transfers. The frame file contains the input columns. In norms.tsv a NaN marks a model with no polynomial remainder estimate.

## Regenerate from vertices

[Assemble the sources](../../../shared/README.md) for higher-shell-reconstruction. In that directory with the modified solver project active, run

~~~sh
julia --startup-file=no audit_slab_overlap_local_pairing.jl 8 5 2 1.25 5 3
~~~

Set the environment variable EPRL_PAIRING_OUTPUT to a new directory to export the matrices. The six arguments are scale, physical cap, upper virtual shell, width, sector count and polynomial degree. The [driver](julia/audit_slab_overlap_local_pairing.jl) also evaluates the packet moments. [Recorded model and packet rows](data/packet.txt) include depths 1, 4, 8 and 16. The standalone check covers the matrix table. Repeating the packet calculation needs the original solver.

[Supporting Julia files](support.zip) · [Original research excerpts](evidence.md)
