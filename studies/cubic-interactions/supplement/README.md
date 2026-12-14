# Cubic interactions · Supporting calculations

[Read the paper](../README.md) · [Original research excerpts](evidence.md)

## Recombine the archived calculations

From this directory with Julia 1.12.3 run

~~~sh
julia --startup-file=no julia/verify_tree.jl
~~~

[The verifier](julia/verify_tree.jl) checks [two swap records](data/swap.txt) and recomputes the table from [48 branch records](data/tree.txt). The stored exchange already includes its sign. The field part is the isolated contribution to the exchange. The cutoff field is a separate diagnostic. The earlier swap row retains the individual components while the later row includes the combined and auxiliary errors.

## Original calculations

[Assemble the sources](../../../shared/README.md) for cubic-interactions and activate the modified solver environment. These are the corresponding driver settings for the [source exchange](julia/audit_spinfoam_cubic_source_swap.jl) and [reflected tree](julia/audit_reflected_balanced_cutoff.jl).

~~~sh
julia audit_spinfoam_cubic_source_swap.jl 2 48 48
julia audit_spinfoam_cubic_source_swap.jl 2 64 64
julia audit_reflected_balanced_cutoff.jl --bare --precise-vertices --all --transfer=0.43,0.42,-0.38 2048 4096 8192
~~~

These are substantial calculations. The current verification uses their frozen records. The [native exchange driver](julia/audit_native_cutoff_exchange.jl) supplies related controls.

[Supporting Julia files](support.zip) · [Research excerpts](evidence.md)
