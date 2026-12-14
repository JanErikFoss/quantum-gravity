# Parity correlations · Verification

[Read the paper](../README.md) · [Archived notebook](evidence.md) · [Independent verifier](julia/verify_parity.jl)

Run the following command from this directory. The verifier uses Julia's standard library and reads no saved data.

~~~sh
julia --startup-file=no julia/verify_parity.jl
~~~

Julia 1.12.3 passed all 24 grouped tests. For each labelled path the output is the same.

| Old internal bit | Fine minimum weight 0 | Weight 1 | Weight 2 |
| --- | ---: | ---: | ---: |
| 0 | 256 | 1,280 | 2,560 |
| 1 | 256 | 1,280 | 2,560 |

The columns of the integer transform correspond to the three log partition values and log fugacity. Divide its entries by 8,192. The transform checks exact coefficients without floating-point logarithms. The reported test count includes grouped equalities, with additional per-pattern assertions.

The [original exploration](../../../shared/julia/audit_slab_overlap_parity_action.jl) also analyzes intermediate stages. It uses the larger project environment. The standalone test verifies the end-to-end theorem without those dependencies.
