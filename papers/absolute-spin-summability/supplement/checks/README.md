# Reproduce the finite rate calculations

Run this command from the repository root with Julia 1.12.3. It uses Julia's standard library and reads no external data.

```sh
julia --startup-file=no papers/absolute-spin-summability/supplement/checks/runtests.jl
```

| Calculation | What the tests reproduce |
| --- | --- |
| Two clusters of sizes 3 and 2 | 233,204 rate profiles, maximum shell exponent −59/200, and a second evaluation at a maximizing profile |
| Two clusters of sizes 4 and 1 | 15,670 rate profiles, maximum −27/200, signed lattice counts, and coverage of the tested edge orderings under relabeling |
| Four-point quotient | All eight maxima on the common grid for the single collapsed edge, with largest value −89/2000 |
| Five distinct points | 1,048,576 mask/rate endpoints, a proper-mask maximum of −3/32, and the separate fixed-width estimate for the exceptional line endpoint |
| Three-point quotient | Strict 2+2+1 and 3+1+1 maxima of −1/4 and −1/2. Saturated maxima of −1/10 and −397/2000, respectively. |

The input is a set of formulas for the exponents of the face weights, counts, and geometric integrals. The code enumerates rate profiles and compares the resulting bounds using integer and rational arithmetic. A negative exponent predicts decay if the corresponding analytic estimates hold uniformly. The proof for the polynomially growing two-cluster tubes is in the paper and uses none of these enumerations.

`budgets.jl` contains the budget functions used in the checks, grouped by their original research file. `cut_32.jl` and `cut_41.jl` contain the cut tests. `quotient_sectors.jl` checks the three- and five-point results. The four-point test in `runtests.jl` specifies the shared grid and its eight expected maxima.
