# Spectator memory · Supporting calculations

[Read the paper](../README.md) · [Original research excerpts](evidence.md)

## Numerical checks

| Calculation | Result |
| --- | --- |
| Take maxima over the two unequal 64-slab sequences at six recursive modes | Delayed return 9.48765 × 10⁻⁹ and full tensor 1.64815 × 10⁻⁷ |

The memory tables retain the two summary rows for the unequal-duration sequences. The errors concern a selected transfer and preparation.

[Six-mode transfers](data/MEMORY.txt)

## Julia sources for recursive compression

- [audit_native_spectator_memory.jl](julia/audit_native_spectator_memory.jl)

[Supporting Julia files](support.zip) · [Shared dependencies and environment](../../../shared/README.md)

These files document selected calculations. The research excerpts retain the original commands and filenames where available. Some runs require external packages, saved states or additional inputs.
