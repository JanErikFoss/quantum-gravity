# Hidden coherence · Supporting calculations

[Manuscript](../README.md) · [Julia verifier](checks/verify_simplex.jl) · [Original repository](https://github.com/JanErikFoss/what-four-tetrahedra-cannot-see/tree/8bdac0dd30d63b1e11d9ec66c7c61c98ea930276)

Run the verifier from this supplement directory. The LaTeX file is the local manuscript source. The collection PDF links to the [archived verifier](https://github.com/JanErikFoss/quantum-gravity/tree/8e05126031260d0f4b67462d8d402dfffe92a2d0/papers/what-four-tetrahedra-cannot-see/supplement/checks). The [original preprint](https://github.com/JanErikFoss/quantum-gravity/tree/8e05126031260d0f4b67462d8d402dfffe92a2d0/papers/what-four-tetrahedra-cannot-see) remains available with its earlier link.

`verify_simplex.jl` reproduces the exact marginal ranks in Table 3 and checks that the two basis coherences at spin 1 vanish when any one of the five tetrahedra is traced out. The script uses exact integer and rational arithmetic and requires only Julia’s standard library. It was verified with Julia 1.12.3.

```sh
julia checks/verify_simplex.jl
```

Expected ranks, in order from one retained tetrahedron to all five:

| Triangle spin | Symmetry-sector dimension | Marginal ranks |
| --- | ---: | --- |
| 1/2 | 2 | 1, 3, 4, 4, 4 |
| 1 | 7 | 2, 10, 39, 45, 49 |

The script also prints `Both basis coherences vanish on tracing out each of the five tetrahedra.`

This supplement covers the exact marginal calculation. Reproducing the spin-foam estimates in Table 2 requires separate amplitude archives and analysis scripts.

GPT‑6.2 in OpenAI Codex developed the verifier as part of the research and manuscript work disclosed in the preprint.
