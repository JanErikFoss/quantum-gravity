# Recursive compression of spectator return amplitudes

[Part of the consolidated paper](../../papers/gaussian-spin-foam-transfer/README.md) · Jan Erik Sola Foss · 14 December 2026 · **[Study PDF](recursive-compression-of-spectator-return-amplitudes.pdf)**

*How many directions must cross a cut to preserve a signal that later returns?*

A linearized Gaussian calculation tracks four tensor directions and 24 additional directions at each cut. A recursive singular value decomposition selects which of the latter to retain using only information available at that cut.

## What survives 64 slabs

Each row gives the larger absolute operator error across the two orders of the alternating interior slabs.

| Retained directions | Worst of 2,016 delayed returns per order | Complete tensor transfer |
| ---: | ---: | ---: |
| 4 | 0.00719 or less | 0.03790 or less |
| 6 | 9.49 × 10⁻⁹ | 1.65 × 10⁻⁷ |
| 8 | 4.96 × 10⁻¹² | 6.31 × 10⁻¹¹ |

Repeated departures and returns matter. At rank six the full error is more than 17 times the largest single-return error in each order. The vacuum continues to evolve at full dimension. The result concerns this preparation and window and leaves the minimum physical memory dimension open.

The [reproduction guide](supplement/README.md) includes the nine input matrices and a Julia check of every row.

## Research and authorship

Jan Erik Sola Foss initiated the project. GPT-6.2 was used through OpenAI Codex for the original research and code development. The revised analysis and manuscript were prepared with AI assistance. Independent specialist review is pending.

## Related papers

[Coherent recovery](../../papers/coherent-recovery/README.md) · [Parity correlations](../../studies/parity-correlations/README.md) · [Higher-shell reconstruction](../../studies/higher-shell-reconstruction/README.md)

<details>
<summary>Research notes, data and Julia code</summary>

[LaTeX source](supplement/latex/recursive-compression-of-spectator-return-amplitudes.tex) · [Source excerpts](supplement/evidence.md) · [Supporting calculations](supplement/README.md)

</details>
