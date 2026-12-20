# Coherent recovery across two overlapping Pachner moves

[Research collection](../../README.md) · Jan Erik Sola Foss · 14 December 2026 · **[Download PDF](coherent-recovery-across-two-overlapping-pachner-moves.pdf)** · [alphaXiv v1](https://www.alphaxiv.org/abs/2612.coherent-recovery-pachner-movesv1)

*Which information must survive a coarse description to predict the refined boundary state?*

At spin $1/2$ a cut through two tetrahedra can carry at most five independent amplitudes. On a seven-dimensional family of preparations the final map distinguishes all seven directions at the tested cutoff. Keeping two complex amplitudes from the intermediate map restores linear recovery.

## Why coherence matters

Two normalized preparations can produce the same coarse output while giving orthogonal refined states. Even a record that keeps both blocks but discards their relative phase loses this distinction. Any single predicted state must have trace distance at least $1/2$ from at least one target in the exact construction.

The [reproduction instructions](supplement/README.md#rebuild-from-the-simplices) cover a fresh contraction and a wider radial rule. The [Julia check](supplement/julia/verify_maps.jl) on the [reference matrices](supplement/data/) gives a coarse distance below $10^{-14}$ and refined distance one within rounding. The inputs need not be orthogonal. With fixed inputs and hypothetical operator errors up to 0.001, the worst trace error of a deterministic coarse-only decoder remains above 0.484. This tests sensitivity and supplies no estimate of the actual quadrature error.

| Preparation space | Coarse rank | Intermediate rank | Final rank | Directions missed by both earlier maps together |
| --- | ---: | ---: | ---: | ---: |
| Geometric tangent space | 5 | 7 | 7 | 0 |
| Full spin-half exterior | 5 | 40 | 64 | 24 |

The ranks are numerical results for regulated tensors. The two initial fillings share an unchanged input simplex. Its five-dimensional cut limits the combined rank to 40, leaving at least 24 input directions invisible to both. The final matrix resolves all 64 numerically. The small decoder depends on the chosen preparations, and the tested spin-one example already has an injective coarse restriction.

## Research and authorship

Jan Erik Sola Foss initiated the project. GPT-6.2 was used through OpenAI Codex for the original research and code development. The revised analysis and manuscript were prepared with AI assistance. Independent specialist review is pending.

## Related papers

[Parity correlations](../../studies/parity-correlations/README.md) · [Higher-shell reconstruction](../../studies/higher-shell-reconstruction/README.md) · [Spectator memory](../../studies/spectator-memory/README.md)

<details>
<summary>Research notes, data and Julia code</summary>

[LaTeX source](supplement/latex/coherent-recovery-across-two-overlapping-pachner-moves.tex) · [Source excerpts](supplement/evidence.md) · [Supporting calculations](supplement/README.md)

</details>
