# Local vertex corrections for a six-cell higher-shell pairing

[Research collection](../../README.md) · Jan Erik Sola Foss · 14 December 2026 · **[Download PDF](local-vertex-corrections-for-a-six-cell-higher-shell-pairing.pdf)**

*How accurately can local vertex measurements reconstruct a connected six-cell transfer?*

Across five sectors, the degree-two expansion gives a maximum relative matrix error of **8.49 × 10⁻⁶**. It needs the higher-shell vertex tensors. A forecast using only lower shells gives **0.128**.

## What the comparison measures

Each local tensor is split into a fitted multiple of its lower-shell value and a residual. Degree two keeps contributions with residuals at up to two of the six cells. The paper compares the full matrix and the return metric on a whitened frame. The largest metric defect at degree two is 2.54 × 10⁻⁵.

After 16 returns, even the directly contracted transfer misses the target packet moment by about 7%. Reconstructing the transfer accurately leaves that discrepancy intact. The experiment covers a single change of virtual cutoff from one to two.

The [reproduction guide](supplement/README.md) includes all five sectors and a standalone Julia check.

## Research and authorship

Jan Erik Sola Foss initiated the project. GPT-6.2 was used through OpenAI Codex for the original research and code development. The revised analysis and manuscript were prepared with AI assistance. Independent specialist review is pending.

## Related papers

[Coherent recovery](../../papers/coherent-recovery/README.md) · [Parity correlations](../../papers/parity-correlations/README.md) · [Spectator memory](../../papers/spectator-memory/README.md)

<details>
<summary>Research notes, data and Julia code</summary>

[LaTeX source](supplement/latex/local-vertex-corrections-for-a-six-cell-higher-shell-pairing.tex) · [Source excerpts](supplement/evidence.md) · [Supporting calculations](supplement/README.md)

</details>
