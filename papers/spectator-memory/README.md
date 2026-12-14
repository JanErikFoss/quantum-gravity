# Recursive compression of spectator return amplitudes

[Research collection](../../README.md) · Jan Erik Sola Foss · Working paper · 14 December 2026 · **[Download PDF](recursive-compression-of-spectator-return-amplitudes.pdf)**

*How much information must cross a slab boundary to predict a signal that returns later?*

Six retained spectator directions reproduce a tested 64-slab linear transfer with error below 1.7 × 10⁻⁷. The update uses previous sources and the current dynamics, without future detectors.

## Motivation

Eliminating spectators after each slab loses paths that leave the tensor sector and return later. Writing tensor and spectator coordinates as t and s, take sₖ₊₁=Aₖsₖ+Bₖtₖ. A detector coupling Cₖ₊₁ then receives Cₖ₊₁Bₖtₖ as the first delayed contribution. Longer paths insert ordered products of A.

## Construction

The reachability Gram evolves as P′=APA†+BB† for independent unit input directions. Store a thin factor Z with P≈ZZ†. Form [AZ,B], take its singular value decomposition and retain the leading left vectors multiplied by their singular values. Truncation minimizes a local factor error. Later amplification can make a discarded direction visible.

## Results

For two orders of unequal slabs, retaining six directions recursively yields worst reported delayed-return and full-transfer errors of 9.49 × 10⁻⁹ and 1.65 × 10⁻⁷. A four-cut history gives 1.66 × 10⁻⁷ for full transfer with six modes and below 6 × 10⁻¹¹ with eight. The distinction between the update rules matters when comparing memory costs.

## Interpretation and limits

These errors concern the selected Gaussian transfer with a fixed preparation and window. A fit on driven directions gives no bound on an arbitrary initial spectator state. Singular directions need not form canonical oscillator pairs, and the calculation supplies no minimal quantum-channel dimension.

## Related literature

[Coarse graining spin foam quantum gravity — a review](https://arxiv.org/abs/2007.01315) · [Spin network entanglement: coarse-graining](https://arxiv.org/abs/2205.11205)

## Research and authorship

Jan Erik Sola Foss initiated the project. GPT-6.2 was used through OpenAI Codex for research and code development. This manuscript was drafted with AI assistance from the project records. Independent specialist review is pending.

## Related papers

[Coherent recovery](../../papers/coherent-recovery/README.md) · [Parity correlations](../../papers/parity-correlations/README.md) · [Higher-shell reconstruction](../../papers/higher-shell-reconstruction/README.md)

<details>
<summary>Research notes, data and Julia code</summary>

[LaTeX source](supplement/latex/recursive-compression-of-spectator-return-amplitudes.tex) · [Source excerpts](supplement/evidence.md) · [Supporting calculations](supplement/README.md)

</details>
