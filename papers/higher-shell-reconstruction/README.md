# Local vertex corrections for a six-cell higher-shell pairing

[Research collection](../../README.md) · Jan Erik Sola Foss · Working paper · 14 December 2026 · **[Download PDF](local-vertex-corrections-for-a-six-cell-higher-shell-pairing.pdf)**

*How accurately can measured local tensors reconstruct a connected boundary pairing?*

With higher-shell tensors known locally, a degree-two expansion reconstructs the tested connected transfer to relative error 8.49 × 10⁻⁶. Predicting the local tensors from earlier shells is substantially harder.

## Motivation

Virtual-shell truncation can change both a transfer and its induced inner product. A good vacuum normalization alone does not ensure accurate contraction on weaker shape directions. We therefore test the transfer and the whitened return separately.

## Construction

For each nonzero lower tensor L and measured target tensor V write a=⟨L,V⟩/⟨L,L⟩ and D=V−aL. Contract six factors aL+tD. Multilinearity makes the result a polynomial of degree at most six. Through degree two it contains at most 1+6+15 subset contributions per history. For a predicted isometry after whitening and operator error η, expanding the Gram gives a deviation bounded by 2η+η².

## Results

On five scale-8 sectors at physical cap 5, moving from shell 1 to 2 gives maximum errors 0.683 without correction, 0.0291 with local gains, 0.000578 at degree one and 0.00000849 at degree two. The largest pairing eigenvalue deviation at degree two is 0.0000254. Raising the cap to 7 gives transfer error 0.00000822.

## Interpretation and limits

Forecasting shell 2 from shells 0 and 1 instead gives error 0.128. Even measured local corrections leave a sixteen-return area error near 0.0702, also present with the exact fine frame. Neither failure can be fixed merely by improving the polynomial contraction at that shell.

## Related literature

[Radiative corrections to the Lorentzian EPRL spin foam propagator](https://arxiv.org/abs/2206.14755) · [Coarse graining spin foam quantum gravity — a review](https://arxiv.org/abs/2007.01315)

## Research and authorship

Jan Erik Sola Foss initiated the project. GPT-6.2 was used through OpenAI Codex for research and code development. This manuscript was drafted with AI assistance from the project records. Independent specialist review is pending.

## Related papers

[Coherent recovery](../../papers/coherent-recovery/README.md) · [Parity correlations](../../papers/parity-correlations/README.md) · [Spectator memory](../../papers/spectator-memory/README.md)

<details>
<summary>Research notes, data and Julia code</summary>

[LaTeX source](supplement/latex/local-vertex-corrections-for-a-six-cell-higher-shell-pairing.tex) · [Source excerpts](supplement/evidence.md) · [Supporting calculations](supplement/README.md)

</details>
