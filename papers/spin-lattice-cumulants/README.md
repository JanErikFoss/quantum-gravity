# Charge spacing and fourth cumulants on translation-closed spin rings

[Research collection](../../README.md) · Jan Erik Sola Foss · 14 December 2026 · **[Download PDF](charge-spacing-and-fourth-cumulants-on-translation-closed-spin-rings.pdf)**

*Can a quadratic spin action give a connected fourth derivative while respecting translation symmetry?*

Yes. The momentum selection rule fixes which channels can contribute. It leaves the strength of the balanced channel undetermined. The paper compares two charge spacings on each of two translation-invariant rings and derives a closed example on 81 points.

## What changes when charges are spaced farther apart?

At $J=200000$ the spaced signal after its truncation allowance exceeds the estimated primitive upper bound by more than 40,000 on each ring.

| Sites | Stride | Retained points | Balanced signal | Tail allowance | Primitive upper estimate |
| --- | ---: | ---: | ---: | ---: | ---: |
| 8 | 5495 | 193 | 1.313 × 10⁻¹⁰ | 3.55 × 10⁻¹⁵ | 3.14 × 10⁻¹⁵ |
| 12 | 3841 | 481 | 2.436 × 10⁻¹¹ | 2.32 × 10⁻¹⁴ | 3.64 × 10⁻¹⁶ |

The [independent enumeration](supplement/julia/verify_lattice.jl) reads the [finite matrices](supplement/data/) and recomputes the spaced sums and tail estimates. For the primitive case it uses four recorded estimates on complex source balls. The comparison is inconclusive at $J=100000$.

## Interpretation

The calculation illustrates the dependence of [discrete Gaussian cumulants](https://arxiv.org/abs/1801.02373) on charge spacing. Changing the stride changes the ensemble. A surviving fourth cumulant in this finite control cannot by itself establish a microscopic interaction or a continuum scattering amplitude.

## Research and authorship

Jan Erik Sola Foss initiated the project. GPT-6.2 was used through OpenAI Codex for the original research and code development. The revised analysis and manuscript were prepared with AI assistance. Independent specialist review is pending.

## Related papers

[Angular measurement noise](../../papers/angular-measurement-noise/README.md)

<details>
<summary>Research notes, data and Julia code</summary>

[LaTeX source](supplement/latex/charge-spacing-and-fourth-cumulants-on-translation-closed-spin-rings.tex) · [Source excerpts](supplement/evidence.md) · [Supporting calculations](supplement/README.md)

</details>
