# Gaussian curvature reversal in a partially summed EPRL saddle

[Part of the consolidated paper](../../papers/local-saddles-in-spin-foams/README.md) · Jan Erik Sola Foss · 14 December 2026 · **[Study PDF](gaussian-curvature-reversal-in-a-partially-summed-eprl-saddle.pdf)**

*Can the Gaussian contribution reverse the sign of a source curvature?*

At two geometries the same real four-face direction gives a positive curvature for the stationary action and a negative curvature after the determinant and measure are included. The observable is a derivative of the log magnitude of a local stationary coefficient.

| Geometry | Leading | Including Gaussian term |
| --- | ---: | ---: |
| 0.002 | 1.13787 × 10⁻¹³ | −8.22414 × 10⁻¹¹ |
| 0.005 | 1.01344 × 10⁻¹³ | −3.25495 × 10⁻¹¹ |

The corrected response has one negative and three positive numerical eigenvalues in both cases. The [portable reconstruction](supplement/julia/verify_source.jl) uses [84 recorded source nodes](supplement/data/) and tests five separately solved directions.

## A control that initially failed

The second basis vector after QR orthogonalization differs from the original source. Comparing their diagonal curvatures led to a failed assertion. Evaluating the full fitted matrix in the original direction gives a discrepancy below 1.33 × 10⁻²⁷ against a separate solve. The paper reports both comparisons.

## What remains open

The Gaussian correction is much larger than the leading curvature along this direction. Higher orders and the weight of this saddle in the physical integration cycle remain unknown. The result complements the [study of quadratic effective actions by Qu and collaborators](https://arxiv.org/abs/2611.25031).

## Research and authorship

Jan Erik Sola Foss initiated the project. GPT-6.2 was used through OpenAI Codex for the original research and code development. The revised analysis and manuscript were prepared with AI assistance. Independent specialist review is pending.

## Related papers

[Overlapping Pachner moves](../../studies/overlapping-pachner-moves/README.md) · [Moving boundary normals](../../studies/moving-boundary-normals/README.md) · [Directional curvature](../../papers/directional-curvature-response/README.md)

<details>
<summary>Research notes, data and Julia code</summary>

[LaTeX source](supplement/latex/gaussian-curvature-reversal-in-a-partially-summed-eprl-saddle.tex) · [Source excerpts](supplement/evidence.md) · [Supporting calculations](supplement/README.md)

</details>
