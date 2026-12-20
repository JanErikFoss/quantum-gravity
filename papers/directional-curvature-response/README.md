# Directional curvature response from independent internal areas

[Research collection](../../README.md) · Jan Erik Sola Foss · 14 December 2026 · **[Download PDF](directional-curvature-response-from-independent-internal-areas.pdf)** · [alphaXiv v2](https://www.alphaxiv.org/abs/2612.directional-curvature-independent-internal-areasv2)

*Can a single complex multiplier predict the change in curvature response under a local replacement of simplices?*

At one fixed geometry and Immirzi parameter 0.3, two matched boundary directions give normalized imaginary responses of −0.04973656 and +0.01675356. The direction switches which filling damps more strongly. Rebuilding the nonlinear stationary actions reproduces the complex directional predictions to within 7 × 10⁻¹¹.

The real and imaginary parts give a second test. A single complex multiplier times any real form predicts two collinear rows. The measured matrix has distance 0.02794 from the closest rank-one matrix in the stated normalization.

## What the comparison tests

Moving the exterior normals with the metric recovers the classical Hessian difference in the length-restricted control. When internal areas vary independently, the relevant correction involves the full matrix of deficit slopes. Projecting onto the leading classical direction discards part of this response.

| Experiment | Finding | Limitation |
| --- | --- | --- |
| Additional shapes on the original complex | Gradient model beats the best fitted scalar in 16 of 16 comparisons | Four shapes crossed with four parameter values |
| Isolated three-to-three move | Gradient model wins 18 of 24, quadratic model 20 of 24 | All four quadratic losses lie near another flat embedding |
| Common neighboring simplices | Full matrix prediction agrees in 64 comparisons | The two calculations share microscopic inputs |
| Curved interfaces | Cubic correction improves all 32 tested damping differences | The two tuned sign crossings are separate tests |
| Three to eighteen simplices | Cubic prediction improves 34 of 35 resolved cases | One counterexample, one unresolved target, changing exterior |
| Nine fillings of one boundary | Relaxing unforced areas reduces the variation by factors of about 8, 10 and 27 | Residual mixed dependence survives |

The calculation concerns a selected stationary branch. Physical cycle weights, determinant corrections, discrete sums and a continuum limit remain open. The [central calculation](supplement/README.md#rebuild-the-central-result-from-coordinates) rebuilds both directions from rational coordinates and checks a smaller step pair. The [numerical replay](supplement/julia/verify_comparisons.jl) checks the accompanying output rows independently of the original project environment.

## Reusing an isolated patch

Holding the patch fixed while changing its surroundings gave 54 tests. A five-variable matrix update predicted the change in quadratic response to a maximum relative error of $3.44 × 10^{-11}$. Reusing the scalar shift alone gave errors up to 111%. Including the cubic correction with eleven variables reduced the largest error against nonlinear solutions from 1.50% to 0.017%.

Changing the patch interior while preserving both cuts produced errors of 1.72% to 7.44% with the old update. The [transfer checks](supplement/julia/verify_transfer.jl) include these controls.

## Context

The paper builds on [Han’s effective-action derivation](https://arxiv.org/abs/2611.25033) and [the numerical tests of Qu and collaborators](https://arxiv.org/abs/2611.25031). [Perini’s analysis](https://arxiv.org/abs/2611.36633) concerns the width of the gluing constraint. Here the observable is the change in the matrix of boundary derivatives and the first odd damping term at a quadratic cancellation.

## Research and authorship

Jan Erik Sola Foss initiated the project. GPT-6.2 was used through OpenAI Codex for the original research and code development. The revised analysis and manuscript were prepared with AI assistance. Independent specialist review is pending.

## Related papers

[Overlapping Pachner moves](../../studies/overlapping-pachner-moves/README.md) · [Moving boundary normals](../../studies/moving-boundary-normals/README.md) · [Gaussian curvature reversal](../../studies/gaussian-curvature-reversal/README.md)

<details>
<summary>Research notes, data and Julia code</summary>

[LaTeX source](supplement/latex/directional-curvature-response-from-independent-internal-areas.tex) · [Source excerpts](supplement/evidence.md) · [Supporting calculations](supplement/README.md)

</details>
