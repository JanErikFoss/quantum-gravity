# Directional curvature response from independent internal areas

[Research collection](../../README.md) · Jan Erik Sola Foss · Working paper · 14 December 2026 · **[Download PDF](directional-curvature-response-from-independent-internal-areas.pdf)**

*Can a single complex multiplier predict how a curved geometry responds in every direction?*

On a finite refinement, the complex stationary response departs from every scalar multiple of the Regge Hessian difference. A homogeneous approximation trained on two displaced gradients improves on the fitted scalar in sixteen additional cases.

## Motivation

Higher curvature terms already occur in complex saddle analyses. The question here is how much matrix information survives when the ratio of stationary actions is known. A successful fit to a single action value need not predict a directional second derivative.

## Construction

In normalized squared lengths x let S and A be the signed Regge and complex stationary action differences. Away from S=0 set c=A/S, p=∇S and L=(∇A−cp)/S. Then Q=∇²A=cD+pLᵀ+Lpᵀ+S∇²c with D=∇²S. Homogeneity implies (∇²c)x=−L. Simply dropping the last term violates the scale constraint. Project the mixed term on both sides perpendicular to x, or predict c by c₀+ℓᵀ(x−1)/(nᵀx) with nᵢ=1/19 and ℓ the scale-projected average gradient from v=±0.5.

## Results

At γ=0.3 and (0,−1) the best complex scalar leaves error 0.02698 in units of ‖D‖. The local projected model leaves 0.001581. Rebuilding lengths in the most sensitive imaginary-residual direction gives 2.86525682+5.29176887i versus 2.86525665+5.29176898i from the pullback. The scalar misses 6.75% in this deliberately selected direction.

## Interpretation and limits

The two-gradient model beats the fitted scalar at four additional shapes for four γ values each. Its worst normalized error is 0.010229. Separately, expanding the stationary action through order six reduces the maximum observed coefficient error over 28 cases from 0.01507 at order two to 9.19 × 10⁻⁷. This scalar series does not supply a Hessian error bound. Near zeros of S the ratio requires a separate regularity analysis.

## Related literature

[Complex critical points and curved geometries in four-dimensional Lorentzian spinfoam quantum gravity](https://arxiv.org/abs/2110.10670) · [From spin foams to area metric dynamics to gravitons](https://arxiv.org/abs/2203.02409)

## Research and authorship

Jan Erik Sola Foss initiated the project. GPT-6.2 was used through OpenAI Codex for research and code development. This manuscript was drafted with AI assistance from the project records. Independent specialist review is pending.

## Related papers

[Overlapping Pachner moves](../../papers/overlapping-pachner-moves/README.md) · [Moving boundary normals](../../papers/moving-boundary-normals/README.md) · [Gaussian curvature reversal](../../papers/gaussian-curvature-reversal/README.md)

<details>
<summary>Research notes, data and Julia code</summary>

[LaTeX source](supplement/latex/directional-curvature-response-from-independent-internal-areas.tex) · [Source excerpts](supplement/evidence.md) · [Supporting calculations](supplement/README.md)

</details>
