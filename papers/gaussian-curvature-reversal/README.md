# Gaussian curvature reversal in a partially summed EPRL saddle

[Research collection](../../README.md) · Jan Erik Sola Foss · Working paper · 14 December 2026 · **[Download PDF](gaussian-curvature-reversal-in-a-partially-summed-eprl-saddle.pdf)**

*Can the fluctuation determinant reverse the sign of a local response?*

Adding the Gaussian density term to one stationary coefficient changes the sign of a common real source curvature on two geometries. The observable is a derivative of the log magnitude of a local contribution.

## Motivation

A real probability measure would impose convexity on its log moment generator. A complex saddle coefficient carries no corresponding positivity guarantee. We therefore compare the same source direction before and after including fluctuations.

## Construction

Fix face 28 and sum admissible doubled spins on faces 13, 29, 19 and 25 with source exp[tᵀ(n−n₀)/L], L=524288/γ and γ=2 × 10⁻⁷. Eliminate the microscopic coordinates via stationarity. Differentiation gives C=S_tt−S_tx H⁻¹ S_xt. Add the total second derivative along the branch of log μ−½ log det H. The density must transform with the Hessian.

## Results

At v=0.002 and 0.005 the same test direction gives leading curvatures 1.13787 × 10⁻¹³ and 1.01344 × 10⁻¹³. The corrected values are −8.22414 × 10⁻¹¹ and −3.25495 × 10⁻¹¹. On the first geometry twelve paired directions overdetermine ten independent entries. On the second, ten directions give a design condition number of 3.99.

## Interpretation and limits

A nonlinear coordinate change shifts the two component curvatures by about +314.967 and −314.967 while their complex sum changes by 6.40 × 10⁻²⁷. This checks the density convention. The large correction relative to the leading curvature also makes the next fluctuation order consequential. Cycle weights and other saddles remain unknown.

## Related literature

[Complex critical points and curved geometries in four-dimensional Lorentzian spinfoam quantum gravity](https://arxiv.org/abs/2110.10670) · [Spinfoam on Lefschetz Thimble](https://arxiv.org/abs/2012.11515)

## Research and authorship

Jan Erik Sola Foss initiated the project. GPT-6.2 was used through OpenAI Codex for research and code development. This manuscript was drafted with AI assistance from the project records. Independent specialist review is pending.

## Related papers

[Overlapping Pachner moves](../../papers/overlapping-pachner-moves/README.md) · [Moving boundary normals](../../papers/moving-boundary-normals/README.md) · [Directional curvature](../../papers/directional-curvature/README.md)

<details>
<summary>Research notes, data and Julia code</summary>

[LaTeX source](supplement/latex/gaussian-curvature-reversal-in-a-partially-summed-eprl-saddle.tex) · [Source excerpts](supplement/evidence.md) · [Supporting calculations](supplement/README.md)

</details>
