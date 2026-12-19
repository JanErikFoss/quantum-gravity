# A rank-one boundary correction from overlapping local moves

[Part of the consolidated paper](../../papers/directional-curvature-response/README.md) · Jan Erik Sola Foss · 14 December 2026 · **[Study PDF](a-rank-one-boundary-correction-from-overlapping-local-moves.pdf)**

*Why does a second local move change a boundary response that the first move leaves intact?*

Two local rank-one changes coupled through one internal length produce a single boundary penalty. Two rational geometries test the formula, while independent areas give an additional response already at the intermediate stage.

## Motivation

A local change of the extended Hessian can disappear when an internal edge relaxes. Overlap makes the problem different because the same edge must satisfy two preferred displacements. This provides a classical reference for the response of the spin sum.

## Construction

Let q be boundary variations and x the internal variation. The additional action is [λA(x−aᵀq)²+λB(x−bᵀq)²]/2. For λA+λB≠0 stationarity sets x=(λAa+λBb)ᵀq/(λA+λB). Substitution gives ΔH=λAλB(a−b)(a−b)ᵀ/(λA+λB). This has rank one unless the prefactor or mismatch vanishes. With only the first term x can always relax to aᵀq.

## Results

The unrestricted relative Hessian changes are 44.5% and 23.2%. With differenced completion slopes the residuals are below 7 × 10⁻⁵⁰ in units of the coarse Hessian norm. An [exact affine calculation](supplement/julia/verify_affine.jl) of both slopes gives residuals below 10⁻⁴⁹ with the same numerical Hessians. The effective coefficient is negative despite positive final inner Hessians. The sign belongs to a difference of boundary forms.

## Interpretation and limits

With independent areas the first move contributes 1.26–2.36% of the total correction norm across 28 tests. Projecting away the classical matrix increases this fraction to as much as 19.15%. The two contributions need not be orthogonal. Norm fractions cannot be read as additive probabilities.

## Related literature

[Discretization independence implies non-locality in 4D discrete quantum gravity](https://arxiv.org/abs/1404.5288) · [From spin foams to area metric dynamics to gravitons](https://arxiv.org/abs/2203.02409)

## Research and authorship

Jan Erik Sola Foss initiated the project. GPT-6.2 was used through OpenAI Codex for research and code development. This manuscript was drafted with AI assistance from the project records. Independent specialist review is pending.

## Related papers

[Moving boundary normals](../../studies/moving-boundary-normals/README.md) · [Directional curvature](../../papers/directional-curvature-response/README.md) · [Gaussian curvature reversal](../../studies/gaussian-curvature-reversal/README.md)

<details>
<summary>Research notes, data and Julia code</summary>

[LaTeX source](supplement/latex/a-rank-one-boundary-correction-from-overlapping-local-moves.tex) · [Source excerpts](supplement/evidence.md) · [Supporting calculations](supplement/README.md)

</details>
