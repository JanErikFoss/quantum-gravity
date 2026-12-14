# Source-sensitive cubic errors and a cutoff exchange

[Research collection](../../README.md) · Jan Erik Sola Foss · Working paper · 14 December 2026 · **[Download PDF](source-sensitive-cubic-errors-and-a-cutoff-exchange.pdf)**

*Why can a small lattice mode dominate a cubic response?*

A large cubic defect on a Lorentzian slab is sensitive to the pairing of the interior operator and its boundary force. A separate balanced bare Regge tree shows decreasing four-point and Ward discrepancies under mesh doubling.

## Motivation

Near a small eigenvalue a source perturbation can dominate a stationary interaction. Identifying the mode with the smallest eigenvalue alone misses the role of the forcing. We resolve the response by mode and track a reflected cutoff partner in exchange.

## Construction

In an equilibrated gauge-fixed eigenbasis a residual force f drives mode k by its projection divided by λₖ. Integrate the derivative of a trilinear functional along the straight interpolation of all three fields from sampled to stationary. The integrand is quadratic, so two Gauss nodes give the exact polynomial integral. This apportions cross terms without deciding which leg to replace first.

## Results

At 64 layers the reported bare and matched microscopic errors are 17.62% and 13.96%. Operator and source swaps give excursions of 3718 and 281 in Einstein units. In the separate reflected bare tree the combined error across sixteen balanced polarizations at the second transfer drops from 8.05% to 2.01% to 0.503%. The ratios are near four, consistent with an inverse-square mesh trend.

## Interpretation and limits

The four-point comparison includes contact and all three exchanges. The cutoff exchange and two Ward diagnostics decay over the tested meshes, but a negative-residue partner can still matter at finite spacing. The bare tree sequence cannot be assigned to the microscopic cubic calculation.

## Related literature

[Lorentzian spinfoam propagator](https://arxiv.org/abs/1109.6538) · [From spin foams to area metric dynamics to gravitons](https://arxiv.org/abs/2203.02409)

## Research and authorship

Jan Erik Sola Foss initiated the project. GPT-6.2 was used through OpenAI Codex for research and code development. This manuscript was drafted with AI assistance from the project records. Independent specialist review is pending.

## Related papers

[Tensor propagation](../../papers/tensor-propagation/README.md) · [Gaussian boundary states](../../papers/gaussian-boundary-states/README.md) · [Two-graviton cut](../../papers/two-graviton-cut/README.md)

<details>
<summary>Research notes, data and Julia code</summary>

[LaTeX source](supplement/latex/source-sensitive-cubic-errors-and-a-cutoff-exchange.tex) · [Source excerpts](supplement/evidence.md) · [Supporting calculations](supplement/README.md)

</details>
