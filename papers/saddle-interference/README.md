# What two stationary contributions can repair under refinement

[Research collection](../../README.md) · Jan Erik Sola Foss · Working paper · 14 December 2026 · **[Download PDF](what-two-stationary-contributions-can-repair-under-refinement.pdf)**

*How much discrepancy can a second saddle remove if the mean must also agree?*

For a fixed principal and secondary fine saddle, allowing arbitrary complex mixing leaves a substantial edge-response discrepancy when the first derivative cannot worsen.

## Motivation

A relative saddle weight affects the mean and the connected second derivative simultaneously. Optimizing only the second derivative admits mixtures that fail an independently observable first-order condition.

## Construction

Let B be the principal response, D the secondary difference, v the mean difference and d the coarse mean minus the principal mean. Twice differentiating the logarithm of the weighted sum gives C(z)=B+zD+z(1−z)vvᵀ for normalized complex fraction z at the anchor and source-independent external weights. Analytic derivatives use transpose. The norm uses the Hermitian product. Completing the square restricts z to a disk centered at p=v†d/(v†v), with squared radius (f²‖d‖²−‖d−pv‖²)/‖v‖² for residual fraction f and v≠0.

## Results

At the reference p=−0.59966−0.01855i retains 34.33% of the original mean error but raises the edge discrepancy to 23.04%. At f=1 the archived disk calculation brackets the optimum between 21.43654% and 21.43668%, against 21.43801% initially. At f=0.5 the lower estimate rises to 22.41937%.

## Interpretation and limits

The edge observable involves inversion, so a projection bound on spin matrices alone would be insufficient. The numerical disk calculation uses a polynomial inverse expansion and residual control. Its inputs are stationary derivatives, without a bound here on all upstream numerical errors. A third saddle changes the feasible set.

## Related literature

[Spinfoam on Lefschetz Thimble](https://arxiv.org/abs/2012.11515) · [Complex critical points and curved geometries in four-dimensional Lorentzian spinfoam quantum gravity](https://arxiv.org/abs/2110.10670)

## Research and authorship

Jan Erik Sola Foss initiated the project. GPT-6.2 was used through OpenAI Codex for research and code development. This manuscript was drafted with AI assistance from the project records. Independent specialist review is pending.

## Related papers

[Complex saddle contacts](../../papers/complex-saddle-contacts/README.md) · [Compact contour deformation](../../papers/compact-contour-deformation/README.md)

<details>
<summary>Research notes, data and Julia code</summary>

[LaTeX source](supplement/latex/what-two-stationary-contributions-can-repair-under-refinement.tex) · [Source excerpts](supplement/evidence.md) · [Supporting calculations](supplement/README.md)

</details>
