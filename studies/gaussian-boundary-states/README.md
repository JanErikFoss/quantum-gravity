# When two boundary displacement planes admit no common Gaussian vacuum

[Part of the consolidated paper](../../papers/gaussian-spin-foam-transfer/README.md) · Jan Erik Sola Foss · 14 December 2026 · **[Study PDF](when-two-boundary-displacement-planes-admit-no-common-gaussian-vacuum.pdf)**

*Can one pure Gaussian close the coherent frame at two different propagation durations?*

For two symplectic displacement planes the criterion is that the product of their symplectic reflections be diagonalizable over the complex numbers with all eigenvalues on the unit circle. The proof uses a common invariant metric and a compatible complex structure.

## Three axes at two durations

The paper compares four and eight steps at a wavelength of 128 cells. The excess measures a normalized coherent overlap after transferring a metric fitted at four steps.

| Axis | Transferred excess | Common metric with matched configurations |
| --- | ---: | --- |
| 1 | 28.15% | Exists for the supplied matched planes |
| 2 | 26.35% | Excluded by an excessive trace |
| 3 | 25.99% | Excluded by a negative trace of a square |

On axis 1 the stored configuration subspaces differ by less than $2\times10^{-14}$ in projector norm. Replacing the second configuration basis by the first changes the exact verdict. The physical conclusion for this axis remains open. The two other exclusions survive this control.

[Six regenerated planes](supplement/data/) and an [independent Julia check](supplement/julia/verify_planes.jl) make the exact signs reproducible. These tests concern a finite spin-and-shape model. They do not bound the error of the microscopic solver or determine a physical vacuum. See [Hackl and Bianchi on Gaussian structures](https://arxiv.org/abs/2010.15518).

## Research and authorship

Jan Erik Sola Foss initiated the project. GPT-6.2 was used through OpenAI Codex for the original research and code development. The revised analysis and manuscript were prepared with AI assistance. Independent specialist review is pending.

## Related papers

[Tensor propagation](../../studies/tensor-propagation/README.md) · [Cubic interactions](../../studies/cubic-interactions/README.md) · [Two-graviton cut](../../studies/two-graviton-cut/README.md)

<details>
<summary>Research notes, data and Julia code</summary>

[LaTeX source](supplement/latex/when-two-boundary-displacement-planes-admit-no-common-gaussian-vacuum.tex) · [Source excerpts](supplement/evidence.md) · [Supporting calculations](supplement/README.md)

</details>
