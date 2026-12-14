# Compact contour deformation after a finite spin sum

[Research collection](../../README.md) · Jan Erik Sola Foss · Working paper · 14 December 2026 · **[Download PDF](compact-contour-deformation-after-a-finite-spin-sum.pdf)**

*Can a fixed-boundary deformation reduce cancellation while preserving the integral?*

A compact deformation improves the average phase magnitude on two three-dimensional sections while refined quadrature brings complex amplitudes and source covariances into closer agreement.

## Motivation

A gain in average phase is useful only if deformation preserves the target integral. A finite spin sum permits a direct comparison in which cancellations inside that sum are retained throughout the continuous deformation.

## Construction

Write W(z)=Σ aⱼ exp[(j−j₀)·r(z)] over four admissible doubled spins. On the parameter cube set zₖ=Rₖtₖ+iτhₖtₖ∏(1−tₘ²). Every boundary point stays fixed. For a holomorphic density the swept boundary contributes zero. Integrate with the complex Jacobian. A local bound |W/Wref−1|<1 additionally protects a logarithm chart. Zeros alone would not obstruct integration of W itself.

## Results

At v=0.002 the (5,5,8) rule changes the phase magnitude from 0.97333698 to 0.99287013. The amplitude discrepancy falls from 0.00437 on (3,3,8) to 0.0000298, with covariance discrepancy 0.0000135 on the finer rule. At v=0.005 a signed combination gives amplitude discrepancy 0.00000737 and covariance discrepancy 0.0000249.

## Interpretation and limits

The starting phases are already large. A signed quadrature is also different from a positive Monte Carlo sampling law. These tests do not estimate variance per unit time for the full integral. The zero exclusion pertains to the spin factor and requires separate regularity of the remaining density.

## Related literature

[Spinfoam on Lefschetz Thimble](https://arxiv.org/abs/2012.11515) · [Complex critical points and curved geometries in four-dimensional Lorentzian spinfoam quantum gravity](https://arxiv.org/abs/2110.10670)

## Research and authorship

Jan Erik Sola Foss initiated the project. GPT-6.2 was used through OpenAI Codex for research and code development. This manuscript was drafted with AI assistance from the project records. Independent specialist review is pending.

## Related papers

[Complex saddle contacts](../../papers/complex-saddle-contacts/README.md) · [Saddle interference](../../papers/saddle-interference/README.md)

<details>
<summary>Research notes, data and Julia code</summary>

[LaTeX source](supplement/latex/compact-contour-deformation-after-a-finite-spin-sum.tex) · [Source excerpts](supplement/evidence.md) · [Supporting calculations](supplement/README.md)

</details>
