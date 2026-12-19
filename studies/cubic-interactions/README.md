# Source-sensitive cubic errors and a cutoff exchange

[Part of the consolidated paper](../../papers/tensor-poles-and-boundary-forcing/README.md) · Jan Erik Sola Foss · 14 December 2026 · **[Study PDF](source-sensitive-cubic-errors-and-a-cutoff-exchange.pdf)**

*Why can replacing a slab operator or its boundary force in isolation make the cubic response much worse?*

Eliminating auxiliary variables changes both the interior equations and the force. At 64 layers the matched metric cubic differs from the reference by 13.90%. Including the auxiliary contributions gives 13.96%. Either unmatched combination gives an error hundreds of times the reference or more.

## A separate four-point test

On a reflected bare Regge mesh the combined discrepancy across sixteen locally balanced polarization choices falls from 8.05% to 2.01% to 0.503%. The [Julia check](supplement/README.md) recombines all 48 records. This trend applies to the bare tree. The microscopic cubic experiment has only two resolutions in the comparison.

## Research and authorship

Jan Erik Sola Foss initiated the project. GPT-6.2 was used through OpenAI Codex for the original research and code development. The revised analysis and manuscript were prepared with AI assistance. Independent specialist review is pending.

## Related papers

[Tensor propagation](../../studies/tensor-propagation/README.md) · [Gaussian boundary states](../../studies/gaussian-boundary-states/README.md) · [Two-graviton cut](../../studies/two-graviton-cut/README.md)

<details>
<summary>Research notes, data and Julia code</summary>

[LaTeX source](supplement/latex/source-sensitive-cubic-errors-and-a-cutoff-exchange.tex) · [Source excerpts](supplement/evidence.md) · [Supporting calculations](supplement/README.md)

</details>
