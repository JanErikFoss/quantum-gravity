# An exact three-face obstruction in parity coarse graining

[Research collection](../../README.md) · Jan Erik Sola Foss · Working paper · 14 December 2026 · **[Download PDF](an-exact-three-face-obstruction-in-parity-coarse-graining.pdf)**

*How many exterior face labels must a model couple to reproduce parity coarse graining?*

A binary reduction of two overlapping Pachner moves gives an exact answer. Positive factors on individual faces or pairs of faces cannot reproduce the final-to-initial ratio unless the internal odd-label weight is one. The obstruction persists when the final weights change arbitrarily, provided they remain positive and depend only on the internal bits.

## Why three faces matter

Each doubled spin contributes a parity bit. At a tetrahedron the four bits sum to zero modulo two. Solving these constraints leaves 8,192 admissible boundary patterns. Each has exactly one coarse extension and two fine extensions.

Flip one edge of the original internal triangle. This pairs the boundary patterns, flips the coarse bit and preserves both fine assignments. The log ratio therefore has a coefficient of $\frac12\log z$ at the old triangle character. On the constrained exterior this character needs at least three faces. The paper proves the minimum and computes the optimal root-mean-square log error of a pair-factor approximation.

## Full spectrum for equal fugacities

| Minimum faces required | Number of nonconstant terms when $z\ne1$ |
| --- | ---: |
| One | 0 |
| Two | 9 |
| Three | 1 |
| Four | 6 |

The [independent enumeration](supplement/julia/verify_parity.jl) builds incidence matrices from the simplices, then checks the symbolic coefficients using integer arithmetic. Both labellings have the same combinatorics. This theorem concerns parity counting. Spin magnitudes, intertwiner multiplicities, boundary-dependent weights and complex EPRL amplitudes require separate analysis.

The calculation builds on [general spin transformations](https://arxiv.org/abs/1007.1870) and [spin-foam coarse graining](https://arxiv.org/abs/1109.4927).

## Research and authorship

Jan Erik Sola Foss initiated the project. GPT-6.2 was used through OpenAI Codex for the original research and code development. The revised analysis and manuscript were prepared with AI assistance. Independent specialist review is pending.

## Related papers

[Coherent recovery](../../papers/coherent-recovery/README.md) · [Higher-shell reconstruction](../../papers/higher-shell-reconstruction/README.md) · [Spectator memory](../../papers/spectator-memory/README.md)

<details>
<summary>Research notes, data and Julia code</summary>

[LaTeX source](supplement/latex/an-exact-three-face-obstruction-in-parity-coarse-graining.tex) · [Source excerpts](supplement/evidence.md) · [Supporting calculations](supplement/README.md)

</details>
