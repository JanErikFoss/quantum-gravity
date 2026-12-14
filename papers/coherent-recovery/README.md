# Coherent recovery across two overlapping Pachner moves

[Research collection](../../README.md) · Jan Erik Sola Foss · Working paper · 14 December 2026 · **[Download PDF](coherent-recovery-across-two-overlapping-pachner-moves.pdf)**

*Can the same coarse boundary state come from two preparations that refinement can distinguish?*

Two preparations can produce identical coarse boundary data and nearly orthogonal refined rays. On a fixed-spin tangent space, two extra coherent amplitudes suffice for linear reconstruction. The same prescription fails on the full exterior space.

## Motivation

A larger optimal signal after refinement need not mean information has been restored. The detector may have changed. We compare both optimized and frozen detectors, then ask a stricter question. Can any operation on the coarse output reproduce the two refined preparations?

## Construction

Write C, M and F for coarse, intermediate and final contractions on a common input space. A decoder D with F=DC exists exactly when ker C ⊆ ker F. Necessity follows by applying D to zero. For sufficiency define D(Cx)=Fx on the range and extend linearly. An auxiliary map A must therefore have rank at least rank(F restricted to ker C). Without a restriction on A this bound is sharp by choosing coordinates on the quotient of ker C by its intersection with ker F and extending them to the input.

## Results

At physical and virtual cutoffs (4,3) the original two shape probes have optimal distances 0.55710 and 0.82490 on the coarse and final graphs. The frozen coarse detector gives only 0.11775 on the final graph. In the enlarged tangent space the ranks are 5, 7 and 7. Taking a bright input u and an orthogonal coarse-dark v gives identical coarse outputs for (u±v)/√2 and final distance 0.9834. Any common normalized prediction incurs worst-case trace error at least 0.4917 by the triangle inequality.

## Interpretation and limits

Two amplitudes selected from M on the coarse kernel suffice here, though the reported worst filter success is about 0.000082 under the stated normalization. Dephasing the two blocks leaves a collision of distance 0.921. This excludes that record scheme. A preparation label supplied from outside could distinguish the inputs. In the full space F sees 59 missing directions and M supplies at most 35.

## Related literature

[Coarse graining spin foam quantum gravity — a review](https://arxiv.org/abs/2007.01315) · [Spin network entanglement: coarse-graining](https://arxiv.org/abs/2205.11205)

## Research and authorship

Jan Erik Sola Foss initiated the project. GPT-6.2 was used through OpenAI Codex for research and code development. This manuscript was drafted with AI assistance from the project records. Independent specialist review is pending.

## Related papers

[Parity correlations](../../papers/parity-correlations/README.md) · [Higher-shell reconstruction](../../papers/higher-shell-reconstruction/README.md) · [Spectator memory](../../papers/spectator-memory/README.md)

<details>
<summary>Research notes, data and Julia code</summary>

[LaTeX source](supplement/latex/coherent-recovery-across-two-overlapping-pachner-moves.tex) · [Source excerpts](supplement/evidence.md) · [Supporting calculations](supplement/README.md)

</details>
