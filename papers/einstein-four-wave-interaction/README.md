# Recovering the Einstein Four-Wave Interaction in Lorentzian EPRL Spin Foams

*A fixed-mean response and its realization on a prepared family*

Jan Erik Sola Foss · 21 December 2026 · [alphaXiv v2](https://www.alphaxiv.org/abs/2612.lorentzian-eprl-einstein-four-wave-interactionv2) · Preprint for mathematical review

**[Read the paper](recovering-the-einstein-four-wave-interaction-in-lorentzian-eprl-spin-foams.pdf)** · [LaTeX source](supplement/latex/recovering-the-einstein-four-wave-interaction-in-lorentzian-eprl-spin-foams.tex) · [Reproduce the checks](supplement/README.md) · [Proof guide](supplement/review.md)

On one prepared family, the Einstein four-wave interaction emerges in a fourth derivative at fixed mean of a common spin record. A detector calibrated from lower moments realizes the same limit. Whether the original unconstrained readings recover it depends on two unresolved displacement terms.

**Read pages 1–10 for the argument and page 11 for the proof guide.** The boundary estimate occupies pages 12–16. Appendices A–K give the construction and the remaining proofs in the same 78-page PDF.

## Reading the argument

| Question | Where to look | What to check |
| --- | --- | --- |
| What would count as an interaction? | Section 2, pp. 2–3 | The continuum kernel is 9/4 in a right-angle example before packet integration. A pure gauge substitution cancels the contact against the three exchanges. |
| Where do the Einstein vertices come from? | Section 3 and Propositions 13–14, pp. 28 and 31 | The prescribed phase fixes the quadratic normalization. The matched spin gradient supplies both higher derivatives. |
| What remains for the original detector? | Section 4, pp. 5–7 | Corollary 5 tests the pole and finite correction separately. Agreement between strengths alone can miss a finite shift. |
| What does fixing the mean remove? | Section 5, pp. 7–8 | Compare the exact source elimination (5.2) and the signed estimate (5.3). The record can use interior spins on both histories. |
| How is the detector calibrated? | Section 6, pp. 9–10, and K.4, pp. 75–77 | Proposition 6 cancels the extra exchange. Equation (6.5) shows why lower moments leave room for other readings even on four distinct packets. |
| Can the final surface spoil the regular limit? | Section 8, pp. 12–16, and Appendices F–J, pp. 47–72 | Retain the open hinge rows and test the ordered bound twice before using the improved loss estimate. |

The proof uses one region, a prescribed state, fixed spin apertures and a specific spin metric. A joined region would require separate internal sums on each history. Composition, physical selection of the constraint, unrestricted regulator removal and unitarity remain open.

## Reproduction

The PDF pins the [companion archive](supplement/controls.zip), guides and proof sources to papers commit [`d27dbdd91794241f70cb98fcdbdf274d6ac58424`](https://github.com/JanErikFoss/quantum-gravity/tree/d27dbdd91794241f70cb98fcdbdf274d6ac58424/papers/einstein-four-wave-interaction/supplement). The reader copy changes the revision identifier in the LaTeX source to point to that snapshot. The archive contains the Julia dependencies for twenty entry points. The [review guide](supplement/review.md) includes 138 further exact checks. These are finite controls. Independent mathematical review of the estimates is pending.

To rebuild the PDF keep the thirteen files in [the LaTeX directory](supplement/latex) together. From that directory run

~~~sh
tectonic recovering-the-einstein-four-wave-interaction-in-lorentzian-eprl-spin-foams.tex
~~~

The review build used Tectonic 0.15.0. The command writes the rebuilt PDF beside the source. The reader copy is at the top of this paper folder.

Jan Erik Sola Foss directed the research with extensive assistance from GPT-6.3 through OpenAI Codex.
