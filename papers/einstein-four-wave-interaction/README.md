# Recovering the Einstein Four-Wave Interaction in Lorentzian EPRL Spin Foams

*A fixed-mean response and its realization on a prepared family*

Jan Erik Sola Foss · 21 December 2026 · Draft for mathematical review

**[Read the paper](recovering-the-einstein-four-wave-interaction-in-lorentzian-eprl-spin-foams.pdf)** · [LaTeX source](supplement/latex/recovering-the-einstein-four-wave-interaction-in-lorentzian-eprl-spin-foams.tex) · [Reproduce the checks](supplement/README.md) · [Proof guide](supplement/review.md)

For one prepared family, the fourth derivative at fixed mean of a common spin record converges after scaling to the Einstein four-wave tree. The record can involve interior spins of both histories. A detector calibrated once per mesh from second and third cumulants realizes the same limit with separate readings. The original unconstrained detector retains two unresolved displacement terms.

**Start on page 1** for the three theorems. Pages 2–17 derive and compare the responses. The proof guide on page 18 links to the construction and estimates in Appendices A–K. Everything is in one 79-page PDF.

## Reading the argument

| Question | Where to look | What to check |
| --- | --- | --- |
| What would count as an interaction? | Section 2, pp. 2–3 | The continuum kernel is 9/4 in a right-angle example before packet integration. A pure gauge substitution cancels the contact against the three exchanges. |
| Where do the Einstein vertices come from? | Propositions 13–14, pp. 30 and 33 | Differentiate the matched spin gradient, then invert at non-null exchange momentum. The prescribed two-point phase fixes incoming normalization. |
| How does the finite region enter? | Appendices A, D–E and H.2, pp. 19, 34–48 and 59–61 | The construction fixes a spin norm, real counting return, incident profile and joint scaling at d = 14. The finite inverse controls linear transmission and errors after differentiation. |
| Can the final boundary spoil the regular interaction? | Equation (3.3), pp. 9–10 and Appendices F–J, pp. 49–74 | Keep both histories and the full open equations. The ordered estimate is used on two distinct pairs and on a pair against itself before tightening the loss bound. |
| What does the original reading measure? | Theorem 2 and Corollary 8, pp. 11–12 and Appendix K | Agreement with Einstein at two distinct strengths requires both the pole and the finite correction to decay. Neither decay is asserted. |
| What does fixing the mean remove? | Theorem 1 and Section 7.3, pp. 13–14 | Eliminate a joint source in the original generating function. Check the exact identity before the estimate and the stability under polynomial changes of the record. |
| Which data set the detector? | Proposition 9 and Theorem 3, pp. 14–17 and Section K.4 | The two signs of the response and signed lower cumulants fix the correction. Each reading acts on one history. Equation (8.7) shows why lower responses alone cannot select a unique fourth. |

The argument uses fixed spin apertures, a prescribed state, a specific positive spin metric and a single return. It leaves open the physical selection of these data, stability under extension to another region, an unrestricted continuum limit and unitarity. The [review guide](supplement/review.md) keeps the conditional tests for repeated packets and a second region separate from the theorem.

## Reproduction

The PDF pins the [companion archive](supplement/controls.zip), guides and proof sources to papers commit `2f0c19075d9ac27dfdf4b3a508a16ba7c43320c2`. The reader copy changes the revision identifier in the LaTeX source to point to that snapshot. The archive contains the Julia dependencies for twenty entry points. The [review guide](supplement/review.md) includes 138 further exact checks. These are finite controls. Independent mathematical review of the estimates is pending.

To rebuild the PDF keep the thirteen files in [the LaTeX directory](supplement/latex) together. From that directory run

~~~sh
tectonic recovering-the-einstein-four-wave-interaction-in-lorentzian-eprl-spin-foams.tex
~~~

The review build used Tectonic 0.15.0. The command writes the rebuilt PDF beside the source. The reader copy is at the top of this paper folder.

Jan Erik Sola Foss directed the research with extensive assistance from GPT-6.3 through OpenAI Codex.
