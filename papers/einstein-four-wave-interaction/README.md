# Recovering the Einstein Four-Wave Interaction in Lorentzian EPRL Spin Foams

*Boundary stability and a calibrated fourth cumulant on one prepared refinement*

Jan Erik Sola Foss · 20 December 2026 · Draft for mathematical review

**[Read the paper](recovering-the-einstein-four-wave-interaction-in-lorentzian-eprl-spin-foams.pdf)** · [LaTeX source](supplement/latex/recovering-the-einstein-four-wave-interaction-in-lorentzian-eprl-spin-foams.tex) · [Reproduce the checks](supplement/README.md) · [Proof guide](supplement/review.md)

For one prepared family of Lorentzian EPRL spin foams, the paper derives the Einstein four-wave interaction in the regular part of a boundary return. A detector calibrated once per mesh with second and third cumulants recovers the same interaction in its scaled connected fourth cumulant. The calibration precedes the choice of the four separated packets. The original detector retains an unresolved contribution from displacements of the shared boundary.

**Start on page 1.** The three theorems state what follows from five sets of estimates. The guide on page 17 locates the verification of those estimates on one family. Corollary 29 on page 81 collects the conclusion. The derivation, proofs and references are in a single 82-page PDF.

## Reading the argument

| Question | Where to look | What to check |
| --- | --- | --- |
| What would count as an interaction? | Section 2, p. 2 | The continuum kernel is 9/4 in a right-angle example before packet integration. A pure gauge substitution cancels the contact against the three exchanges. |
| Where do the Einstein vertices come from? | Propositions 15–16, pp. 29 and 32 | Differentiate the matched spin gradient, then invert at non-null exchange momentum. The prescribed two-point phase fixes incoming normalization. |
| How does the finite region enter? | Appendices F–H, pp. 44–62 | The construction fixes a spin norm, real counting return, incident profile and joint scaling at d = 14. The finite inverse controls linear transmission and errors after differentiation. |
| Can the final boundary spoil the regular interaction? | Theorem 1, p. 9 and Appendices I–K, pp. 63–77 | Keep both histories and the full open equations. The ordered estimate is used on two distinct pairs and on a pair against itself before tightening the loss bound. |
| What does the original reading measure? | Theorem 2 and Corollary 8, pp. 11–12 and Appendix L | Agreement with Einstein at two distinct strengths requires both the pole and the finite correction to decay. Neither decay is asserted. |
| Which data set the detector? | Proposition 9 and Theorem 3, pp. 13–15 and Section L.4 | The two signs of the response and signed lower cumulants fix the correction. Each reading acts on one history. No four-point target enters the fit. |

The argument uses fixed spin apertures, a prescribed state, a specific positive spin metric and a single return. It leaves open the physical selection of these data, stability under extension to another region, an unrestricted continuum limit and unitarity. Section 9 gives separate tests for repeated packets and for changing the region. The proof of the separated result uses neither extension.

## Reproduction

The PDF pins the [companion archive](supplement/controls.zip), guides and proof sources to papers commit `e9a252a6c2c7e308506ed31c8d4ea93d2317bd05`. The reader copy changes the revision identifier in the LaTeX source to point to that snapshot. The archive contains the Julia dependencies for twenty entry points. The [review guide](supplement/review.md) includes 88 further exact checks. These are finite controls. Independent mathematical review of the estimates is pending.

To rebuild the PDF keep the thirteen files in [the LaTeX directory](supplement/latex) together. From that directory run

~~~sh
tectonic recovering-the-einstein-four-wave-interaction-in-lorentzian-eprl-spin-foams.tex
~~~

The review build used Tectonic 0.15.0. The command writes the rebuilt PDF beside the source. The reader copy is at the top of this paper folder.

Jan Erik Sola Foss directed the research with extensive assistance from GPT-6.3 through OpenAI Codex.
