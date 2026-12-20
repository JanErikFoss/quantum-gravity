# Recovering the Einstein Four-Wave Interaction in Lorentzian EPRL Spin Foams

*A conditional theorem on boundary stability and detector calibration*

Jan Erik Sola Foss · 20 December 2026 · Draft for mathematical review

**[Read the paper](recovering-the-einstein-four-wave-interaction-in-lorentzian-eprl-spin-foams.pdf)** · [LaTeX source](supplement/latex/recovering-the-einstein-four-wave-interaction-in-lorentzian-eprl-spin-foams.tex) · [Reproduce the checks](supplement/README.md) · [Proof guide](supplement/review.md)

Can a curvature detector recover the Einstein four-wave interaction without fitting four-point data? The paper gives a conditional construction. It assumes the interior Einstein interaction, controls the shared final boundary and calibrates one detector per mesh using second and third moments before the packets are chosen.

**Page 1 states all three theorems and links to their proofs.** Pages 2–16 develop the argument. The guide on page 16 maps the proofs and remaining assumptions. Appendices A–E on pages 17–37 derive sufficient estimates for the five inputs. Page 38 lists the computational checks and references.

On page 2 the right-angle Einstein kernel equals **9/4** before packet integration. The contact and three exchange terms cancel for a pure gauge variation. This example fixes the continuum target independently of the detector.

## Reading the results

| Question | Result | Scope |
| --- | --- | --- |
| Does the regular interaction retain the Einstein contact and all three exchanges? | Theorem 1, proof on p. 9 | Conditional on interior transfer, graph estimates and geometric reconstruction through the shared surface. |
| Does the original nonlinear detector see that answer? | Theorem 2 and Corollary 8, p. 11 | Agreement with Einstein at two distinct strengths is equivalent to decay of both corrections. Equation (7.9) separates them if the third moments meet the accuracy bound following (7.7). |
| Can a calibrated detector retain the interaction? | Proposition 9, Section 8.1 | An exact finite identity removes the entire common exchange using second and third moments. It preserves the rest of the tree. |
| Can the detector be set up before the packets are chosen? | Theorem 3, proof on p. 15 | For fixed early and late settings the readings agree exactly on overlapping lists. Convergence for every fixed separated quartet requires additional uniform control as the calibration space grows. |

Corollary 16 on page 34 gives a further conditional result. A particular seminorm of the corrected exterior response tends to zero. It does not measure shared displacements, so the conclusion leaves the original detector test open.

Section 9 explains why repeating one packet at two times can change the conclusion. A specific timing response, if present, forces the scaled fourth cumulant to diverge for that reflected list. For separated packets it gives a second test for transmission across an extra region, conditional on both expansions. Two regions can agree and still share a bias. The Gaussian example for a moving output is in the review guide.

The initial state is calibrated using a continuum two-point response. No four-point value is supplied to the detector. The calculation leaves the selection of a physical state and observable open.

## Version and review

The [review guide](supplement/review.md) identifies the dependencies that need independent checks in one microscopic family. The exact [companion archive](supplement/controls.zip) and its instructions are in papers commit `1825529e553ad15fd33d7c4ab05c1919f41f08b9`. The eight programs have 1,240 primary assertions. The guide adds 60 exact checks of the two-strength test, reflection and calibration. The tests use Julia 1.12.3.

To rebuild the PDF, keep all six files in [the LaTeX directory](supplement/latex) together. From that directory run

~~~sh
tectonic recovering-the-einstein-four-wave-interaction-in-lorentzian-eprl-spin-foams.tex
~~~

The review build used Tectonic 0.15.0. The command writes the rebuilt PDF beside the source. The reader copy is at the top of this paper folder.

Jan Erik Sola Foss directed the project with extensive assistance from GPT-6.3 through OpenAI Codex. Independent specialist review is pending.
