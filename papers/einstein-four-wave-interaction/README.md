# Recovering the Einstein Four-Wave Interaction in Lorentzian EPRL Spin Foams

*A conditional theorem on boundary stability and detector calibration*

Jan Erik Sola Foss · 20 December 2026 · Draft for mathematical review

**[Read the paper](recovering-the-einstein-four-wave-interaction-in-lorentzian-eprl-spin-foams.pdf)** · [LaTeX source](supplement/latex/recovering-the-einstein-four-wave-interaction-in-lorentzian-eprl-spin-foams.tex) · [Reproduce the checks](supplement/README.md) · [Proof guide](supplement/review.md)

Can a curvature detector recover the Einstein four-wave interaction without fitting four-point data? The paper derives the quadratic, cubic and quartic Einstein vertices on a matched geometric branch. Under explicit propagation and boundary estimates it recovers the regular interaction. A detector calibrated once per mesh with second and third moments gives the corresponding fourth cumulant under additional uniform bounds.

**Page 1 states all three theorems and links to their proofs.** Pages 2–16 develop the argument. The guide on page 16 maps the proofs and remaining assumptions. Appendices A–E on pages 17–43 derive sufficient estimates for the five inputs. Page 44 lists the computational checks and references.

On page 2 the right-angle Einstein kernel equals **9/4** before packet integration. The contact and three exchange terms cancel for a pure gauge variation. This example fixes the continuum target independently of the detector.

## Reading the results

| Question | Result | Scope |
| --- | --- | --- |
| Where does the Einstein interaction enter? | Propositions 15–16, pp. 28 and 31 | The matched spin gradient fixes the metric vertices. Inverting on the non-null regular section gives the exchange sign and normalization. |
| Can this periodic calculation be used in a finite region? | Proposition 18, p. 37 | Requires linear transmission, at most polynomial growth of the finite inverse, and estimates for forces and responses outside the main frequency band. |
| Does the regular interaction retain the Einstein contact and all three exchanges? | Theorem 1, proof on p. 9 | Conditional on interior transfer, graph estimates and geometric reconstruction through the shared surface. |
| Does the original nonlinear detector see that answer? | Theorem 2 and Corollary 8, pp. 11–12 | Agreement with Einstein at two distinct strengths is equivalent to decay of both corrections. Equation (7.9) separates them if the third moments meet the accuracy bound following (7.7). |
| Can a calibrated detector retain the interaction? | Proposition 9, Section 8.1 | An exact finite identity removes the entire common exchange using second and third moments. It preserves the rest of the tree. |
| Can the detector be set up before the packets are chosen? | Theorem 3, proof on p. 15 | For fixed early and late settings the readings agree exactly on overlapping lists. Convergence for every fixed separated quartet requires additional uniform control as the calibration space grows. |

Corollary 19 on page 40 gives a further conditional result. A particular seminorm of the corrected exterior response tends to zero. It does not measure shared displacements, so the conclusion leaves the original detector test open.

Section 9 explains why repeating one packet at two times can change the conclusion. A specific timing response, if present, forces the scaled fourth cumulant to diverge for that reflected list. For separated packets it gives a second test for transmission across an extra region, conditional on both expansions. Two regions can agree and still share a bias. The Gaussian example for a moving output is in the review guide.

The initial state is calibrated using a continuum two-point response. No four-point value is supplied to the detector. The calculation leaves the selection of a physical state and observable open.

## Version and review

The [review guide](supplement/review.md) identifies the dependencies that need independent checks in one microscopic family. The exact [companion archive](supplement/controls.zip) and its instructions are in papers commit `48af45a274ffbf8d431b4e5db95b9fbb2e479001`. The ten programs have 1,486 primary assertions, including tests of the metric expansion and the refinement exponents. The guide adds 60 exact checks of the two-strength test, reflection and calibration. The tests use Julia 1.12.3.

To rebuild the PDF, keep all six files in [the LaTeX directory](supplement/latex) together. From that directory run

~~~sh
tectonic recovering-the-einstein-four-wave-interaction-in-lorentzian-eprl-spin-foams.tex
~~~

The review build used Tectonic 0.15.0. The command writes the rebuilt PDF beside the source. The reader copy is at the top of this paper folder.

Jan Erik Sola Foss directed the project with extensive assistance from GPT-6.3 through OpenAI Codex. Independent specialist review is pending.
