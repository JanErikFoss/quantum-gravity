# The Einstein Four-Wave Interaction from Lorentzian EPRL Spin Foams

*A conditional refinement theorem for the regular phase contribution*

Jan Erik Sola Foss · 20 December 2026 · Draft for mathematical review

**[Read the paper](the-einstein-four-wave-interaction-from-lorentzian-eprl-spin-foams.pdf)** · [LaTeX source](supplement/latex/the-einstein-four-wave-interaction-from-lorentzian-eprl-spin-foams.tex) · [Reproduce the checks](supplement/README.md) · [Proof guide](supplement/review.md)

A wave can have zero value at a boundary and still have a nonzero normal derivative. When an amplitude and its conjugate share a final geometry, this distinction matters even for measurements in the interior. The paper tests both histories with a common geometric variation to control the remaining boundary term.

The single PDF keeps the main argument on pages 1–15. **Page 16 maps the proofs and remaining assumptions.** Appendices A–E on pages 17–37 derive sufficient estimates for the five inputs. Page 38 lists the computational checks and references.

## Reading the results

| Question | Result | Scope |
| --- | --- | --- |
| Does the regular interaction retain the Einstein contact and all three exchanges? | Theorem 5, Sections 4–6 | Conditional on interior transfer, graph estimates and geometric reconstruction through the shared surface. |
| Does the original nonlinear detector see that answer? | Theorem 6 and Corollary 7, Section 7 | A common displacement contribution remains. Both its pole and its finite correction have to vanish for agreement at two strengths. |
| Can a calibrated detector retain the interaction? | Proposition 8, Section 8.1 | An exact finite identity removes the entire common exchange using second and third moments. It preserves the rest of the tree. |
| Can the detector be set up before the packets are chosen? | Theorem 9, Section 8.2 | For fixed early and late settings the readings agree exactly on overlapping lists. Convergence for every fixed separated quartet requires additional uniform control as the calibration space grows. |

Corollary 16 on page 34 gives a further conditional result. A particular seminorm of the corrected exterior response tends to zero. It does not measure shared displacements, so the conclusion leaves the original detector test open.

Section 9 gives a Gaussian example in which two histories share a spin record at the output and can differ once that surface becomes internal. The example tests rotated channels. It leaves the unmodified interaction open.

The initial state is calibrated using a continuum two-point response. No four-point value is supplied to the detector. The calculation leaves the selection of a physical state and observable open.

## Version and review

The [review guide](supplement/review.md) identifies the dependencies that need independent checks in one microscopic family. The exact [companion archive](supplement/controls.zip) and its instructions are in papers commit `1826002420240ba3452ba1363eae9b374c2e62ec`. The tests use Julia 1.12.3.

To rebuild the PDF, keep all six files in [the LaTeX directory](supplement/latex) together. From that directory run

~~~sh
tectonic the-einstein-four-wave-interaction-from-lorentzian-eprl-spin-foams.tex
~~~

The review build used Tectonic 0.15.0. The command writes the rebuilt PDF beside the source. The reader copy is at the top of this paper folder.

Jan Erik Sola Foss directed the project with extensive assistance from GPT-6.3 through OpenAI Codex. Independent specialist review is pending.
