# The Einstein Four-Wave Interaction from Lorentzian EPRL Spin Foams

*Convergence of the Regular Phase Contribution under Refinement*

Jan Erik Sola Foss · 20 December 2026 · Draft for mathematical review

**[Read the paper](the-einstein-four-wave-interaction-from-lorentzian-eprl-spin-foams.pdf)** · [LaTeX source](supplement/latex/the-einstein-four-wave-interaction-from-lorentzian-eprl-spin-foams.tex) · [Reproduce the checks](supplement/README.md) · [Proof guide](supplement/review.md)

A wave can have zero value at a boundary and still have a nonzero normal derivative. When an amplitude and its conjugate share a final geometry, this distinction matters even for measurements in the interior. The paper tests both histories with a common geometric variation to control the remaining boundary term.

## Reading the results

| Question | Result | Scope |
| --- | --- | --- |
| Does the regular interaction retain the Einstein contact and all three exchanges? | Theorem 5, Sections 4–6 | Conditional on interior transfer, graph estimates and geometric reconstruction through the shared surface. |
| Does the original nonlinear detector see that answer? | Theorem 6 and Corollary 7, Section 7 | A common displacement contribution remains. Both its pole and its finite correction have to vanish for agreement at two strengths. |
| Can a calibrated detector retain the interaction? | Proposition 8 and Corollary 9, Section 8 | The finite identity uses second and third moments. The limit also needs the stated uniform estimates. The first construction uses a fixed list. |
| Can the detector be set up before the packets are chosen? | Theorem 10, Section 8.3 | For fixed early and late settings the readings agree exactly on overlapping lists. Convergence for every fixed separated quartet requires additional uniform control as the calibration space grows. |

The initial state is calibrated using a continuum two-point response. No four-point value is supplied to the detector. The calculation leaves the selection of a physical state and observable open.

## Version and review

The article and appendices form one PDF. The exact [companion archive](supplement/controls.zip) and its instructions are in papers commit `b7343e9a934e5b9f1ddf2b30d697a9546d26e6ac`. The tests use Julia 1.12.3. The proof guide distinguishes estimates taken as inputs from implications proved in this draft.

Jan Erik Sola Foss directed the project with extensive assistance from GPT-6.3 through OpenAI Codex. Independent specialist review is pending.
