# Curved Regge response from degenerate refinement in Lorentzian EPRL spin foams

*Global asymptotics and noncancellation for a single 1 → 5 move*

[Collection](../../README.md) · Jan Erik Sola Foss · 19 December 2026

[Revision 5 draft with proofs](curved-regge-response-from-degenerate-refinement-in-lorentzian-eprl-spin-foams.pdf) · [alphaXiv v4](https://www.alphaxiv.org/abs/2612.lorentzian-eprl-regge-responsev4) · [v3](https://www.alphaxiv.org/abs/2612.lorentzian-eprl-regge-responsev3) · [v2](https://www.alphaxiv.org/abs/2612.lorentzian-eprl-regge-responsev2) · [Original version](https://www.alphaxiv.org/abs/2612.lorentzian-eprl-regge-responsev1)

A boundary measurement can reveal curvature in the original complex even when every leading placement of the new vertex has a collapsed triangle. The test reconstructs lengths from momenta without imposing the vacuum equations.

## Reading the paper

| Result | Scope | Proof |
| --- | --- | --- |
| **Theorem 1 · Global asymptotics** | The unrestricted spin sum on each prepared finite chain gives a leading exterior amplitude on the ten lines through the parent edges. | Section 3 and S1–S6 |
| **Theorem 2 · Noncancellation** | On an open one-link family the curved coefficient survives for almost every geometry simultaneously for all T > 0. A power bound controls near cancellation over compact positive intervals. | Section 4 and S7–S9 |
| **Theorem 3 · Boundary measurement** | Several curved solutions can pass. On this one-link family, selecting by measured exterior lengths alone preserves positive curvature weight if it retains a positive share of outcomes. | Section 5, Eqs. (10)–(11) and Propositions S9.4–S9.5 |

**What the lower bound means.** Fix the prepared window. If the retained share tends to δ > 0, the fraction showing curvature among those retained has lower limit at least $c\delta^{2/\beta}$, where β is the exponent from Theorem 2. The rule may change with J. A rule using momenta could reject the curved outcomes directly.

The result covers one subdivision. The regulator is removed at fixed J before taking J → ∞ with γ = T/√J at fixed T > 0. It gives no finite-spin rate for detection, physical inner product or continuum limit. Corollary 1 explains why detecting curvature cannot establish nondegenerate refinement.

## Priorities for independent review

1. Check the angular estimates at ideal ends and the moving centers before the annulus sum in S4–S5.
2. Follow the determinant branch through the cut and the sign of the measure in S6–S7.
3. Check the real rank at fixed parent and feedback in S8. In Lemma S9.3 verify the covering estimate, the common choice of coefficient across T and both factors restored after normalization.
4. Test the tied sign choices in Proposition S9.4 and the common denominator of the two measurement densities in Proposition S9.5.

## Versions

In the revision 5 draft, pages 1–7 give the argument, page 8 gives the credits and references, and [the guide on page 9](curved-regge-response-from-degenerate-refinement-in-lorentzian-eprl-spin-foams.pdf#page=9) links to the detailed proofs. The public alphaXiv version is v4, titled with “and” in place of “from”. It introduced the analytical arguments for estimates left conditional in v3. Both versions invite independent mathematical review.

<details>
<summary>Reproducibility and source</summary>

[Julia instructions and verification guide](supplement/README.md) · [Article source](supplement/latex/curved-regge-response-from-degenerate-refinement-in-lorentzian-eprl-spin-foams.tex) · [Appendix sources](supplement/latex/proofs-and-dependencies.tex)

The article identifies the Julia code revision `6b08260548d13d0f36e834588f0d3cdb84ca2640`. The archived notes are optional provenance. The argument can be assessed without the internal register.

</details>
