# Curved Regge response from degenerate refinement in Lorentzian EPRL spin foams

*Global asymptotics and noncancellation for a single 1 → 5 move*

[Collection](../../README.md) · Jan Erik Sola Foss · 19 December 2026

[Revision 5 with proofs](curved-regge-response-from-degenerate-refinement-in-lorentzian-eprl-spin-foams.pdf) · [alphaXiv v5](https://www.alphaxiv.org/abs/2612.lorentzian-eprl-regge-responsev5) · [v4](https://www.alphaxiv.org/abs/2612.lorentzian-eprl-regge-responsev4) · [v3](https://www.alphaxiv.org/abs/2612.lorentzian-eprl-regge-responsev3) · [v2](https://www.alphaxiv.org/abs/2612.lorentzian-eprl-regge-responsev2) · [Original version](https://www.alphaxiv.org/abs/2612.lorentzian-eprl-regge-responsev1)

A boundary measurement can reveal curvature in the original complex even when every leading placement of the new vertex has a collapsed triangle. The test reconstructs lengths from momenta without imposing the vacuum equations.

## Reading the paper

| Result | Scope | Proof |
| --- | --- | --- |
| **Theorem 1 · Global asymptotics** | The full spin sum gives an exterior amplitude on the ten extended edges. The paper constructs the required geometric patch for one link. Longer chains require the stated geometric inclusion. | Section 3 and S1–S6 |
| **Theorem 2 · Noncancellation** | On an open one-link family the curved coefficient survives for almost every geometry simultaneously for all T > 0. A power bound controls near cancellation over compact positive intervals. | Section 4 and S7–S9 |
| **Theorem 3 · Boundary measurement** | The test reconstructs the old lengths without knowing the stationary branch. It rejects a flattened old cell and can still detect curvature when a new triangle collapses. | Section 5, Eqs. (10)–(12) and Propositions S9.4–S9.5 |

**Which outcomes could hide the curvature?** Fix the preparation and keep a share $a>0$ of outcomes using only the measured squared lengths. Equation (12) gives the smallest possible limiting fraction passing the test as $L(a)/a$. The least favorable rule keeps the readings with the lowest conditional chance of passing. On the one-link family this minimum is positive at every fixed positive share.

**How much is guaranteed?** If the retained share tends to δ > 0, the fraction showing curvature among those retained has lower limit at least $c\delta^{2/\beta}$, where β is the exponent from Theorem 2. The rule may change with J. A rule using momenta could reject the curved outcomes directly.

The result covers one subdivision. The regulator is removed at fixed J before taking J → ∞ with γ = T/√J at fixed T > 0. It gives no finite-spin rate for detection, physical inner product or continuum limit. Corollary 1 explains why detecting curvature cannot establish nondegenerate refinement.

## Priorities for independent review

1. Check the angular estimates at ideal ends and the moving centers before the annulus sum in S4–S5.
2. Follow the determinant branch through the cut and the sign of the measure in S6–S7.
3. Check the real rank at fixed parent and feedback in S8. In Lemma S9.3 verify the covering estimate, the common choice of coefficient across T and both factors restored after normalization.
4. Test the tied sign choices in Proposition S9.4 and the common denominator of both densities in Proposition S9.5. Remark S9.6 illustrates how a tie affects the optimum.

## Versions

In revision 5, pages 1–7 give the argument, page 8 gives the credits and references, and [the guide on page 9](curved-regge-response-from-degenerate-refinement-in-lorentzian-eprl-spin-foams.pdf#page=9) links to the detailed proofs. Revision 5 adds the quantitative noncancellation bound, the boundary curvature test and the minimum detection probability under selection by measured lengths. Revision 4 used “and” in the title and supplied analytical arguments for estimates left conditional in v3. Independent mathematical review is welcome.

<details>
<summary>Reproducibility and source</summary>

[Julia instructions and verification guide](supplement/README.md) · [Article source](supplement/latex/curved-regge-response-from-degenerate-refinement-in-lorentzian-eprl-spin-foams.tex) · [Appendix sources](supplement/latex/proofs-and-dependencies.tex)

The article links to the [supplement at `2099ad7`](https://github.com/JanErikFoss/quantum-gravity/tree/2099ad731ab8f557d121d9aa429ca362a6d188dc/papers/global-integration/supplement) and the [tested Julia code at `6b08260`](https://github.com/JanErikFoss/quantum-gravity/tree/6b08260548d13d0f36e834588f0d3cdb84ca2640/papers/global-integration/supplement/julia). The archived notes are optional provenance. The argument can be assessed without the internal register.

</details>
