# Curved Regge response from degenerate refinement in Lorentzian EPRL spin foams

*Global asymptotics and noncancellation for a single 1 → 5 move*

[Collection](../../README.md) · Jan Erik Sola Foss · 19 December 2026

[Revision 5 draft with proofs](curved-regge-response-from-degenerate-refinement-in-lorentzian-eprl-spin-foams.pdf) · [alphaXiv v4](https://www.alphaxiv.org/abs/2612.lorentzian-eprl-regge-responsev4) · [v3](https://www.alphaxiv.org/abs/2612.lorentzian-eprl-regge-responsev3) · [v2](https://www.alphaxiv.org/abs/2612.lorentzian-eprl-regge-responsev2) · [Original version](https://www.alphaxiv.org/abs/2612.lorentzian-eprl-regge-responsev1)

A boundary observer can detect a curved vacuum solution of the coarse Regge equations with positive limiting probability, even though every placement contributing at leading order has a collapsed triangle. The test reconstructs lengths from measured momenta without imposing the vacuum equations.

## Three results in one argument

| Result | Scope | Where to check it |
| --- | --- | --- |
| **Theorem 1 · Global asymptotics** | For any fixed finite chain on the specified geometric boxes, the unrestricted spin sum has a leading expansion in the full exterior norm. Its coefficient is a coherent integral over the ten lines through the parent edges. | Section 3 and S1–S6 |
| **Theorem 2 · Quantitative noncancellation** | On an open one-link family the curved coefficient survives for almost every geometry simultaneously for all T > 0. A power bound controls near cancellation over a whole interval. | Section 4 and S7–S9 |
| **Theorem 3 · Boundary measurement** | For each fixed nonzero exterior window in that family, the limiting probability of detecting curvature stays bounded away from zero on each compact positive T-interval. The test can accept several solutions. | Section 5, Eq. (10) and Proposition S9.4 |

For a fixed interval bounded away from zero and infinity, look at every geometry where the curved coefficient falls below a threshold η in modulus at least once. The volume of this set in exterior squared lengths is at most Aηᵝ for some A, β > 0. This describes the limiting coefficient. It supplies neither a numerical detection probability nor a uniform finite-spin error.

In the limit, the test rejects collapsed cells in the **coarse** solution, inconsistent orientations and flat solutions. It can still detect curvature when the **refined** placements are degenerate. Corollary 1 explains why selecting these outcomes cannot restore a leading response to admissible probes vanishing on the edge placements.

The calculation replaces one four-simplex. The regulator is removed at fixed J before the limit J → ∞ with γ = T/√J at fixed T > 0. Survival at T = 0, fixed nonzero γ, repeated refinement, a physical inner product and a continuum limit remain outside the result.

## Priorities for independent review

1. Check the angular estimates at ideal ends and the moving-center derivatives before the annulus sum in S4–S5.
2. Follow the determinant normalization through the cut and the sign of the measure in S6–S7.
3. Check that the real rank on the physical stationary section in S8 holds with the parent and feedback fixed. In Lemma S9.3 check the one-parameter covering estimate and the two factors restored on returning to the physical coefficient.
4. Trace the error from the five diagonal readings in Proposition S9.4 through the shrinking curvature threshold in Eq. (10). The single-cell Julia check tests the momentum formula only.

## Versions

In the revision 5 draft, pages 1–8 give the argument, page 9 lists references and [the guide on page 10](curved-regge-response-from-degenerate-refinement-in-lorentzian-eprl-spin-foams.pdf#page=10) links to the detailed proofs. The public alphaXiv version is v4, titled with “and” in place of “from”. It introduced the analytical arguments for estimates left conditional in v3. Both versions invite independent mathematical review.

<details>
<summary>Reproducibility and source</summary>

[Julia instructions and verification guide](supplement/README.md) · [Article source](supplement/latex/curved-regge-response-from-degenerate-refinement-in-lorentzian-eprl-spin-foams.tex) · [Appendix sources](supplement/latex/proofs-and-dependencies.tex)

The article identifies the Julia code revision `6b08260548d13d0f36e834588f0d3cdb84ca2640`. The archived notes are optional provenance. The argument can be assessed without the internal register.

</details>
