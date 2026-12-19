# Curved Regge response from degenerate refinement in Lorentzian EPRL spin foams

*Global asymptotics and noncancellation for a single 1 → 5 move*

[Collection](../../README.md) · Jan Erik Sola Foss · 19 December 2026

[Revision 5 draft with proofs](curved-regge-response-from-degenerate-refinement-in-lorentzian-eprl-spin-foams.pdf) · [alphaXiv v4](https://www.alphaxiv.org/abs/2612.lorentzian-eprl-regge-responsev4) · [v3](https://www.alphaxiv.org/abs/2612.lorentzian-eprl-regge-responsev3) · [v2](https://www.alphaxiv.org/abs/2612.lorentzian-eprl-regge-responsev2) · [Original version](https://www.alphaxiv.org/abs/2612.lorentzian-eprl-regge-responsev1)

A boundary observer can detect a curved vacuum solution of the coarse Regge equations with positive limiting probability. Yet every placement in the leading amplitude has a collapsed triangle. The same calculation establishes both facts.

## Three results in one argument

| Result | Scope | Where to check it |
| --- | --- | --- |
| **Theorem 1 · Global asymptotics** | For any fixed finite chain on the specified geometric boxes, the unrestricted spin sum has a leading expansion in the full exterior norm. Its coefficient is a coherent integral over the ten lines through the parent edges. | Section 3 and S1–S6 |
| **Theorem 2 · Noncancellation** | On an open one-link family the curved coefficient is nonzero for almost every geometry, simultaneously for every finite T > 0. | Section 4 and S7–S9 |
| **Theorem 3 · Boundary measurement** | The expansion gives the limiting momentum distribution. Noncancellation gives the curved branch positive weight in that family. | Section 5 and Proposition S9.4 |

Corollary 1 explains why selecting outcomes of probability bounded away from zero cannot restore a leading response to an admissible probe that vanishes on the edge placements. A placement labels a contribution to an amplitude. Only exterior outcomes receive probabilities here.

The calculation replaces one four-simplex. The regulator is removed at fixed J before the limit J → ∞ with γ = T/√J at fixed T > 0. Survival at T = 0, fixed nonzero γ, repeated refinement, a physical inner product and a continuum limit remain outside the result.

## Priorities for independent review

1. Check the angular estimates at ideal ends and the moving-center derivatives before the annulus sum in S4–S5.
2. Follow the determinant normalization through the cut and the sign of the measure in S6–S7.
3. Check that the real rank on the physical stationary section in S8 holds with the parent and feedback fixed. Then check the common domain and the exceptional-set argument in S9.

## Versions

In the revision 5 draft, pages 1–8 give the argument, page 9 lists references and [the guide on page 10](curved-regge-response-from-degenerate-refinement-in-lorentzian-eprl-spin-foams.pdf#page=10) links to the detailed proofs. The public alphaXiv version is v4, titled with “and” in place of “from”. It introduced the analytical arguments for estimates left conditional in v3. Both versions invite independent mathematical review.

<details>
<summary>Reproducibility and source</summary>

[Julia instructions and verification guide](supplement/README.md) · [Article source](supplement/latex/curved-regge-response-from-degenerate-refinement-in-lorentzian-eprl-spin-foams.tex) · [Appendix sources](supplement/latex/proofs-and-dependencies.tex)

The article identifies the Julia code revision `351acea5383057eb9e7684b094addcba1bfd99c9`. The archived notes are optional provenance. The argument can be assessed without the internal register.

</details>
