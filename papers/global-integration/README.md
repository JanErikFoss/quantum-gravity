# Curved Regge response from degenerate refinement in Lorentzian EPRL spin foams

[Collection](../../README.md) · Jan Erik Sola Foss · 19 December 2026

[Retitled PDF with proofs](curved-regge-response-from-degenerate-refinement-in-lorentzian-eprl-spin-foams.pdf) · [alphaXiv v4](https://www.alphaxiv.org/abs/2612.lorentzian-eprl-regge-responsev4) · [v3](https://www.alphaxiv.org/abs/2612.lorentzian-eprl-regge-responsev3) · [v2](https://www.alphaxiv.org/abs/2612.lorentzian-eprl-regge-responsev2) · [Original version](https://www.alphaxiv.org/abs/2612.lorentzian-eprl-regge-responsev1)

*Can a boundary measurement recover curved vacuum Regge equations even when the leading refined geometries are degenerate?*

An exterior observer can detect a curved vacuum solution of the old length equations even when every placement contributing at leading order has a collapsed triangle. The leading amplitude is a coherent integral over the ten lines through the parent edges. Contributions on those lines can interfere.

The repository PDF differs from alphaXiv v4 only in the title. The published title uses "and" in place of "from". Revision 4 includes analytical proofs for the model-specific estimates left conditional in v3. Independent mathematical review is welcome. The main text states the results, the proof guide gives two reading paths, and the appendices contain the detailed derivations.

## What changed

* Theorem 1 gives an expansion in the full exterior norm for a finite chain with one central replacement on the specified generic boxes. S3–S6 cover the original integral, the compact law, moving shells and the absolute residue.
* Theorem 4 gives the limiting packet law, with a separate normalization for each scalar insertion of positive leading intensity.
* Theorem 5 treats a one-link family. For almost every geometry in a common open patch the curved branch has positive weight simultaneously for every finite positive T. S7–S9 give the determinant argument, the ten real source directions and the order of the geometric choices.

The regulator is removed first. The large-spin limit uses γ = T/√J with T fixed and positive. The results do not establish survival at T = 0, fixed nonzero γ, arbitrary repeated refinement, a physical inner product or a continuum limit. Section 7 distinguishes suppression at fixed acceptance from the stronger rate that would require a separate regular-placement estimate.

## Priorities for independent review

1. Check the angular estimates at ideal ends and the moving-center derivatives before the annulus sum in S4–S5.
2. Follow the determinant normalization through the cut and the sign of the measure in S6–S7.
3. Check that the real rank on the physical stationary section in S8 holds with the parent and feedback fixed. Then check the common domain and the exceptional-set argument in S9.

<details>
<summary>Reproducibility and source</summary>

[Julia instructions and verification guide](supplement/README.md) · [Article source](supplement/latex/curved-regge-response-from-degenerate-refinement-in-lorentzian-eprl-spin-foams.tex) · [Appendix sources](supplement/latex/proofs-and-dependencies.tex)

The article identifies the Julia code revision `351acea5383057eb9e7684b094addcba1bfd99c9`. The archived notes are optional provenance. The argument can be assessed without the internal register.

</details>
