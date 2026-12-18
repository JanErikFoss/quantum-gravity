# Curved Regge response and degenerate refinement in Lorentzian EPRL spin foams

[Collection](../../README.md) · Jan Erik Sola Foss · 18 December 2026

[Article with proof appendices](curved-regge-response-and-degenerate-refinement-in-lorentzian-eprl-spin-foams.pdf) · [alphaXiv v2](https://www.alphaxiv.org/abs/2612.lorentzian-eprl-regge-responsev2) · [Original version](https://www.alphaxiv.org/abs/2612.lorentzian-eprl-regge-responsev1)

*Can a boundary measurement recover curved vacuum Regge equations even when the leading refined geometries are degenerate?*

This paper studies one stellar replacement in a finite chain. Under explicit compact and uniform tail estimates, the leading exterior amplitude samples placements of the new vertex on the ten extended parent edges. A separate noncancellation argument gives sufficient conditions for a positive curved vacuum contribution on a one-link family.

Section 4 gives an explicit bounded spin insertion. Section 7 bounds how much exterior weight a measurement can retain while detecting a smaller contribution. Sharpness requires a separate angle condition on the response vectors.

The analysis removes the spin regulator first and uses fixed positive T with γ = T/√J. It leaves fixed nonzero γ, repeated refinement and a physical pairing open.

## Independent review

The PDF includes both the article and the mathematical appendices. Follow the numbered links in the text or use the proof guide at the start of the appendices. The paper establishes a deterministic absolute moment at fixed scale in Theorem S2.5. Lemma S7.4 gives a new argument for the odd moment using uniqueness of the Cauchy transform. The central example remains **conditional**.

* For the full exterior expansion, check exhaustion by the proposed signed family in S3.5, the joint compact limit in S4.2 and the uniform shell estimates in S5.3. The explicit absolute residue integral also needs S6.2.
* For a positive curved contribution, check the cut and single-line representations in S7.2–S7.3, the identification of the algebraic matrices with the original Gaussian in S8.4 and the simultaneous geometric domain in S9.3.
* S10 compares the numerical and analytic questions, including the earlier statistical calculations. The local Julia tests do not establish the unresolved estimates.

<details>
<summary>Reproducibility and source</summary>

[Julia instructions and verification guide](supplement/README.md) · [Article source](supplement/latex/curved-regge-response-and-degenerate-refinement-in-lorentzian-eprl-spin-foams.tex) · [Appendix sources](supplement/latex/proofs-and-dependencies.tex)

The article identifies the Julia code revision `dc58c820932d0d06800f4774c7bb846e30c146a9`. The archived notes are optional provenance. The argument can be assessed without the internal register.

</details>
