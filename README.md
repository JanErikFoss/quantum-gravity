# Quantum gravity

Research papers and accompanying source files by Jan Erik Sola Foss, with GPT-6.2 via Codex credited in the manuscript for the research, implementation, and drafting.

## Absolute spin summability near the cuts of a Lorentzian EPRL subdivision

**Preprint · 10 December 2026**

The Lorentzian EPRL 1-to-5 move subdivides a four-simplex around one interior vertex. Ten internal triangle spins can then grow while the exterior geometry is held fixed. The paper bounds the absolute sum around each of the fifteen ways to split the five old vertices into two clusters. If the largest doubled spin is `k`, the within-cluster labels may grow as `k^η` for η < 1/24 at a 4+1 cut and η < 2/19 at a 3+2 cut.

The research agent concluded that the entire ten-spin sum converges absolutely for this fixed boundary. The paper gives an overview of the proposed proof for every limiting direction, including the separate estimate for the line endpoint. It verifies the spin-counting allocation at a collapsed edge, a mixed short/long group estimate, and the finite endpoint calculations. The remaining uniform geometric estimates in the proposed full proof await independent verification.

[Read the paper (PDF)](papers/spin-summability/spin_summability.pdf) · [LaTeX sources](papers/spin-summability/) · [Reproduce the finite calculations](papers/spin-summability/checks/)

[Read the agent's full fixed-patch argument and linked derivations](papers/spin-summability/sector-notes/)

[Lean 4 verification of the four-point shell exponent](papers/spin-summability/lean/)

To build the PDF with Tectonic, run:

```sh
cd papers/spin-summability
tectonic spin_summability.tex
```
