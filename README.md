# Quantum gravity

Research papers and accompanying source files by Jan Erik Sola Foss, with GPT-6.2 via Codex credited in the manuscript for the research, implementation, and drafting.

## Absolute spin summability near the cuts of a Lorentzian EPRL subdivision

**Preprint · 10 December 2026**

The Lorentzian EPRL 1-to-5 move subdivides a four-simplex around one interior vertex. Ten internal triangle spins can then grow while the exterior geometry is held fixed. The paper bounds the absolute sum around each of the fifteen ways to split the five old vertices into two clusters. If the largest doubled spin is `k`, the within-cluster labels may grow as `k^η` for η < 1/24 at a 4+1 cut and η < 2/19 at a 3+2 cut.

For the full ten-spin sum, the paper gives a local-to-global criterion and identifies the uniform geometric estimates needed in each sector. The Lean companion verifies the criterion, the continuous broad-cut and four-point exponent bounds, and an angular and radial estimate with unbounded boosts.

[Read the paper (PDF)](papers/spin-summability/spin_summability.pdf) · [LaTeX sources](papers/spin-summability/) · [Reproduce the finite calculations](papers/spin-summability/checks/)

[Read the sector derivations](papers/spin-summability/sector-notes/)

[Lean 4 proofs and reproduction instructions](papers/spin-summability/lean/)

To build the PDF with Tectonic, run:

```sh
cd papers/spin-summability
tectonic spin_summability.tex
```
