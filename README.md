# Quantum gravity

Research papers and accompanying source files by Jan Erik Sola Foss, with GPT-6.2 via Codex credited in the manuscript for the research, implementation, and drafting.

## Absolute spin summability near the cuts of a Lorentzian EPRL subdivision

**Preprint · 10 December 2026**

The Lorentzian EPRL 1-to-5 move subdivides a four-simplex around one interior vertex. Ten internal triangle spins can then grow while the exterior geometry is held fixed. The paper bounds the absolute sum around each of the fifteen ways to split the five old vertices into two clusters. If the largest doubled spin is `k`, the within-cluster labels may grow as `k^η` for η < 1/24 at a 4+1 cut and η < 2/19 at a 3+2 cut.

The broader fixed-patch argument assigns a neighborhood to every limiting direction. The paper verifies several of its analytic inputs and finite rate calculations. A proof of the full ten-spin sum still requires verification of the coupled group integrals in the remaining cases. Independent specialist review is outstanding.

[Read the paper (PDF)](papers/fixed-patch/fixed_patch.pdf) · [LaTeX sources](papers/fixed-patch/) · [Reproduce the finite calculations](papers/fixed-patch/checks/)

To build the PDF with Tectonic, run:

```sh
cd papers/fixed-patch
tectonic fixed_patch.tex
```
