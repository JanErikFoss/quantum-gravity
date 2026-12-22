# Graviton Scattering, Probe Entanglement and Binding Energy in Lorentzian EPRL Spin Foams

Jan Erik Sola Foss · 23 December 2026 · 71 pages · Draft for mathematical review

**[Read the manuscript](graviton-scattering-probe-entanglement-and-binding-energy-in-lorentzian-eprl-spin-foams.pdf)** · [Review guide](supplement/review.md) · [Reproduce the checks](supplement/README.md) · [LaTeX](supplement/latex/graviton-scattering-probe-entanglement-and-binding-energy-in-lorentzian-eprl-spin-foams.tex)

The connected four-wave response converges to the tree-level Einstein interaction under explicit geometric and analytic assumptions. The same prepared state yields the vacuum covariance and the second-order response of curvature. Two further experiments use controlled phases to test probe entanglement and gravitational binding.

## Reading guide

| Pages | Question | Main result |
| --- | --- | --- |
| 1–4 | What do the experiments share? | Normalized overlap, measurements, assumptions and wave theorems |
| 5–25 | How do waves interact? | Theorem A recovers the contact term and three exchanges. Theorem B changes the spin weight for the fourth derivative. |
| 25–30 | Can the field entangle two probes? | Theorem C gives a limiting Bell–CHSH expectation above 2.55 and a separable spacelike control. |
| 30–35 | What contributes to mass? | Theorem D matches two binding corrections to the ADM energy of a relaxed elastic body. |
| 35–38 | What can an exterior probe distinguish? | Two bodies can agree in binding energy at the tested orders and still differ in tidal response. |
| 38–39 | Can we measure binding and radiation together? | Theorem E isolates the combined coefficient from seven settings of one external delay. |
| 40 | What remains open? | Scope and assumptions for each result |
| 41–59 | How do the boundary and composition arguments work? | Appendices A–E give the separate scattering proofs. Appendix F covers position measurements and recovery. |
| 59–60 | Why do the local vertices agree with Einstein gravity? | Proposition 13 derives the coefficients from the linearized hinge identity and changes of flat coordinates. |
| 60–63 | When do finite phases survive the signed spin sum? | Lemma 14 separates the raw, pin and profile estimates and bounds the effect of compact sources. |
| 63–65 | Which packets admit the signed comparison? | Proposition 15 restores all past spin steps under positive total width and a weak weight on every spin. |
| 65–67 | How does the phase follow from covariance? | Proposition 16 uses the difference of the open angles at the shared exit. |
| 67–68 | How is the filtered mass response derived? | Proposition 17 gives the compact inverse and geometric cubic independently of radiation. |
| 69–70 | What if the source is direct? | Proposition 18 gives the quadratic phase and the metric at the body. The cubic is still conditional. |

For the probe result, the early covariance must hold on the very same preparation. The principal wave tests still concern transport through the physical boundaries and the low-frequency part of the spectrum. For the seven-setting measurement, the filtered version uses the early radiation covariance. The direct version needs additional control of the cubic.

The incoming vacuum spectrum, probe couplings and material law are prescribed. Joint realization of the estimates on one explicit refining family remains open. The paper does not establish dynamical vacuum selection, physical unitarity or a finite-coupling continuum limit.

The [fixed companion archive](https://github.com/JanErikFoss/quantum-gravity/tree/8b876023da1bb8f3e48d2dd31a744594000890bb/papers/quantum-correlations-and-nonlinear-einstein-dynamics/supplement) contains 98 Julia entry points. The tests check finite calculations and do not certify the asymptotic hypotheses. The [incoming-state manuscript](https://github.com/JanErikFoss/quantum-gravity/tree/d73cda89f36a140a52d60a46bfb16cd2cf7079b0/papers/einstein-four-wave-scattering) is an earlier draft. The [fixed-mean preprint](https://www.alphaxiv.org/abs/2612.lorentzian-eprl-einstein-four-wave-interactionv2) remains separate.

## Rebuild the PDF

With Tectonic 0.15.0 available, run the following from this folder. The first run may download TeX resources.

~~~sh
cd supplement/latex
tectonic --outdir ../.. graviton-scattering-probe-entanglement-and-binding-energy-in-lorentzian-eprl-spin-foams.tex
~~~

The author used GPT-6.3 extensively through OpenAI Codex in the research, checks and drafting. Independent specialist review is pending.
