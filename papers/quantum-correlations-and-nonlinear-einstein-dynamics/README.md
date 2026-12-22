# Quantum Correlations and Nonlinear Einstein Dynamics from Lorentzian EPRL Spin Foams

*Conditional predictions for waves, probes and gravitating matter*

Jan Erik Sola Foss · 22 December 2026 · 60 pages · Draft for mathematical review

**[Read the manuscript](quantum-correlations-and-nonlinear-einstein-dynamics-from-lorentzian-eprl-spin-foams.pdf)** · [Review guide](supplement/review.md) · [Reproduce the checks](supplement/README.md) · [LaTeX](supplement/latex/quantum-correlations-and-nonlinear-einstein-dynamics-from-lorentzian-eprl-spin-foams.tex)

What can the phase of a Lorentzian EPRL amplitude tell us about waves, quantum probes and the energy of gravitating matter? The paper starts with three measurements on one incoming state. It then asks what additional information is needed to predict entanglement and to weigh the energy carried by a wave.

## Where to start

| Pages | Question | Result under the named estimates |
| --- | --- | --- |
| 1–5 | What is common to the experiments? | Overview, dependencies, common normalization and wave theorems |
| 6–38 | What does one prepared state predict? | Theorem A joins the complex graviton covariance, driven curvature and the four-wave tree. Theorem B changes the weight for the fourth derivative. Section 13.1 gives a separate sufficient condition for every subdivision of a late band. |
| 39–43 | Can two probes become entangled? | Theorem C gives a limiting CHSH value above 2.55 and a separable spacelike control. Sections 14.2–14.3 treat conserved settings and resonant exchange. |
| 43–48 | Does the gravitational field contribute to mass? | Theorem D compares two binding coefficients with time-symmetric Einstein data for a prescribed elastic law. A free wave can shift the second correction. |
| 48–50 | Can an exterior probe distinguish equal-energy bodies? | A relative tidal response depends on stresses left undetermined by the binding coefficients. The argument continues on page 51. |
| 51–52 | Can the binding and radiation terms be read together? | Theorem E extracts their sum from seven settings of a controlled delay. |
| 53–60 | What remains open? | Scope table, position measurements, recovery bound and references |

The spectrum, probe controls and material law are supplied. Joint realization of the uniform geometric, propagation and signed estimates on a single explicit refining family remains open. The delay is externally imposed. No finite-coupling limit, dynamical vacuum selection or physical unitarity is inferred.

The [fixed companion archive](https://github.com/JanErikFoss/quantum-gravity/tree/8b876023da1bb8f3e48d2dd31a744594000890bb/papers/quantum-correlations-and-nonlinear-einstein-dynamics/supplement) contains 98 Julia entry points. The tests check finite calculations and do not certify the asymptotic hypotheses. The [incoming-state manuscript](https://github.com/JanErikFoss/quantum-gravity/tree/d73cda89f36a140a52d60a46bfb16cd2cf7079b0/papers/einstein-four-wave-scattering) is an earlier draft. The [fixed-mean preprint](https://www.alphaxiv.org/abs/2612.lorentzian-eprl-einstein-four-wave-interactionv2) remains separate.

## Rebuild the PDF

With Tectonic 0.15.0 available, run the following from this folder. The first run may download TeX resources.

~~~sh
cd supplement/latex
tectonic --outdir ../.. quantum-correlations-and-nonlinear-einstein-dynamics-from-lorentzian-eprl-spin-foams.tex
~~~

The author used GPT-6.3 extensively through OpenAI Codex in the research, checks and drafting. Independent specialist review is pending.
