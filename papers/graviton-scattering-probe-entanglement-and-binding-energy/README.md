# Graviton Scattering, Probe Entanglement and Binding Energy in Lorentzian EPRL Spin Foams

Jan Erik Sola Foss · 23 December 2026 · 122 pages · Draft for mathematical review

**[Read the manuscript](graviton-scattering-probe-entanglement-and-binding-energy-in-lorentzian-eprl-spin-foams.pdf)** · [Review guide](supplement/review.md) · [Reproduce the checks](supplement/README.md) · [LaTeX](supplement/latex/graviton-scattering-probe-entanglement-and-binding-energy-in-lorentzian-eprl-spin-foams.tex)

On the embedded calibrated family, the wave, Bell and binding experiments can use the same incoming state with an added Gaussian on vertex displacements alone. The early measurement and late reconstruction agree on the covariance and driven curvature. Only the late reconstruction uses the nonlinear field equation. The connected fourth derivative gives the Einstein contact term and all three exchanges for every permitted list of late cuts. On the uncut pair, the retarded response fixes a phase that can entangle two probes. A contrast quadratic in the exterior pulse distinguishes materials with the same binding corrections and the same linear contrasts for all admitted pulses.

## Reading guide

| Pages | Question | Main result |
| --- | --- | --- |
| 1–4 | What do the experiments share? | Normalized overlap, measurements, assumptions and wave theorems |
| 5–25 | How do waves interact? | Theorem A separates the driven curvature from the four-wave coefficient. Theorem B changes the cost and removes the strong displacement penalty. The general estimates and the calibrated proofs have different scopes. |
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
| 69–70 | What if the source is direct? | Proposition 18 gives the quadratic phase and the metric at the body. The cubic needs the next two steps. |
| 70–72 | Does the incoming grid change the boundary estimate? | Lemma 19 controls all grid coefficients together and bounds the field after displacement removal. |
| 72–74 | Can the cubic be recovered without the filter? | Proposition 20 gives the direct binding cubic on the uncut pair. |
| 74–77 | Where does the measured vacuum covariance enter? | Proposition 21 derives the early and late readings from the calibrated state and the value grid. |
| 78–80 | How large can the six regular pair responses be? | Proposition 22 tests the whole selected past and the bulk by reciprocity. |
| 81–82 | Which linear estimates suffice? | Proposition 23 transfers the linear tests on the fixed calibrated union. |
| 83–88 | Do the exterior contact and all three exchanges cancel together? | Proposition 24 treats the actual incident fields, the moving geometry and the additional packet and weak derivatives. |
| 88–89 | Why does the freely summed exit require special care? | Proposition 25 gives the weighted overlap test (Q.8) near the common exit. |
| 90–99 | Can wave errors at that exit change the limit? | Proposition 26 proves (Q.8), including the remote rim, and controls all permitted late cuts without averaging over their positions. |
| 100–103 | Could an extra free wave change the curvature reading? | Proposition 27 tests the response on both histories, including probes sensitive to freely propagating waves. |
| 104–106 | Can the strong penalty be removed everywhere? | Proposition 28 controls the incoming and detector regions together and retains all three wave measurements. |
| 107–112 | Must every spin carry the weak weight? | Proposition 29 allows a weight on displacements alone. Dropping the terminal part leaves an exact zero direction of the reference Hessian. |
| 113–115 | Can the source measurements use that same preparation? | Proposition 30 recovers the projected metric on each history and transfers the Bell, mass, exterior and delay comparisons to the uncut pair. |
| 116–117 | Can a collision be detected without using the nonlinear field equation in the reading? | Proposition 31 gives four electric components and a control for which the bare late test is identically zero. |
| 117–119 | What can an exterior pulse distinguish? | Propositions 32–33 characterize the harmonic moments seen at linear order and separate two otherwise indistinguishable bodies at quadratic order. |
| 119–121 | Which calibration data must be retained? | Proposition 34 protects a fixed list of responses and lowers a sufficient spin power to $J=P^{1800}$. The retained subspace still uses the reference calculation. |

The calibrated proof requires positive total past width, the full curvature grid, phase calibration and the specified geometry and sewing. Appendix S uses the covariance tests of Appendix O on the corrected pair of Appendices P and Q. Appendix T extends the exit argument of Appendix R through the detector regions. Appendix U uses the embedded mesh, small apertures and one positive displacement coefficient at each finite refinement. The covariance and driven response have different ranges near the low-frequency threshold. Appendix W allows the profile precision and phase to change outside finitely many directions selected for each experiment. For one quartet the retained phase can have rank at most 56. This gives no universal state for every packet.

Each experiment changes the sources on the common background. The vacuum spectrum, probe couplings, material law and clock are prescribed. The proof retains positive precision on displacements at every finite mesh, including the shared exit. It leaves dynamical vacuum selection, physical unitarity, preparation probability and a finite-coupling continuum limit open.

The [fixed companion archive](https://github.com/JanErikFoss/quantum-gravity/tree/8b876023da1bb8f3e48d2dd31a744594000890bb/papers/quantum-correlations-and-nonlinear-einstein-dynamics/supplement) contains 98 Julia entry points. Three more in [wave-controls.zip](supplement/wave-controls.zip) cover Appendices S–U. The [replay guide](supplement/README.md) includes the exact checks for Appendix V. The tests check finite calculations and do not certify the asymptotic hypotheses. The [incoming-state manuscript](https://github.com/JanErikFoss/quantum-gravity/tree/d73cda89f36a140a52d60a46bfb16cd2cf7079b0/papers/einstein-four-wave-scattering) is an earlier draft. The [fixed-mean preprint](https://www.alphaxiv.org/abs/2612.lorentzian-eprl-einstein-four-wave-interactionv2) remains separate.

## Rebuild the PDF

With Tectonic 0.15.0 available, run the following from this folder. The first run may download TeX resources.

~~~sh
cd supplement/latex
tectonic --outdir ../.. graviton-scattering-probe-entanglement-and-binding-energy-in-lorentzian-eprl-spin-foams.tex
~~~

The author used GPT-6.3 extensively through OpenAI Codex in the research, checks and drafting. Independent specialist review is pending.
