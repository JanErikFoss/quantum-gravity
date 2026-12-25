# Graviton Scattering, Bell Inequality Violation and Binding Energy from Lorentzian EPRL Spin Foams

Jan Erik Sola Foss · 25 December 2026 · Revision for review · [Earlier alphaXiv v1](https://www.alphaxiv.org/abs/2612.lorentzian-eprl-graviton-scattering-bell-bindingv1)

**[Main text](graviton-scattering-bell-inequality-violation-and-binding-energy-from-lorentzian-eprl-spin-foams-main.pdf)** · [Technical supplement](graviton-scattering-bell-inequality-violation-and-binding-energy-from-lorentzian-eprl-spin-foams-technical-supplement.pdf) · [Complete paper](graviton-scattering-bell-inequality-violation-and-binding-energy-from-lorentzian-eprl-spin-foams.pdf) · [Review guide](supplement/review.md) · [Reproduce the checks](supplement/README.md) · [LaTeX](supplement/latex/graviton-scattering-bell-inequality-violation-and-binding-energy-from-lorentzian-eprl-spin-foams.tex)

**The same family gives the Einstein four-wave tree, a Bell inequality violation and two binding corrections.** Theorem F shows how to measure the wave response with probe or mass sources active. The result assumes a prescribed incoming state, displacement weights and geometric, integration and sewing conditions.

The Bell test uses two initially independent probes. With causal contact, their normalized state reaches a CHSH value above 2.77 at T = 10d in the refinement limit. The four-box estimate on pp. 28–29 sharpens the bound in v1 for the same pulses. Lengthening the pulses afterward brings the value arbitrarily close to 2√2. The spacelike control preserves separability.

## Reading guide

**Start with the main text** (pp. 1–42 plus references). Page 2 separates the prescribed inputs, imported results and proofs. Page 3 compares the observables with earlier work. Page 41 checks that the source errors disappear even after the fourth derivative is rescaled.

The technical supplement begins with a proof guide on p. 43. Both reading copies keep the original page numbers and include the two bibliography pages (229–230). Save both in one folder for links between files. Browser viewers may block these jumps. The complete 230-page paper keeps all navigation inside one PDF.

The diagram on page 1 links to Theorems A–F. Page 4 states the three wave limits. Page 5 gives the simpler scattering result and a guide to the proofs. The table on page 42 compares the preparations. The full joint theorem and proof begin on page 194.

For a mathematical review, start with the common experiment and follow the dependencies below. The paper uses the mesh construction, reconstruction estimates and signed integration arguments of the [fixed-mean paper, exact revision](https://github.com/JanErikFoss/quantum-gravity/blob/166b7b02532eb40ec60128d4dcc578f4d1fbc455/papers/einstein-four-wave-interaction/recovering-the-einstein-four-wave-interaction-in-lorentzian-eprl-spin-foams.pdf).

| Question | Main text | Where to check the argument |
| --- | --- | --- |
| What is fixed before a measurement? | pp. 1–8 | Read Proposition 30 on p. 127 and Proposition 35 on p. 136 together. The uncut product in X.4 fixes the spin aperture and ownership across settings. |
| Where does the Einstein interaction enter? | Theorems A–B, p. 4 and §§2–8 | Appendix G identifies the local vertices. O–T treat the wave comparisons, the three exchanges and the free exit. U checks which displacement weights suffice. |
| Can the same amplitude entangle probes and measure energy? | Theorems C–E, §§9–12 | J–N and V connect the retarded metric to matter. AC–AD give the energy comparison and the elastic evolution under their respective hypotheses. |
| Can the wave and source tests be performed together? | §1 and §13 | Theorem F, pp. 194–202. Check the logarithm at fixed source settings before taking a trace or averaging. |
| Which conclusions depend on preparation? | §13 | Y–Z test vacuum selection. AA–AB and AI compare different exit weights. AF tests incoming phases. |

**The open comparison.** Removing the terminal displacement weight can make the outgoing states asymptotically orthogonal. Some probe signals survive under additional estimates. Recovering a calibrated interaction then requires a separate argument. The ordinary connected fourth after removal has no established Einstein limit.

<details>
<summary>Detailed page index and scope of each extension</summary>

| Pages | Question | Main result |
| --- | --- | --- |
| 1–5 | What do the experiments share? | One normalized overlap, the three wave limits and the simpler scattering experiment |
| 6–26 | How do waves interact? | Theorem A separates the driven curvature from the four-wave coefficient. Theorem B changes the cost and removes the strong displacement penalty. The general estimates and the calibrated proofs have different scopes. |
| 27–32 | Can the field entangle two probes? | Theorem C distinguishes the entangling pulses from the spacelike control. Page 29 gives the leading coefficient of the gap to 2√2 at fixed CHSH settings. Page 83 treats the full probe channel. |
| 32–37 | What contributes to mass? | Theorem D matches the sharp lower bound through second order on a class of time-symmetric data. Equation (10.9) separates elastic strain and free radiation. |
| 37–39 | What can an exterior probe distinguish? | Two bodies can agree in binding energy at the tested orders and still differ in tidal response. |
| 39–41 | Can we measure binding and radiation together? | Theorem E gives two seven-setting measurements. Separate exposures avoid an assumption about the mixed cubic. |
| 42 | What remains open? | Theorem-by-theorem comparison of the preparations and the open question about removing the terminal weight |
| 43 | Where are the technical proofs? | Appendix guide and checks on the nonlinear response and source experiments. |
| 44–57 | How do the boundary and composition arguments work? | Appendices A–E give the separate scattering proofs. Page 55 proves inverse-distance decay for the displacements from the exit or a cut, including at clamped corners. Page 57 gives the hypotheses for the separate regional experiment. |
| 58 | Can the complex fourth be measured before taking a limit? | Two tags and two three-level probes recover it exactly given coherent control of the two late readings. The reference probability tends to one quarter on the positive-width family. The required precision can be severe. |
| 59–64 | What can real pointer positions reveal? | Ten strengths suffice under Input 7. Appendix F bounds the optimal recovery error within a factor of two from the full position and tag data, assuming access to the purified output. |
| 64–65 | Why do the local vertices agree with Einstein gravity? | Proposition 13 derives the coefficients from the linearized hinge identity and changes of flat coordinates. |
| 65–66 | Which scattering angles give a signal? | Appendix G.1 gives a nonzero polarization at every separated angle. The response is generically nonzero on open packet supports that admit a conserving quartet. |
| 66–69 | When do finite phases survive the signed spin sum? | Lemma 14 separates the raw, pin and profile estimates and bounds the effect of compact sources. |
| 69–71 | Which packets admit the signed comparison? | Proposition 15 restores all past spin steps under positive total width and a weak weight on every spin. |
| 71–73 | How does the phase follow from covariance? | Proposition 16 uses the difference of the open angles at the shared exit. |
| 73–74 | How is the filtered mass response derived? | Proposition 17 gives the compact inverse and geometric cubic independently of radiation. |
| 75–76 | What if the source is direct? | Proposition 18 gives the quadratic phase and the metric at the body. The cubic needs the next two steps. |
| 76–78 | Does the incoming grid change the boundary estimate? | Lemma 19 controls all grid coefficients together and bounds the field after displacement removal. |
| 78–80 | Can the cubic be recovered without the filter? | Proposition 20 gives the direct binding cubic on the uncut pair. |
| 80–83 | Where does the measured vacuum covariance enter? | Proposition 21 derives the early and late readings from the calibrated state and the value grid. Page 83 gives the exact worst-case error of the two-probe operation. |
| 84–86 | How large can the six regular pair responses be? | Proposition 22 tests the whole selected past and the bulk by reciprocity. |
| 87–88 | Which linear estimates suffice? | Proposition 23 transfers the linear tests on the fixed calibrated union. Page 88 tracks the change of spin coordinates in the pair force. |
| 89–94 | Do the exterior contact and all three exchanges cancel together? | Proposition 24 treats the actual incident fields, the moving geometry and the additional packet and weak derivatives. |
| 94–95 | Why does the freely summed exit require special care? | Proposition 25 gives the weighted overlap test (Q.8) near the common exit. |
| 96–105 | Can wave errors at that exit change the limit? | Proposition 26 proves (Q.8), including the remote rim, and controls all permitted late cuts without averaging over their positions. Pages 104–105 derive the local force identity for Proposition 25. |
| 105–107 | What happens at the grid scale? | Appendix R.7 bounds the centered vector difference. R.8 gives the full covariance and the coefficient of cubic variance growth. |
| 108–109 | Can we recover the prescribed covariance at the grid scale? | R.9 gives the finite matrix, checks the signed expansion and locates the new transition. |
| 110 | What does vacuum recovery require? | R.10 proves the threshold for real precision and gives a construction using Ricci components. |
| 111 | When is a phase necessary? | R.11 gives the sharp tradeoff between the real and imaginary parts of the grid precision with the wave lists held fixed. |
| 112 | What if the grid and wave coefficients are correlated? | R.12 gives a real Gaussian that cancels the extra radiation on the wave plateau. |
| 113–116 | Could an extra free wave change the curvature reading? | Proposition 27 tests the response on both histories, including probes sensitive to freely propagating waves. |
| 117–119 | Can the strong penalty be removed everywhere? | Proposition 28 controls the incoming and detector regions together and retains all three wave measurements. |
| 120–125 | Must every spin carry the weak weight? | Proposition 29 allows a weight on displacements alone. Dropping the terminal part leaves an exact zero direction of the reference Hessian. |
| 126 | Must every displacement mode have the same weight? | Appendix U.4 allows a dense positive matrix on the terminal modes and a different stiffness in the interior. The detector patches still require local periodic rows. The three wave limits, source comparisons and Gaussian experiment of Theorem F persist. |
| 127–129 | Can the source measurements use that same preparation? | Proposition 30 recovers the projected metric on each history and transfers the Bell, mass, exterior and delay comparisons to the uncut pair. |
| 130–132 | Can a collision be detected without using the nonlinear field equation in the reading? | Proposition 31 gives four electric components and a control for which the bare late test is identically zero. Dilations remove local derivative terms up to any fixed order. |
| 132–133 | What can an exterior pulse distinguish? | Propositions 32–33 characterize the harmonic moments seen at linear order and separate two otherwise indistinguishable bodies at quadratic order. |
| 134–135 | Which changes of width and phase preserve a finite list of measurements? | Proposition 34 identifies the directions to protect and lowers a sufficient spin power to $J=P^{1800}$. |
| 136–138 | Can we prepare the state before selecting the measurements? | Proposition 35 removes the entire extra quadratic phase, including the cross terms with the low frequencies. |
| 138–140 | Do interior motions require a Gaussian? | Proposition 36 allows a flat window. Its extension bounds correlations between the two detector regions. Matching the covariance preserves the stationary four-wave coefficient. |
| 141 | Can the two histories move together without a quadratic cost? | Section X.5 pools counts over a shared random centre before normalization. This preserves the limits and can give zero quadratic cost for common motions. The difference stays confined. |
| 142 | Can each history use a fixed window instead? | Section X.6 proves exponentially close normalized outgoing vectors with compact support in the terminal displacements. A central ball carries constant weight. |
| 143–145 | Can stationary noise survive a short delay? | Proposition 37 shows that excess radiation in a fixed-band Gaussian family forces the normalized overlap with a slightly delayed preparation to vanish. Page 145 gives two limits on the result. |
| 146–147 | What changes for a coherent sum? | Proposition 38 requires visibility approaching one in an ordered limit. Equation (Y.9) gives an equivalent test at zero delay for a single Gaussian. |
| 148–150 | What does a lower bound on the wave energy imply? | Proposition 39 bounds the chance of observing many quanta. When the excess is invariant under one nonzero time shift, this forces the vacuum law on the band. |
| 150–152 | What must a clock demonstrate? | Proposition 40 gives a short time interval test. Equations (Z.8) and (Z.9) bound the required linear drive and give a bounded occupation measurement. |
| 152–154 | Can a material clock supply this evolution? | Section Z.6 shows how four overlaps distinguish a change of material phase from a translation of the waves, even for pulses spread over many copies. |
| 155–159 | Can one exit spin detect removal of the terminal weight? | Yes. Under the cap rank bound, the spin on a triangle with three free vertices stays near its reference value with probability tending to one in the weighted count and to zero after removal. Proposition 41 proves asymptotic orthogonality. It also bounds the chance of reproducing the weighted spin distribution by keeping selected records. |
| 159 | Can orthogonal sectors give the same measured responses? | Yes. On the prepared count, the integer part of a free exit spin can be even or odd with asymptotically equal probability. Conditioning on either outcome preserves the wave, probe and energy limits. |
| 160–161 | Could the two outputs give the same interaction? | Input 8 specifies additional moment estimates. Under those estimates a surviving pair contribution cannot be hidden by nearest rounding on a positive fraction of scales with fixed rim types. For a single scale, the end of AB.6 gives a sufficient test for divergence under the real transverse estimates. Its lower bound on the sum is open. |
| 162 | Can we leave every rim spin at its nearest integer? | AA.3 constructs rational mesh perturbations for which finitely many scales test all bounded rounding errors shared by each triangle type. The test includes both endpoints. Independent changes within a type can escape detection. |
| 162–163 | What if the rim errors vary independently? | Under Input 8 and the stronger wave estimates, two endpoint settings and one extra unit shift per face predict the ordinary fourth for every bounded admissible rounding choice. The quadratic correction vanishes in interaction units. A linear effect may remain. |
| 164–169 | Can we recover the reference interaction after removing the terminal weight? | Proposition 42 uses signed weights and pair and triple calibrations under Input 9. Proposition 43 covers local changes to the late detectors. For the original four labels, AB.2 isolates three covariances of linear forces. Under the joint periodic and frequency estimates, the ordinary fourth divided by the squared mesh length is bounded by $P^{-56/3}$ up to small power losses. The limit after multiplying by the spin scale remains open. |
| 170–172 | Does the calibration require derivatives of the empty density? | Appendix AB.3 gives a fit from empty spin moments through degree 560. Even a singular moment matrix is allowed under the uniform estimates (AB.3). The dimension and precision requirements can be large. |
| 173–174 | Which interaction does the calibrated count recover? | Appendix AB.4 identifies the interaction directly at zero terminal cost and corrects for the difference between fixing an exit reading and fixing an internal displacement. The direct fourth contact and the clamped exchange cancel from that correction. The triple slope can matter. A stationary example shows why the full measured law alone can still miss a cubic response. Under the joint estimates the corrected count gives the prepared Einstein interaction. |
| 175–179 | Can the calibration estimates hold across the aperture? | Appendix AB.5 derives the transport identities for the regular EPRL stars. Intrinsic lengths leave a relative boost at the exit. The shared spin equation removes it for nonzero γ. This step concerns stationary points. |
| 180–181 | How does the calibrated count reach the real spin sum? | Appendix AB.6 gives sufficient geometric and analytic conditions. The clamped weights remain. The same estimates on the original marks imply Input 8. |
| 182–184 | Can the calibration come from the same exit data? | Under the joint estimates, Proposition 44 fits the pair and triple functions and their derivatives at one spin scale. The correction needs central phase data through cubic order. Only the final readout uses all four marks. The error bounds allow an indefinite measured moment matrix. With coherent control, the sampling bound is polynomial but prohibitive and excludes preparation costs. Reference leakage can imitate the signal while preserving all lower fits. A sign reversal removes it if the same channel repeats. |
| 185 | Must every scale and rim be measured with all four marks? | Under the shared estimates, AB.8 uses empty and two-wave data to test the covariance sum at two scales. General differences also use triples at the reference. A single raw fourth there fixes the remaining common term. |
| 186 | How much can low moments tell us? | AB.8 gives a one-rim test using only linear pair and quadratic empty moments of the measured exit coordinates. With the extra signed estimates, a weighted comparison through degrees 399 and 798 isolates the covariance term at interaction precision. The sign and the remaining correction are open. |
| 187 | Can one calculate the ordinary fourth with the waves off? | AB.9 uses the empty exit law at one scale and the model derivatives through quartic order across the flat family. Correcting for the observed exit fluctuations is essential. This gives no independent measurement of the quartic interaction. |
| 188 | How much can we test without a quartic model? | With derivatives through cubic order on the moving family, a single empty distribution determines the linear and quadratic effects of rounding. The two endpoint laws determine all changes of the ordinary fourth. With the bound on page 163 this tests sensitivity to independent rounding of each face. A common offset remains unknown. |
| 189–190 | Can a change of detector hide a rounding effect? | All scale and rounding differences survive bounded local changes that preserve the value and first derivative on every nearby flat fit, up to a vanishing error. The proof bounds how much a detector’s Gaussian mean moves. An absolute offset can still matter. |
| 191 | Which cubic phase data matter for these comparisons? | For the coherent cells it suffices to vary their full Hessians along local geometries. The error from the other cubic components vanishes in both tests. The Hessian at a single geometry cannot supply that variation. |
| 192 | When does the binding comparison attain equality? | Appendix AC proves the energy formula and constructs exact data with matter and a wave. Concentrating a wave can preserve its energy even if its weak limit is zero. |
| 193 | Must the body relax instantly? | Appendix AD obtains the same binding and delay limits for a prescribed elastic motion from rest, with free translation and rotation. Both exposures use the same gradual switching. |
| 194–195 | What happens when the source is active during the wave measurement? | Theorem F keeps the individual control entries separate. The proof uses a joint Gaussian shift only after completing the real integral. It gives no general independence of mixed responses. |
| 196 | Can we measure all three wave orders and then discard the register? | Extra levels on one probe encode the curvature tests alongside the quartet. The same control matrix gives each required moment. Tracing out all wave outcomes preserves the source overlaps to binding precision. |
| 197 | Can the complex response be measured with fixed real phases? | Coherent control of 81 settings gives the scaled limit. With only the late phases active, the paper also predicts the magnitude and relative phase of the overlaps at a fixed source. |
| 198 | Can the fixed phase settings be discarded? | Pairing 161 settings with a calibration at fractional source strengths preserves the source ratios to binding precision. The calibration factors cancel from the fourth. |
| 199 | Must all settings interfere with one another? | Two arms suffice in each of 108 comparisons. The same readings bound uncertainty in the quadrature calibration. A shared random disturbance can shift the scaled interaction while agreeing with a harmless channel on all smaller tests. |
| 200 | Can one control matrix give the covariance, driven curvature and scattering together? | AE.4 uses 81 + n settings per source for one quartet and n real curvature readings. The source ratios use the all-off block. |
| 201 | Can the wave register be discarded without a calibration run? | Three independent returns sharing a wave label suffice. Two control arms give the source ratios at binding precision. A rescaled probe block in the first arm retains the Bell signal. |
| 202 | What if the copies share a disturbance? | Four returns cancel a common linear phase and a shared Weyl action in the specified order. Binding and delay survive without recovering the linear source phase. Three sign patterns recover the covariance under a rank condition on residual Gaussian phase noise. A third independent noise component can imitate extra variance. |
| 203–204 | Could the preparation itself supply the interaction? | Theorem G gives an explicit phase that can cancel the Einstein response across four separated patches. Two returns with the late detectors off isolate a change relative to a trusted reference. All four calibration marks can be placed on the ket. |
| 205 | Can a local change of phase do this? | A summable quartic term must reach all four ray regions to affect the limit. This first bound assumes the phase starts at fourth order. |
| 206–207 | Could a cubic phase act through an intermediate wave? | The exchange terms also vanish in the limit when no triple meets two distinct ray regions and the quartic restriction still holds. The first two derivatives must vanish. |
| 208 | Can we dispense with a clean reference? | Proposition 47 gives two ways to cancel an unknown phase if we can mix the coefficients after the error. A phase tied to the resulting packet survives. |
| 209–210 | How much coupling can hide the signal? | Two repeated triangle areas suffice to build the cancelling phase on suitable patches. At the critical size it can cancel one quartet. The spatial average recovers the response with refinement first, even with additional cubic exchanges under the sufficient bound on page 209. |
| 211 | Can an intermediate wave spoil this test? | Proposition 48 controls all three exchanges using the forces at the two ends. The individual test needs only the three products of complementary pair strengths to vanish along with the normalized quartic bound. |
| 212–213 | What if the incoming phase changes the propagator itself? | Proposition 49 reconstructs the nominal fourth using additional marked derivatives. A known quadratic change requires one setting. For an unknown one the proof uses two strengths and extra spin and profile covariances. |
| 214 | What if higher orders are unknown too? | Proposition 50 removes the linear and quadratic dependence on phase strength. The measured thirds fix the required contraction even if the boundary covariance is singular. |
| 215 | How can the signed derivatives be read? | Three coherent arms per comparison suffice with real controls and uniform entry errors smaller in order than the scattering signal. An error involving every switch can imitate that signal at the threshold. |
| 216 | What if the phase strength is fixed? | Proposition 51 uses independent offsets of the extra phase arguments. The number of comparisons can be fixed if nominal responses through cubic order are supplied. |
| 119, 213 | How do spin phases rule out competing geometries? | Appendix AG fixes the order of rotations at a past or interior edge and separates the two geometric tests in Section U.2. |
| 218–219 | Can we make a cut at every level? | Appendix AH checks the two intervals on one mesh. Proposition 52 proves stability of both two-point contractions and the probe limit under regional projection. |
| 220–223 | Why does the Einstein response persist? | The strain estimate in AH.3 applies even to a single layer. AH.4–AH.6 transfer the projected forces to the two wave signs and bound the three exchanges. |
| 224 | Can the incoming state supply both tests? | AH.7 shows which waves the finite translations can reproduce and why the reflected waves require two independent tests through the paired exit. |
| 225–226 | Can the probes agree when the output states become orthogonal? | Proposition 53 gives the same limiting overlaps and Bell signal on both states for pulses coupled to nonlinear boost deficits. Each count uses its own empty norm. The original linear detector agrees at first order only. |
| 227–228 | Can the same pulse be applied later? | Proposition 54 compares the outgoing states at finite strength, with and without the terminal weight. The rays agree asymptotically even at the infrared transition. A phase can survive in a coherent comparison, including for a pulse with zero radiation. |
| 229–230 | Which sources are used? | References for both parts. |

</details>

## Reproducibility

From the supplement directory run `python replay.py` with Julia 1.12.3 on the executable path. For the Bell bound alone use `python replay.py --only inline33`. The full run counts 101,915 assertions including repeats. The finite checks do not certify the analytic limits.

The [fixed supplement](https://github.com/JanErikFoss/quantum-gravity/tree/c439323dc06de470b5b8bdabc815d3b9ef74a567/papers/graviton-scattering-probe-entanglement-and-binding-energy/supplement) includes the original archive with 98 Julia entry points. Three more in [wave-controls.zip](supplement/wave-controls.zip) cover Appendices S–U.3. The [matrix tests](supplement/README.md#a-short-detector-on-a-narrow-cone-strip) check the cancellation in U.4. The [replay guide](supplement/README.md) covers the remaining checks, including [signed calibration](supplement/calibration_checks.jl), the [empty and marked fits](supplement/empty_spin_fit.jl) and the [change of constraint](supplement/slice_transfer.jl) for Appendix AB. The [readout checks](supplement/response_checks.jl) cover both measurement protocols in Appendix F, the two terminal preparations in Appendix X.5–X.6 and the single-spin and residue tests in Appendix AA.1. The tests check finite calculations and do not certify the asymptotic hypotheses. The [incoming-state manuscript](https://github.com/JanErikFoss/quantum-gravity/tree/d73cda89f36a140a52d60a46bfb16cd2cf7079b0/papers/einstein-four-wave-scattering) is an earlier draft. The [fixed-mean preprint](https://www.alphaxiv.org/abs/2612.lorentzian-eprl-einstein-four-wave-interactionv2) remains separate.

## Rebuild the PDF

With Tectonic 0.15.0 available, run the following from this folder. The first run may download TeX resources.

~~~sh
cd supplement/latex
tectonic --outdir ../.. graviton-scattering-bell-inequality-violation-and-binding-energy-from-lorentzian-eprl-spin-foams.tex
~~~

The complete PDF is the source of both reading copies. From the same LaTeX directory, with PyMuPDF installed (tested with 2.2), run

~~~sh
python reading_copies.py ../../graviton-scattering-bell-inequality-violation-and-binding-energy-from-lorentzian-eprl-spin-foams.pdf
~~~

The author used GPT-6.3 extensively through OpenAI Codex in the research, checks and drafting. Independent specialist review is pending.
