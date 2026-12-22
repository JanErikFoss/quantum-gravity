# Guide for mathematical review

The two theorem statements are on pages 1 and 2. Inputs 1–5 support the single return. Input 6 adds composition. Input 7 is used only in the position measurement. Proposition 10 needs additional moment bounds and a uniformly invertible code Gram. The Julia programs test finite identities and scale arithmetic. The uniform hypotheses still need independent review.

## Which results are reused?

Use the [fixed version of the preceding paper](https://github.com/JanErikFoss/quantum-gravity/blob/166b7b02532eb40ec60128d4dcc578f4d1fbc455/papers/einstein-four-wave-interaction/recovering-the-einstein-four-wave-interaction-in-lorentzian-eprl-spin-foams.pdf) for the references in the second column. The preceding paper gives a single-return calculation at a different weak cost with early and late readings on different histories.

| Present argument | Earlier mathematical reference | What must be checked here |
| --- | --- | --- |
| Geometry, density and measurement | Section 2 and Appendix A, especially Lemma 10 | Periodicity through the active past, compact source before differentiation, tilted reflection clearance and local ranks on the same mesh |
| Input 1 and Lemma 3 | Appendix B, three conditions preceding Proposition 12 | Actual phase, parity, rounding, analytic and tail estimates for both the incident marks and independent layer charges |
| Input 2 and equation (3.2) | Lemma 4 and the inverse estimates of Appendix A | Keep both copies of a common spin in the metric. Use the full motion kernel and the new section at each cost |
| Input 3 and the free-exit reduction | Section 8 and Appendices C–J | Incoming legs on both histories, late marks on the ket, and the force on the internal line. Check exterior transport with the motion projection retained |
| Inputs 4–5 and Sections 4–5 | No direct implication from the earlier fixed-mean theorem | Complete moving stars, clamped normal flux, the two transmitted polarizations, the mixed quadratic phase and the reset volume identity |
| Input 6 and Sections 6–8 | New composition argument | The exact contraction is distinct from control of the changed stationary comparison. Verify uniformity on the reassembled geometry with altered spin metrics |
| Input 7 and Theorem 9 | Additional measured histories | Check the real bra and ket continuations separately. Verify the patch residual including the clamped shear, the analytic comparison after the difference loss, and the bound on the inverse with sampled profile entries |
| Proposition 10 | Classical feedback after position measurement | Use the finite Gram when comparing feedback channels and the original outcome matrices when computing moments. The maximizing setting can vary with the mesh |

## Where an objection would matter

- If the signed comparison fails, the stationary calculation alone gives no claim on the real sum. Each product uses its own empty division.
- A first-order comparison of waves does not bound a regular cubic exchange. Check the inverse on pair sources and the error from the mixed transported vertex in Input 3.
- A bound on a unit incident profile does not suffice for the mixed phase. Check the two independent projections of the reciprocal before using its remote estimate. The bound of order `L^(-20)` in isolation is too weak.
- When moving the weak metric in Section 7, project out the complete motion before estimating the fit. Keep the strong fourth contact and both mark Hessians. Check that the auxiliary estimates hold for all the well-spaced placements, since a sparse subfamily can lie entirely in the exceptional set.
- Rank at a cut may be carried by scalar rim sectors. The interaction limit does not establish information transfer within a fixed rim sector, unitarity or physical vacuum selection.
- The interpolated limit is compatible with disturbance at every fixed positive strength. Check that the Gaussian noise is removed in the logarithm before comparing the stationary coefficients. The criterion for undisturbed response uses differences between separately normalized measurements.
- The feedback bound for separated waves vanishes as the mesh is refined. The separate order-one obstruction for an overlapping mode requires a nonzero free overlap and bounded second moments. It cannot be transferred to the separated quartet.

## Provenance of the argument

These identifiers locate the development history at research revision `91b71cd194603d97acecb0071407085a17dd46a9`. They are optional provenance. The proof uses the numbered inputs in the manuscript. The [finite controls](README.md) include their local dependencies.

| Sections | Research records | Scope |
| --- | --- | --- |
| 2–3 | R2196–R2198, R2211–R2212, R2270, R2321, R2385–R2389 | Prepared sum, incident normalization, signed comparison and regular lines |
| 4–5 | R2339, R2342, R2347–R2348, R2384, R2389–R2394, R2396–R2397, R2399–R2400 | Local force, direct and reflected tests, derivative trace, phase comparison and common line |
| 6–8 | R2407–R2411 | Release of strong rows, layer metrics, exact assembly, placement fraction and transmission through earlier cuts |
| 9 | R2414, R2421, R2433–R2437 | Real history columns, simultaneous measurement, shrinking patches, uniform polynomial approximation and the eleven-setting reconstruction |
| 9, final subsection | R2438–R2440 | Free overlap, terminal recovery and the lower bound after classical position recording for a nonzero separated interaction |

The draft takes the simpler absolute estimate at `b = c L^(-55)`. It does not need the optimized interval or the stronger current and secant estimates of R2395 and R2398. Their controls are included to test the boundaries of the argument. The treatment of R2438–R2439 is limited to the overlap test. The R2440 estimate uses its position-only argument and the single-step fidelity bound of Gregoratti and Werner, Proposition 4, cited in the paper. The full coherent control circuit and the construction of terminal decoders with access to the pointer momenta use different assumptions and measurements. Neither is needed for position reconstruction.
