# Guide for mathematical review

The two theorem statements are on pages 1 and 2. Six numbered inputs distinguish model-specific requirements from deductions. This is a conditional first draft. A successful Julia replay establishes none of the uniform hypotheses.

## Which results are reused?

Use the [fixed version of the preceding paper](https://github.com/JanErikFoss/quantum-gravity/blob/166b7b02532eb40ec60128d4dcc578f4d1fbc455/papers/einstein-four-wave-interaction/recovering-the-einstein-four-wave-interaction-in-lorentzian-eprl-spin-foams.pdf) for the references in the second column. The source in that paper gives a single-return calculation at a different weak cost with early and late readings on different histories.

| Present argument | Earlier mathematical reference | What must be checked here |
| --- | --- | --- |
| Geometry, density and measurement | Section 2 and Appendix A, especially Lemma 10 | Periodicity through the active past, compact source before differentiation, tilted reflection clearance and local ranks on the same mesh |
| Input 1 and Lemma 3 | Appendix B, three conditions preceding Proposition 12 | Actual phase, parity, rounding, analytic and tail estimates for both the incident marks and independent layer charges |
| Input 2 and equation (3.2) | Lemma 4 and the inverse estimates of Appendix A | Keep both copies of a common spin in the metric. Use the full motion kernel and the new section at each cost |
| Input 3 and equation (3.6) | Section 8 and Appendices C–J | Incoming legs on both histories, late marks on the ket, and the force on the internal line. Check exterior transport with the motion projection retained |
| Inputs 4–5 and Sections 4–5 | No direct implication from the earlier fixed-mean theorem | Complete moving stars, clamped normal flux, the two transmitted polarizations, the mixed quadratic phase and the reset volume identity |
| Input 6 and Sections 6–8 | New composition argument | The exact contraction is distinct from control of the changed stationary comparison. Verify uniformity on the reassembled geometry with altered spin metrics |

## Where an objection would matter

- If the signed comparison fails, the stationary calculation alone gives no claim on the real sum. Each product uses its own empty division.
- A first-order comparison of waves does not bound a regular cubic exchange. Check the inverse on pair sources and the error from the mixed transported vertex in Input 3.
- A bound on a unit incident profile does not suffice for the mixed phase. Check the two independent projections of the reciprocal before using its remote estimate. The bound of order `L^(-20)` in isolation is too weak.
- When moving the weak metric in Section 7, project out the complete motion before estimating the fit. Keep the strong fourth contact and both mark Hessians. Check that the auxiliary estimates hold for all the well-spaced placements, since a sparse subfamily can lie entirely in the exceptional set.
- Rank at a cut may be carried by scalar rim sectors. The interaction limit does not establish information transfer within a fixed rim sector, unitarity or physical vacuum selection.

## Provenance of the argument

These identifiers locate the development history at research revision `3a8d97d933ad2f5b7f9b705d886c6f9f791edd86`. They are optional provenance. The proof uses the numbered inputs in the manuscript. The [finite controls](README.md) include their local dependencies.

| Sections | Research records | Scope |
| --- | --- | --- |
| 2–3 | R2196–R2198, R2211–R2212, R2270, R2321, R2385–R2389 | Prepared sum, incident normalization, signed comparison and regular lines |
| 4–5 | R2339, R2342, R2347–R2348, R2384, R2389–R2394, R2396–R2397, R2399–R2400 | Local force, direct and reflected tests, derivative trace, phase comparison and common line |
| 6–8 | R2407–R2411 | Release of strong rows, layer metrics, exact assembly, placement fraction and transmission through earlier cuts |

The draft takes the simpler absolute estimate at `b = c L^(-55)`. It does not need the optimized interval or the stronger current and secant estimates of R2395 and R2398. Their controls are included to test the boundaries of the argument. Later finite probe and detector work addresses an additional measurement question and is outside the claims here.
