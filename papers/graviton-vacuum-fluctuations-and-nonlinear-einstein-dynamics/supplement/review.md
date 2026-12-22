# Guide for mathematical review

Start with the measurement order on page 1, Theorems A and B on page 2 and the two simpler scattering theorems on page 3. Section 14 gives a scope table. The paper proves implications of named estimates. It leaves open whether one explicit refining family satisfies the joint hypotheses.

## Which implications can be checked independently?

| Conclusion | Required comparison | First place to look for failure |
| --- | --- | --- |
| Theorem A, equation (1.2) | Enlarged state, signed completion and Estimate A | Check the low tail with a constant independent of refinement, both frequency sheets and the full phase including cross terms. A bounded pin trace can still change the covariance by order one. |
| Proposition 4, local Einstein equation | Estimate B and relative comparison of the mixed third | Use the privately reduced cubic. Verify the projection of the forced motion, the hinge quadrature and the sign of the negative Hessian. Test the explicit counterpropagating polarizations in Section 6.1. |
| Theorem A, equation (1.3) | Estimates B and C and the relevant trace bounds in D | Check the norm for a unit combination of all grid profiles. Verify the through-zero Bianchi argument, the annular estimates and both quadratic terms in the late reconstruction. The local equation misses a free wave. |
| Theorem A, equation (1.4) | Enlarged state, Estimate D and the common hypotheses in Section 4.3 | Keep both ends of the regular internal line, the cubic and quartic derivatives of the raw packet and the strong contact. Confirm that the same placement works for all three derivatives. |
| Theorem B | Single-owner cost, the updated signed and regular comparisons, Estimate E | Check the normal curvature elimination, filtered incoming pivot, charged frequency support and orthogonality on the complete detector patches. A bound for a complementary pair need not control the square of one repeated label. |
| Proposition 5 | Theorem B with the extra conditions in Section 8.2 | At zero transverse coefficient a full-spin positive lower bound is false. Check localization at the fixed pins, the missing meridian, free-output rigidity and the regular inverse with profiles held fixed. |
| Theorems 1 and 2 | Inputs 1–5 for one return, plus Input 6 for the two-band result | At zero extra phase the original preparation has no added low-frequency grid or packet. These theorems do not predict vacuum fluctuations for that input. |
| Appendix A | Input 7 for Theorem 11 and the additional moment and Gram conditions for Proposition 12 | Check the real recorded histories before interpolation. The feedback lower bound vanishes with refinement. |

The uniform lift, propagation and localization estimates are analytical obligations. The programs in the [replay guide](README.md) check finite consequences, algebra, scale arithmetic and selected counterexamples. A successful replay cannot decide the joint estimates.

## What changes between the experiments?

Theorem A takes one normalization for each prescribed product, with one incoming state fixed before differentiating. The last layer reconstructs the two-point covariance and the mixed tidal reading. The electric detectors for the fourth derivative stay in the original laboratory. Only the covariance range requires the inverse test scale divided by the low-frequency threshold to diverge. The third derivative has an absolute error estimate through that threshold.

Theorem B changes where the spin cost is evaluated and removes the strong rows everywhere. Proposition 5 changes the weak Gaussian as well. The conclusions of both concern the separated fourth. The paper leaves open the joint covariance and tidal response after these changes, as well as selection of a physical width or vacuum, absolute normalization, finite coupling and unitarity.

## Which results are reused?

Use the [fixed version of the preceding paper](https://github.com/JanErikFoss/quantum-gravity/blob/166b7b02532eb40ec60128d4dcc578f4d1fbc455/papers/einstein-four-wave-interaction/recovering-the-einstein-four-wave-interaction-in-lorentzian-eprl-spin-foams.pdf) for the references in the second column. The preceding paper gives a single-return calculation at a different weak cost with early and late readings on different histories.

| Present argument | Earlier mathematical reference | What must be checked here |
| --- | --- | --- |
| Geometry, density and measurement | Section 2 and Appendix A, especially Lemma 10 | Periodicity through the active past, compact source before differentiation, tilted reflection clearance and local ranks on the same mesh |
| Input 1 and Lemma 3 | Appendix B, three conditions preceding Proposition 12 | Actual phase, parity, rounding, analytic and tail estimates for both the incident marks and independent layer charges |
| Input 2 and equation (3.2) | Lemma 4 and the inverse estimates of Appendix A | Keep both copies of a common spin in the metric. Use the full motion kernel and the new section at each cost |
| Input 3 and the free-exit reduction | Section 8 and Appendices C–J | Incoming legs on both histories, late marks on the ket, and the force on the internal line. Check exterior transport with the motion projection retained |
| Inputs 4–5 and Sections 9–10 | No direct implication from the earlier fixed-mean theorem | Complete moving stars, clamped normal flux, the two transmitted polarizations, the mixed quadratic phase and the reset volume identity |
| Input 6 and Sections 11–13 | New composition argument | The exact contraction is distinct from control of the changed stationary comparison. Verify uniformity on the reassembled geometry with altered spin metrics |
| Input 7 and Theorem 11 | Additional measured histories | Check the real bra and ket continuations separately. Verify the patch residual including the clamped shear, the analytic comparison after the difference loss, and the bound on the inverse with sampled profile entries |
| Proposition 12 | Classical feedback after position measurement | Use the finite Gram when comparing feedback channels and the original outcome matrices when computing moments. The maximizing setting can vary with the mesh |

## Where an objection would matter

- If the signed comparison fails, the stationary calculation alone gives no claim on the real sum. Each product uses its own empty division.
- A first-order comparison of waves does not bound a regular cubic exchange. Check the inverse on pair sources and the error from the mixed transported vertex in Input 3.
- A bound on a unit incident profile does not suffice for the mixed phase. Check the two independent projections of the reciprocal before using its remote estimate. The bound of order `L^(-20)` in isolation is too weak.
- When moving the weak metric in Section 12, project out the complete motion before estimating the fit. Keep the strong fourth contact and both mark Hessians. Check that the auxiliary estimates hold for all the well-spaced placements, since a sparse subfamily can lie entirely in the exceptional set.
- Rank at a cut may be carried by scalar rim sectors. The interaction limit does not establish information transfer within a fixed rim sector, unitarity or physical vacuum selection.
- The interpolated limit is compatible with disturbance at every fixed positive strength. Check that the Gaussian noise is removed in the logarithm before comparing the stationary coefficients. The criterion for undisturbed response uses differences between separately normalized measurements.
- The feedback bound for separated waves vanishes as the mesh is refined. The separate order-one obstruction for an overlapping mode requires a nonzero free overlap and bounded second moments. It cannot be transferred to the separated quartet.

## Provenance of the argument

The references below identify derivations in research revision `551814b22b85d5a6291a10305ec12b051562409c`. The manuscript and the finite replay are designed for readers without access to the research register. The numbered estimates in the PDF define the conditional inputs.

| Sections | Research records | Scope |
| --- | --- | --- |
| 2–3 | R2196–R2198, R2211–R2212, R2270, R2321, R2385–R2389 | Prepared sum, incident normalization, signed comparison and regular lines |
| 4 | R2457–R2462, R2507, R2510–R2514, R2520, R2529 | Complementary quadratures, value grid, additive weighting, projected spin list and packet update |
| 5 | R2454–R2455, R2462–R2469, R2530 | Two sheets, covariance, reconstruction and separate frequency ranges |
| 6 | R2447–R2453, R2458, R2461, R2466, R2468–R2469, R2528–R2530 | Weak second variation, forced solution, samples through zero and late nonlinear reading |
| 7 | R2531 | Same preparation for all three orders, six pair bounds, extra contacts and common cut lists |
| 8 | R2532–R2538 | Strong displacement release, detector separation, both cap estimates and the singular transverse endpoint. The argument uses the whole-ball alternative. Intermediate stronger placement results have their own assumptions. |
| 9–10 | R2339, R2342, R2347–R2348, R2384, R2389–R2394, R2396–R2397, R2399–R2400 | Local force, reflected tests, derivative trace, phase and common exit |
| 11–13 | R2407–R2411 | Independent costs, assembly, placement fractions and the intermediate state |
| Appendix A | R2414, R2421, R2433–R2440 | Recorded positions, limits of reconstruction and recovery after classical feedback |

The earlier [incoming-state draft at its original Git revision](https://github.com/JanErikFoss/quantum-gravity/tree/d73cda89f36a140a52d60a46bfb16cd2cf7079b0/papers/einstein-four-wave-scattering) remains available for comparison. The fixed-mean preprint is a separate paper.
