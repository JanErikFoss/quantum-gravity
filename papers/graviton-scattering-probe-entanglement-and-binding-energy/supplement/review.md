# Guide for mathematical review

Page 1 defines the shared normalization. Page 2 compares the three measurements. Theorems A and B appear on page 3, C on page 27, D on page 32 and E on page 38. The scope table on page 40 lists the preparation for each result. Proposition 29 gives the three wave comparisons. Proposition 30 transfers the Bell, binding, exterior and delay measurements to the same preparation on the uncut pair. The source settings differ. For the distinction between a raw collision signal and reconstruction, start with Proposition 31 on pages 116–118. Propositions 32–33 identify what the two exterior reversals measure. Proposition 34 states the finite-list result and the reduced spin power. For a preparation fixed before choosing the tests, start with Propositions 35–36 on pages 122–126. Propositions 37–38 on pages 127–131 test changes of the incoming spectrum at fixed laboratory frequencies. Propositions 39–40 on pages 133–135 give a second criterion using a lower energy bound on the observed wave algebra. The two counterexamples on clock sampling and energy spread, and the example of unobserved preparation changes, are on page 135. For the dependence on the terminal weight, check Proposition 41 before considering the additional hypothesis in Input 8.

## Why the two delay protocols have different hypotheses

On pages 38–39, take the weighted sum of each monomial in the ket mass, bra mass and common wave strengths. Both lists kill the unknown Gaussian mass–wave phase exactly at finite mesh. For the separate exposures the two mixed mass cubics vanish at every setting. For the matched exposures their weights survive intact. Check both the geometric and the material parts of (H.1) on the two histories in Propositions 17 and 20. Estimate G by itself tests just one history.

Positivity alone cannot fill this gap. Take normalized coherent states with labels α(u) = d u ± i d³ u² for real u and d > 0. Their log overlap for ket u and bra v is

~~~text
−d²(u−v)²/2 − d⁶(u²−v²)²/2 ± i d⁴ uv(u−v).
~~~

The two signs agree identically against an empty arm. For u = 2x and v = y the matched statistic retains ±2i after division by 720 d⁴, in the small-d limit. The separate statistic gives zero. This tests the inference from one-history data and positivity alone. It makes no claim about the microscopic Hessian. See the last test set in [response_checks.jl](response_checks.jl).

## Which assumptions can now be derived?

For scattering start on pages 78–99. Lemma 19 and Propositions 22–23 give the six regular pair bounds (7.1). Proposition 24 combines the contact and exchanges on those waves. Proposition 25 isolates the exit test (Q.8). Proposition 26 proves it and bounds the contribution of displacements for every allowed list of late cuts. For the shortest path to the covariance read Proposition 15, the common exit test in Appendix J, the grid bounds in Lemma 19 and then Proposition 21. For direct binding follow Propositions 18 and 20 with Lemma 19. These proofs use fully weighted spin lists.

For the driven curvature, read Proposition 27 on pages 100–103 after Appendices O and Q. Proposition 28 on pages 104–106 removes the strong rows. Proposition 29 on pages 107–112 treats the singular transverse weight. The same empty integral is used for all three wave derivatives at each choice of weight. No ratio of different empty integrals is estimated.

| Proof | Dependency | Independent check |
| --- | --- | --- |
| I, Proposition 15 | The earlier paper’s Lemmas 10–11 and Proposition 12 on the stated palette | Restore only the hard radius, keep the extra Gaussian and test every past integer step. Check the difference cost exponent −281. The omitted exponent 41/2 beats 20 but falls short of 21. Restore the edge after comparison with the empty integral. Try a zero total width as a failure test. |
| J, Proposition 16 | Early part of (1.2) on this same product, including the fixed derivative tests | Verify the degree-eleven correction on the test, with replacement error of order L^(−13/5) up to logs. In (J.1) add the two exit spin rows before taking bounds. Close the loss estimate on the real diagonal before using it off the diagonal. |
| K, Proposition 17 | The corrected period metric, matched private elimination and Proposition 13, with the filter kept at finite mesh | Multiply (K.1) by the Schur matrix. Check the four determinant factors and three adjugate factors of the weak charge. Keep the hard correction, the projection in the contact and all three factors of −i in the cubic. Substitution of the limiting filter before inversion would invalidate the error estimate. |
| L, Proposition 18 | Uncut product, compact Einstein potential and the full spin metric | Keep the weak work when taking imaginary parts in (L.3). Check the factor V₀ in both Gram formulas and approximate off the light cone before using the loss to obtain (L.4). Test the inference to a cubic on a concentrated sequence. |
| M, Lemma 19 | Full curvature grid, calibrated profiles, paired motions and slope conditions of the preceding paper | Bound the spatial Gram rows after rescaling the grid. Keep one derivative on the weak test before taking a trace. Confirm the uniformity in grid size and the treatment of the two open angles. |
| N, Proposition 20 | Uncut pair with a macroscopic periodic buffer, the corrected spin metric and both straight histories | Test the fourth-order cancellation in (N.1) against the actual integrated metric. Check the mixed terms with one compact and one motion slot before applying (N.2) to the three remaining fields. A small global two-norm alone would allow concentration. |
| O, Proposition 21 | Full calibrated vacuum, both quadratures, all curvature components and the signed comparison | Derive the time-zero reduction in (O.2) from Bianchi, including the Ricci terms. Check the minus-history sign in (O.4), the grid bound with no logarithmic loss and the order of diagonal absorption in (O.3). Use only the sheet algebra of Section 5 here. |
| P, Proposition 22 | Six separated pairs and the two linear tables | Test (P.2) with an arbitrary complex vector on the entire past list. Confirm the transpose projection and the exclusion of the fixed past source from the bulk load. Recompute (P.3) with both lift derivatives and (P.4) with local four-norms. |
| P.1, Proposition 23 | Calibrated unsqueezed union with the same geometry, stencils and period as the first paper | Check the ket and bra signs before the pin update. At the lower transition use the clamped probe. Verify the extra grid terms on the unit ball, then include the weak force inside the periodic operator at high frequencies. |
| Q.1–Q.5, Proposition 24 | Fixed union of Proposition 23, unchanged metric, bounded local owner chains and paired exit | Recompute the projected charge off the past layer and the two ordered volume tests. Differentiate (Q.5) on a moving star before eliminating the vertical variables. Retain the projection correction in replacing the transport by the inverse. Use all three edge owners in (Q.6). |
| Q.6, Proposition 25 | Signed band separation, full harmonic buffer, depth and distance bounds, star identity and unchanged metric | Check the clamped estimate and the low frequencies of the harmonic velocity on the actual waves. Average the actual fit masses over the internal cuts only. Follow (Q.8) into Appendix R. |
| R.1–R.3, Proposition 26 | Same periodic parent through the active planes, matched rows on both histories, two independent rim normals | Check zero reciprocal work on matched variations. Recover the full mean curvature over a period before estimating the remote cells. Keep the terminal source when moving a difference off the incident field. |
| R.4–R.5 | Fixed-data normal equation, both quadratures, common exit and conjugate transmission | Check strict flux on the admissible normal data in (R.7). Verify that (R.8) and the constraints remove the longitudinal contribution. Use both reflected tests and check where the argument fails with equal history signs. |
| R.6 | Fixed entrance, detector buffer, late levels and retained strong rows | Verify the collar bound (R.1) on each leg. Test (R.2) on the full energy unit ball, including both omitted patches. The scaled exchange must decay like L^(−1) up to arbitrarily small power losses. |
| S, Proposition 27 | Corrected pair, both incident labels, both histories, complete grid and test margins | Test an added homogeneous wave on both sheets. Check the projection term, entrance work including the bottom ball and the two quadratic contributions at reconstruction. The error through the threshold is absolute. |
| T, Proposition 28 | Single-owner weak cost, cropped marks and no strong rows | Check the filtered entrance gain, signed bands after the detector cutoff and translation in the triangle sum. The clamped exchange bound is now of order L^(−1/2) up to power losses. |
| U.1–U.2, Proposition 29 | Embedded perturbed geometry, sufficiently small fixed apertures, positive total width | Audit the frame induction at large boosts. Restore all past steps before localization. Check the P^(−18) difference factor without using an inverse transverse precision. |
| U.3, Proposition 29 | Full terminal minima, same cost across the cuts and harmonic buffers | Opposite terminal traces cancel on paired motions. Check the traction separately on each history and the lift on resolved bands. Remove the terminal cost to see the reference kernel. |
| U.3, final extension | Allow displacement precision between c L^(−55−δ) and C L^(−55), with fixed 0 ≤ δ < 1/2 | Check raw inversion and localization before dividing by the changed precision. The common and clamped exchanges have upper powers −1+δ and −1/2+δ with arbitrarily small positive losses. No endpoint at δ=1/2 follows. |
| V.1, Proposition 30 | Same packet, straight central charts, fixed source germs and no strong rows | Check the radial identity against a conserved current, the profile margin with all pins restored and the bound on finite real phases at zero transverse precision. |
| V.2 | Matched retarded field, free exit and periodic interior | Test the difference against an arbitrary spin load projected by the transpose. Verify that the sum of the terminal equations controls the difference of open angles. Recover the Euclidean transverse representative before applying the material law. |
| V.3 | Both mass columns, unchanged reference filter and ordered window limits | Use the full weight only for the auxiliary column. Check the metric four-norm of the remainder and the cubic terms containing displacements. The new filtered column can have long tails. |
| W.1, Proposition 31 | Fixed compact tests, open freedom in packet data for nonvanishing | Remove both readout corrections. Check that the bare late test is zero for a compact wave-operator test. Compute the determinant in (W.1) independently from the mixed Christoffels. |
| W.1, dilations | Fixed constant coefficients, a finite total derivative order and open packet margins | Divide by the fourth power of the dilation before interpolation. Check that only the undifferentiated ambiguity uses rotation equivariance. The estimate need not hold uniformly in the order. |
| W.2, Proposition 32 | External compact pulse and unchanged mass and equilibrium displacement | Integrate the vacuum equations on the ball, then test the harmonic primitive and the material with trace twice a Laplacian. |
| W.3, Proposition 33 | Instantaneous elastic maximum, centered sphere and time-integrable projected field | Reverse the pulse twice. Check the sign and the time endpoint of the projected displacement. Vanishing shear of the integrated optimizer would force an impossible equilibrium. |
| W.4, Proposition 34 | The reference responses, fixed labels and positive precision on remaining motions | Check each nonlinear owner acceleration, the terminal splitting on both histories and the two Gaussian divisions at the smaller spin power. Matching just the four linear legs can fail. |
| X.1–X.2, Proposition 35 | Periodic past fans, both frequency cubes, full grid and positive past width | Check the parallel transport sign and the cutoff at the past plane. Separate the operator bound from the fixed annulus expansion. Use the zero-value sine wave to test the missing projections on the same complex reciprocal. |
| X.3, Proposition 36 | Energy-orthonormal clamped coordinates, scalar window covariance and positive terminal precision | Estimate lattice images before changing coordinates. Verify the conditional inverse and the sign of the owner correction in (X.5). Compare both powers on each patch. Matching the variance fixes the stationary fourth only. |
| Y.1, Proposition 37 | Smooth packets on a fixed band, bounded symmetric pair tensor with norm strictly below one, fixed nonresonant delay | Check (Y.3) on unit combinations. Verify the mixed empty comparison before division. The linear trace error cancels between the arms. Take the mesh limit before increasing the number of translates. |
| Y.2–Y.3, Proposition 38 | Common summable bound on branch coefficients and continuity in the order of (Y.7) | Check the resonant bins and shared vacuum counterexamples. Verify the rectangular contractions in (Y.8) including the ket insertion. Replace only the bra by the averaged delayed states. |
| Y.4 | One Gaussian branch, fixed positive lower and finite upper frequency | Differentiate the mixed log overlap on independent complex discs. Multiplication by frequency need not preserve the finite packet span. No physical clock Hamiltonian has been derived. |
| Z.1–Z.2, Proposition 39 | Same band and regularity, coefficient bound at zero only, common continuous free evolution with energy bounded below | Check the bra sign in (Z.2), the field domains under spectral filtering and the positive frequency shift for annihilators. In (Z.5) the two spectral projections need not commute. Take the list limit before the energy cutoff tends to infinity. |
| Z.3, Proposition 40 | Short open interval of scalar comparisons and reference energy tight above a common floor | Check tightness of each marked arm, continuation of the bra on the complexified real space and the unequal-time phase. Test ticks, a drifting energy origin and squeezing on shrinking support separately. |
| Z.4 | Linear source gates with bounded controls and no division by a vanishing amplitude | In (Z.8) move both right pulses to the left. The two phases have opposite signs. The rank bound requires all unit directions. Intrinsic time evolution is outside this cost estimate. |
| Z.5 | Pauli contrast for random phases on an orthonormal list | In (Z.9) check the single-mode Gaussian integral and the normalization of the tag. Take the mesh limit before growing the list. These tests bound neither spatial support nor preparation cost. |
| Z.6, pages 136–138 | Fixed laboratory band and compact material potentials in probe coordinates, unchanged pulse encoding | In (Z.10) keep the two source scales apart. In (Z.11) take mixed differences on each copy before summing errors. For the ray argument verify agreement of the unmarked paths. |
| Z.6, amplified comparisons | Calibrated vacuum, contraction on finite sums, fixed number of separated terms and the stated gain bound | For (Z.12) verify commutation on the cyclic vacuum span. Divide by the common finite covariance before taking any amplified limits. Check the null vectors, the small component counterexample and both powers on the common preparation. |
| AA.1, pages 139–141 | Same clamped precision on both histories, raw apertures of width P⁻¹⁰, generic perturbations on the full exit stars | Check the Lorentzian minor argument, the slope comparison at seams and the weighted extension along each column. Bound the physical cap error before applying (AA.1). Check that the one-sided row is a shear along nulls after Poisson summation. In (AA.3) the Gaussian has twice the variance on the mixed return. Use the auxiliary precision only in Cauchy–Schwarz. |
| AA.2, pages 141–143 | Input 8 on the entire moving family with uniform errors on the unnormalized moments | Verify the odd remainder needs another odd factor after pooling. Form the total moment before its log. Keep the empty order-two term. Check all three bilinear covariances, the bounded shifts of the rim and the two variances for the interpolation. For the nearest settings, separate rational ties from irrational ratios. Check the fixed finite list before using the frequency bound. |

The exterior pulse of Section 11.2 need not be the Einstein image of a compact potential. Equation (V.1) gives the smoothed field for each history. Check the sign of the ket minus bra force, convergence of the projection on expanding boxes and the integrable time bound for the projected pulse on the body. The curvature has retarded support. An elliptic strain can extend beyond it.

## What would change the main conclusions?

| Target | Input to challenge | Independent test |
| --- | --- | --- |
| Appendix E.1 | Additive regional projection in a periodic late band | Check both detector bounds on opposite sides of a split and uniformity down to a strip one cell thick. A norm on one strip cannot be reused as a norm on the union. |
| Appendix G, Proposition 13 | Matched gradient, private locality and linear hinge identity at every nearby constant metric | The squared chord error is of order h². Check its cancellation against the constant metric column over a period before identifying the quadratic first-derivative terms. Keep the finite charged-column and boundary comparisons separate. |
| Appendix H, Lemma 14 | Real exclusions with the phases, raw inverse and one of the two loss tests | Check the zero-load Schur margin jointly on pins and profiles. The second test also needs weak charge on every relevant raw spin direction. Compare 131/15 with 9, 199/20 and 10. Check coefficient bounds before differentiating at zero. |
| Theorem C | Propositions 21 and 16 on the stated family, or Estimate F or the separated support test (9.3) with vacuum and real self bounds | Trace all four settings with one empty norm. Verify the factor 4/γ, contact subtraction only at disjoint supports, both time orderings and the two one-flip signs. For (9.3) split the two pulses into intervals shorter than one third of their spatial gap. Check the vanishing direction for every pair before using the skew covariance for the other ordering. |
| Section 9.2 | Conserved extension of F and a common static background | Check the switching flux and support of the balancing terms. Expand the complete nine-pair kernel both at small and at large separation. |
| Section 9.3 | F for every finite list before the bin limit | Check the two operator orderings, the overlap-area estimate and the orientation of the free clock. A change of the gap convention interchanges excitation and decay. |
| Theorem D | Proposition 17 or Estimate G on the filtered column | Check the power of the determinant filter, the source Hessian sign, both ramp errors and the displacement trial space. Evaluate the conformal cubic and the ADM flux independently. Holding the displacement fixed tests another matter law. |
| Section 10.3 | Mixed contraction on a common mass background | Test the positive 1/32 coefficient with a transverse mode. Verify the shrinking odd-sign probability before converting the delay rate to mass units. |
| Section 11 | Proposition 20 or Estimate H for direct mass. Use Proposition 30 for the radiating pulse on the calibrated family. | Check the first period correction and the four-norm bound. In the contrast experiment the identical gravitational cubic must cancel before division by the small scale. |
| Theorem E | Proposition 21 supplies the radiation input for the specified products. Use Proposition 17 for filtered mass and Proposition 20 for direct mass. Check the joint conditions of Appendix H for general preparations. | Apply the sixth difference to the full finite-mesh exponent. The mixed degree-five term is much too large to ignore. Check integrability of the switching kernel, both time endpoints and the log branch. Only the derivative of the limiting statistic is taken. |

The latter experiment uses a programmed clock and a family of overlap ratios. The two mass protocols have distinct endpoints. For filtered mass verify that the finite differential operator gives fixed ramp contributions once the ramps are disjoint. Neither matching their cubic nor passing the [finite tests](README.md) gives a bound on repeated-copy visibility, a physical success probability or a dynamical Hamiltonian.

## Which implications can be checked independently?

| Conclusion | Required comparison | First place to look for failure |
| --- | --- | --- |
| Theorem A, equation (1.2) | Proposition 21 for the calibrated full grid, or the general comparison under Estimate A | Check the low tail with a constant independent of refinement, both frequency sheets and the full phase including cross terms. A bounded pin trace can still change the covariance by order one. |
| Proposition 4, local Einstein equation | Estimate B and relative comparison of the mixed third | Use the privately reduced cubic. Verify the projection of the forced motion, the hinge quadrature and the sign of the negative Hessian. Test the explicit counterpropagating polarizations in Section 6.1. |
| Theorem A, equation (1.3) | Proposition 27 on the fixed family, or Estimates B and C with the relevant trace bounds in D | Check the norm for a unit combination of all grid profiles. Verify the through-zero Bianchi argument, the annular estimates and both quadratic terms in the late reconstruction. The local equation misses a free wave. |
| Theorem A, equation (1.4) | Proposition 26 on the fixed calibrated family with Proposition 15 and the first paragraph of Input 6, or the general comparison under Estimate D and Section 4.3 | Keep both ends of the regular internal line, the cubic and quartic derivatives of the raw packet and the strong contact. For the fixed family, check that the linear metric stays unchanged as the list varies. Verify the extra hypotheses of (1.3) separately. |
| Theorem B | Proposition 28 on the calibrated family, or the general signed and regular comparisons with Estimate E | Check the normal curvature elimination, filtered incoming pivot, charged frequency support and orthogonality on the complete detector patches. A bound for a complementary pair need not control the square of one repeated label. |
| Proposition 5 | General conditional route in Section 8.2. For the positive-width embedded family use Proposition 29 instead. | At zero transverse coefficient a full-spin positive lower bound is false. Check localization at the fixed pins, the missing meridian, free-output rigidity and the regular inverse with profiles held fixed. |
| Theorems 1 and 2 | Inputs 1–5 for one return, plus Input 6 for the two-band result | At zero extra phase the original preparation has no added low-frequency grid or packet. These theorems do not predict vacuum fluctuations for that input. |
| Appendix F | Input 7 for Theorem 11 and the additional moment and Gram conditions for Proposition 12 | Check the real recorded histories before interpolation. The feedback lower bound vanishes with refinement. |

For general preparations the uniform lift, propagation and localization estimates remain analytical obligations. The programs in the [replay guide](README.md) check finite consequences, algebra, scale arithmetic and selected counterexamples. A successful replay cannot decide the joint estimates.

## What changes between the experiments?

Theorem A takes one normalization for each prescribed product, with one incoming state fixed before differentiating. The last layer reconstructs the two-point covariance and the mixed tidal reading. The electric detectors for the fourth derivative stay in the original laboratory. Only the covariance range requires the inverse test scale divided by the low-frequency threshold to diverge. The third derivative has an absolute error estimate through that threshold.

Separate the general sufficient conditions in Theorem B and Proposition 5 from the fixed-family proofs. In Appendices T and U all three wave comparisons survive. The positive displacement coefficient tends to zero with refinement. Setting it to zero at each mesh would invalidate the Gaussian inversion. Selection of the physical width or vacuum, absolute normalization, finite coupling and unitarity remain open.

Appendix AA separates **counting every exit** from **changing the weight on each history**. A small overlap does not determine the four-wave derivative. A reviewer can test (AA.2) without assuming Input 8. For (AA.4), the unresolved estimates are the sum of the three pair covariances at order h²/J and the remaining correction at order h². In particular a nonzero pair variance by itself would be inconclusive. Run the [finite checks](README.md) from this directory at the revision printed on page 40. No finite check here establishes the needed uniform estimates.

The [replay instructions](README.md) cover 22 programs from the original archive and three additional programs at papers commit `5d9f0254847f976b9631a2197f896998e0d5eac4`. The 15,398 assertions include repeated tests. For Appendix V, the guide at `40d1476439fbc55943ddc8670b5f812825f19416` supplies 286 exact checks and identifies twelve archived programs with 5,293 assertions. The lists overlap. The limiting claims require the mathematical proofs.

## Which results are reused?

Use the [fixed version of the preceding paper](https://github.com/JanErikFoss/quantum-gravity/blob/166b7b02532eb40ec60128d4dcc578f4d1fbc455/papers/einstein-four-wave-interaction/recovering-the-einstein-four-wave-interaction-in-lorentzian-eprl-spin-foams.pdf) for the references in the second column. The preceding paper gives a single-return calculation at a different weak cost with early and late readings on different histories.

| Present argument | Earlier mathematical reference | What must be checked here |
| --- | --- | --- |
| Geometry, density and measurement | Section 2 and Appendix A, especially Lemma 10 | Periodicity through the active past, compact source before differentiation, tilted reflection clearance and local ranks on the same mesh |
| Input 1 and Lemma 3 | Appendix B, three conditions preceding Proposition 12 | Actual phase, parity, rounding, analytic and tail estimates for both the incident marks and independent layer charges |
| Input 2 and equation (3.2) | Lemma 4 and the inverse estimates of Appendix A | Keep both copies of a common spin in the metric. Use the full motion kernel and the new section at each cost |
| Input 3, Appendix G and the free-exit reduction | Propositions 13–14 and Lemma 20 for the periodic calculation, Section 8 and Appendices C–J for transfer | Incoming legs on both histories, late marks on the ket, and the force on the internal line. Check exterior transport with the motion projection retained |
| Inputs 4–5 and Appendices A–B | No direct implication from the earlier fixed-mean theorem | Complete moving stars, clamped normal flux, the two transmitted polarizations, the mixed quadratic phase and the reset volume identity |
| Input 6 and Appendices C–E | New composition argument | The exact contraction is distinct from control of the changed stationary comparison. Verify uniformity on the reassembled geometry with altered spin metrics |
| Input 7 and Theorem 11 | Additional measured histories | Check the real bra and ket continuations separately. Verify the patch residual including the clamped shear, the analytic comparison after the difference loss, and the bound on the inverse with sampled profile entries |
| Lemma 19 | Lemmas 15, 21 and 23, Appendices D, F and G | Verify (D.4) for a unit combination of the enlarged profiles and (F.2) before applying the free-graph estimate (G.3). |
| Proposition 20 | Equation (D.3), Propositions 13 and 14, Appendix H.1 | The compact load must include the additional order on metric rows. Keep the complete doubled star in (H.3)–(H.4). |
| Proposition 21 | Equations (D.3), (D.6) and the selected sheet calculation of Appendix D.4 | Keep the grid cross terms and both real quadratures. Check the vanishing of the full incoming difference after the TT reduction. |
| Proposition 26 | Appendices A and D–H | Check the fixed local geometry, metric reconstruction and moving stars on exactly the same parent. The normal flux and two-history argument are given in Appendix R of the present paper. |
| Propositions 24–25 | Appendices E–K, especially H.1–H.5, J.3 and K.2–K.3 | Separate the fixed link force from the bulk force. Check the joint polynomial, the projected spin contribution and both signed bands on the detector stencils. |
| Propositions 22–23 | Propositions 16–18, Lemmas 19 and 21–23, Appendices H–J and the ordered cubic bound in Section 8 | Check that the unit past load has zero bulk work. Test both open angles on the other end. Transfer the ordered estimate before the square-root step. |
| Proposition 12 | Classical feedback after position measurement | Use the finite Gram when comparing feedback channels and the original outcome matrices when computing moments. The maximizing setting can vary with the mesh |

## Where an objection would matter

- If the signed comparison fails, the stationary calculation alone gives no claim on the real sum. Each product uses its own empty division.
- The scalar example on page 82 rules out inferring a stronger individual rate from the trial residual alone. In Appendix R compare the actual weighted mass bound L^(−42), up to arbitrarily small power losses, with the threshold L^(−83/2) in (Q.8). An error concentrated on the first layer would evade a global norm argument.
- A bound on a unit incident profile does not suffice for the mixed phase. Check the two independent projections of the reciprocal before using its remote estimate. The bound of order `L^(-20)` in isolation is too weak.
- When moving the weak metric in Appendix D, project out the complete motion before estimating the fit. Keep the strong fourth contact and both mark Hessians. Check that the auxiliary estimates hold for all the well-spaced placements, since a sparse subfamily can lie entirely in the exceptional set.
- Rank at a cut may be carried by scalar rim sectors. The interaction limit does not establish information transfer within a fixed rim sector, unitarity or physical vacuum selection.
- The interpolated limit is compatible with disturbance at every fixed positive strength. Check that the Gaussian noise is removed in the logarithm before comparing the stationary coefficients. The criterion for undisturbed response uses differences between separately normalized measurements.
- The feedback bound for separated waves vanishes as the mesh is refined. The separate order-one obstruction for an overlapping mode requires a nonzero free overlap and bounded second moments. It cannot be transferred to the separated quartet.

## Provenance of the argument

The original wave arguments use research revision `551814b22b85d5a6291a10305ec12b051562409c`. The extension from research revision `82a2b5f5614360350594af82cf2ed9b4bc2a2398` incorporates the later results listed below. The [archive guide](README.md) records the source of each group. The manuscript and the finite replay are designed for readers without access to the research register. The numbered estimates specify the hypotheses for the general preparations. Appendices I–X establish a subset under the more restrictive conditions above.

| Sections | Research records | Scope |
| --- | --- | --- |
| 2–3 | R2196–R2198, R2211–R2212, R2270, R2321, R2385–R2389 | Prepared sum, incident normalization, signed comparison and regular lines |
| 4 | R2457–R2462, R2507, R2510–R2514, R2520, R2529 | Complementary quadratures, value grid, additive weighting, projected spin list and packet update |
| 5 | R2454–R2455, R2462–R2469, R2530 | Two sheets, covariance, reconstruction and separate frequency ranges |
| 6 | R2447–R2453, R2458, R2461, R2466, R2468–R2469, R2528–R2530 | Weak second variation, forced solution, samples through zero and late nonlinear reading |
| 7 | R2531 | Same preparation for all three orders, six pair bounds, extra contacts and common cut lists |
| 8 | R2532–R2538 | Strong displacement release, detector separation, both cap estimates and the singular transverse endpoint. The argument uses the whole-ball alternative. Intermediate stronger placement results have their own assumptions. |
| A–B | R2339, R2342, R2347–R2348, R2384, R2389–R2394, R2396–R2397, R2399–R2400 | Local force, reflected tests, derivative trace, phase and common exit |
| C–E | R2407–R2411 | Independent costs, assembly, placement fractions and the intermediate state |
| 7 and E.1 | R2567–R2568, R2582–R2583 | The Gaussian mixture is an elementary illustration. Appendix E.1 states sufficient uniform estimates and retains their verification as an obligation. |
| 9 | R2501, R2587–R2590, R2592–R2593 | Finite phases, controlled probes, conserved settings, resonant channel |
| 10 | R2596, R2600, R2604–R2605, R2614–R2619 | Filtered source, relaxed energy, independent flux identity, TT exception and its delay measurement |
| 11 | R2616, R2620–R2622 | Direct lapse under additional boundary estimates and coherent tidal difference |
| 12 | R2618–R2619, R2622–R2623 | Joint delay, finite differences and translated endpoints |
| G | R1881, R1889, R2201, R2632 | Independent local derivation using the constant-background fan and flat coordinate variations |
| H | R2211, R2501, R2513–R2514, R2618, R2632, R2634 | Finite-strength proof and the compact source bound. Check the proof directly in the PDF. |
| I | R2637 at `16b4e90f8c1c28edf694606508eaee603ba5c5b8` | Positive total past width, signed comparison and regular inverse update |
| J | R2639 at `f0678046cbc37bdc05c618285afa9144cb111ef3` | From early covariance to the retarded phase through the shared exit |
| K and 12 | R2640 at `0e202972fb07bc44fbf196673b6f2af5901f83b3` | Filtered mass column, cubic and a second delay protocol |
| L | R2642 at `dc39d37fb3cbf964f6af205c6153d5afee0457c8` | Scaled spin norm and direct metric using the diagonal loss |
| M | R2645 at `a0cc37ab44600c527c1e5157847d3a79fa7bcc21` | Uniform incoming synthesis, finite section and exterior estimates |
| N | R2646 at `15e88698c2319ad05b4bddb197e415731e3af1a8` | Direct binding proof with the complete motion terms |
| O | R2649 at `051e51ad7d52b0a9aecfd1c88b07cf8f3fa189cf` | Low-frequency decomposition and direct covariance comparison |
| P | R2654 at `b35dde25650801abdbb792b2195898d8b1162c20` | Dual estimates for all six regular pairs, improving the earlier R2531 rates |
| P.1 | R2657 at `85f3104014b82bbddfabf739b778a34ea45e742e` | Transfer of the linear launch and frequency estimates on the fixed union |
| Q | R2663 at `336ceee083e97cd978a6f4d7a3ec14feb811ca25` | Calibrated regular tree, moving quadratic, packet vertices, retained lines, typical internal cuts and the reduction to (Q.8) |
| R | R2671 at `d4567ca7a6dab1de0e2a4877d073a2d8398c9f91` | Exit flux, simultaneous incident tests, weighted mass through the rim and the fourth derivative for every admissible late list |
| S–T | R2676 at `de073352be3eddff7da724073fbbe5e3d416b4e3` | Driven curvature on either history and the filtered entrance and detector argument for complete removal of strong rows |
| U | R1994, R2023–24, R2528, R2531, R2538, R2679 at `52f2854429f099d470fe3ce91470737da134c6c5` and the wave estimate of R2682 at `338b416bd4422552add58b069dd070a2e28f6ba8` | Rigidity, signed localization with the past steps restored, individual terminal tractions and the obstruction to dropping the common terminal cost |
| V | R2491, R2621, R2639, R2642, R2645–46, R2649, R2679, R2681–82 and R2686 at `e0f8c1e99dcf4bbe4d41ada9917fc2f584de1316` | The retarded metric on each history, material contrast and finite source comparisons on the common background |
| W.1–W.2 | R2692 at `c6af135ca9bbba739dd7c8f0c614214fcc1f62fb` | Independent collision determinant, zero late test and the static exterior kernel |
| W.3 | R2694 at `7aa331bba1e698c7a2b00d92d468adda4b76b599` | The complementary reversal isolates a stiffness difference under the instantaneous law |
| W.4 | R2691 at `62f6f35c35ded3807f95a2e4b65c4be5ce0bf6b7` | Response subspaces, both owner jets, positive motion weights and smaller spin power |
| W.1 | R2723 at `2846d6f219fec0b634516c3ebf376a407bbc97d8` | Dilation test for changes of the local metric convention of any fixed derivative order |
| X.1–X.2 | R2720 at `fc448b3e691532b8be03347bd395b40adedb3415` | Common preparation through the exit, extending the earlier parallel and reciprocal comparisons of R2321 and R2399 |
| X.3 | R2722 at `3abcbf5797d31f1b12196493081ed63aadc72b31` | Flat clamped window and the covariance formula. The matched product window follows by substitution in (X.5). |
| Y.1 | R2780 at `b020d35251c013289f9f5f5eaa348d11e3e31358` | Unequal Gaussian preparations and single-delay visibility on the common family |
| Y.2–Y.3 | R2782 at `d33c6c99f95a239e1c56c5b0cb66bca317d6b0ba` | Two failure examples and continuity for coherent sums |
| Y.4 | R2783 at `4b37e94ba0c18bd9e008a176221f3c09433d6896` | Connected delay measurement at zero |
| Z.1–Z.2 | R2815 at `7957f665aba68c862f39ddaed57de8983bd9e940` | Signed pulse overlaps and energy tail for a finite list |
| Z.3 | R2817 at `6ebdbf9412b9b023c0b8f525f8c28c585d519731` | Clock comparison and failures of weaker tests |
| Z.4 | R2820 at `8761cf9c04232a53c53d9b4816d3fcdf20a80de0` | Lower bound on integrated linear coupling |
| Z.5 | R2818 at `a41ad95cdf019b4399daee2673461353b7db7176` | Bounded contrast for extensive occupation |
| Z.6 | R2831 at `91f8b65c4891728589ac92b53dd1f8f5994e6192` | Two-scale comparison and many-copy wave overlap |
| Z.6 | R2832 at `b7419438cf0c39afe4c9a85c64973338fbfff8fe` | Fixed rank test with growing gain |
| Z.6 | R2834 at `8cd8253efab1f58ffcae6bdb42529597f6dccfb5` | Transfer to the common preparation and flat windows |
| AA.1 | R2844 at `034f9b49de159cab52da7c3d85aa60429000acb8` and R2935 at `c3c2d7257d29200a483044debe01d6b2192f97c8` | One-sided comparison, exit rigidity and extension. The Euclidean input is [Proposition 6 and Lemma 20](https://arxiv.org/pdf/2503.01647v2) at dimension four. |
| AA.2 | R2841 at `9c5647baa98690aaf28623d8d2fa8cb5bec5a984` and R2928 at `cc05b6fcadd0a44f34643ca6bdf58dbdb18e9bc4` | Conditional moving-family reduction, integer rim comparison and nearest-scale test |
| F | R2414, R2421, R2433–R2440 | Recorded positions, limits of reconstruction and recovery after classical feedback |

The earlier [incoming-state draft at its original Git revision](https://github.com/JanErikFoss/quantum-gravity/tree/d73cda89f36a140a52d60a46bfb16cd2cf7079b0/papers/einstein-four-wave-scattering) remains available for comparison. The fixed-mean preprint is a separate paper.
