# Guide for mathematical review

[Paper overview](../README.md) · [Computational controls](README.md)

The numbered inputs in the paper define the scope of its conditional claims. The references below identify the provenance of those inputs for further checking. The article states the hypotheses directly, so evaluating the implications does not require access to the research register.

## Which claims depend on which estimates?

| Claim | What the paper derives | What needs an independent check in the EPRL family |
| --- | --- | --- |
| Lemmas 2–4 | A common test gives a weak equation through the future. Tangential curvature and two normal primitives recover a strain with a small error. | Match the geometric tests on both copies, check the signed open angles and justify a single displacement extension across the graph. |
| Theorem 5 | Reinstating the full Einstein cubic controls the boundary pairing at absolute precision. | Inputs 1–3, especially the interior limit at the new scales, the spin mask, simultaneous angular gains and the graph work estimate. |
| Theorem 6 and Corollary 7 | The private exchange decays and the common product leaves a pole and a finite term. | Input 4, including absolute errors after empty normalization, the projected detector residual through the exterior and the private force with both detector Hessians present. |
| Third-moment statistic | The common product can be reconstructed using a spin insertion on the two histories. | A uniform bound in the common row norm is needed before amplification. The statistic uses a subtraction. |
| Proposition 8 | At tree order a quadratic and cubic change of each reading cancels the common product and preserves the complementary interaction. | Check the full two-sign covariance matrix for overlapping windows. Each dual uses both signs locally. The coefficients are calibrated with both histories. |
| Theorem 9 | A single detector on each mesh accepts any fixed smooth packet list. A spectral projection is used only on the correction. | Input 5, especially the operator norm of each oriented response block, the record norm and stability of the signed calibration at growing rank. |

## Two checks on the calibration

**A fixed list.** The algebra in Proposition 8 works for any invertible finite witness matrix with the stated dual identities. For independent profiles let $N$ be the positive definite free Gram. If the ordered block is $H_{ij}=N_{ij}\int_{u<v}\chi_i(v)\chi_j(u)\,du\,dv$ with real windows of integral one, then $H+H^*=N$ by exchanging the time variables. Thus its least singular value is at least $\lambda_{\min}(N)/2$. An asymptotically triangular response with this block, a transposed Gram on the other diagonal and a bounded off-diagonal block has bounded inverse. The fixed-list strength comparison uses the proof of Theorem 9 at rank exponent zero. Its three error exponents are −20, −20 and −15. Recomputing the inverse after removing a packet may change the resulting detector.

**Measured cumulants.** Input 5 bounds errors of signed second and scaled third cumulants in the full record norm. The reference estimates in R2174 §5 give candidate primitive remainders of orders $P^{440-2600}$ and $P^{660-3900+2000}$. Converting three indices to Euclidean norms and applying three record maps can cost $P^{3(10+15)}$. The larger exponent then becomes −1165 before the small rank losses. These starting estimates require independent verification on the same prepared family. The manuscript propagates the assumed errors through the detector fit and the fourth cumulant. No bound on a Monte Carlo sample size follows.

## Tests that distinguish the claims

1. Repeat the open-angle swap with an unrestricted test column. Deleting the open rows before transposition breaks the identity on the small stellar subdivision.
2. In the last strip estimate replace the graph gain by a global gradient norm. The remaining error is then allowed to grow. A vanishing boundary trace by itself is insufficient.
3. In the finite example of Section 7, the residue vanishes but the scaled fourth tends to −1/2. Agreement between two strengths alone cannot identify the Einstein value.
4. In the calibration rule differentiate the entire polynomial, including the half-step argument. A misplaced extra factor can pass endpoint checks. The replay also checks an interior value of the parameter.
5. Hold the calibration fixed while varying the weak strength. Changing the detector separately at each strength tests a different statement.
6. Restrict a calibrated detector to a shorter list, then compare with fitting again on the shorter list. The latter can change the reading of a shared packet. Also check that the separated-packet limit is taken only after undoing the projection. Small spectral tails can spoil exact angular separation.

## Research provenance

The mathematical source snapshot is `4b0ecb151b5a4dc0a98df6f0ddca95d50d3cf922` of the separate research repository under `experiments/113-bulk-tensors/`. The following identifiers refer to that snapshot. The public papers repository has its own Git history.

- **Normalization and experiment.** R1889 (2), R1892 (2) and R2056 (2) specify the Einstein kernel and packet factors. R2065 (1)–(2) prescribes the two-quadrature phase. R2077 (1) fixes the nonlinear deficit reading. R2153 §1 specifies the area histories. R2161 §§1–2 sets the fine scales and prepared band.
- **Interior and exterior.** R2105 supplies the interior comparison in the earlier scaling. R2161 (2)–(3) rechecks the powers for the fine family. R2162–66 treat the displacement terms and the driven source. R2167 (2) fixes the signed first-derivative density. R2168–71 concern the cap strips, flux and interior localization. R2171 (11) gives the last integral.
- **Future surface.** R982 §3 gives the area-angle reciprocity argument. R2143 §4 and R2144 §3 concern the matched lift and clamp. R2172 (2)–(15) are the basis for Sections 5–6. The article uses ρ for the strip width to distinguish it from the weak weight b.
- **Measurement.** R2155 §6 supplies the finite model. R2173 (1)–(10) treats the nonlinear detector at the fine scales. R2174 (3a), (6)–(8) supplies the dual construction and the finite transport proof. R2175 (2)–(6) gives the growing space and oriented calibration in Theorem 9. The paper uses one fixed window per side.

Independent review should test the uniform estimates on the same refining family. The older calculation with h = L⁻⁴ has its own exterior problem. Theorem 9 concerns packet lists at fixed apparatus settings. The unmodified common exchange, physical choice of the apparatus and its behavior through an additional dynamical region remain separate problems.
