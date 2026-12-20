# Guide for specialist review

20 December 2026 · [Revised manuscript](../a-uniform-relative-spectral-gap-and-persistent-spin-occupation-in-lorentzian-eprl-refinement.pdf) · [Replay instructions](README.md) · [Earlier edition on alphaXiv (v1)](https://www.alphaxiv.org/abs/2612.lorentzian-eprl-spin-foam-growthv1)

Theorem 3 gives **σ₂/σ₁ < 0.52**, hence a relative gap above 0.48, subject to the integrated vertex bounds (L) and the sewing and summability hypotheses. Theorem 4 uses a product approximation at every join. Only the occupation conclusion needs the additional overlap test.

| If this check remains open | What can still be assessed independently |
| --- | --- |
| Uniform integrated inequalities (L) | Theorem 1 gives growth under H1–H3. Theorem 2 adds H4 for occupation. Appendix C supplies a sufficient finite test. An enclosure at one value of γ cannot give uniformity over real γ. |
| Noncancellation in H4 | Spectral isolation, vector factorization and concentration about the actual mean under Theorem 3. A positive lower bound on that mean needs its own argument. |
| Vacuum preparation | The leading-state results concern an eigenvector. Theorems 5–6 treat the normalized vacuum column independently. |

## Where a referee can make the most difference

| If you work on | Start with | Decisive question |
| --- | --- | --- |
| Lorentzian representation theory | Section 2, Appendix A and the [local notes](estimates.md) | Do the integrated leaf and its reflected copy implement the same ordered map on the actual sewn channels, including odd doubled labels? |
| Operator inequalities | Section 4, Appendix B | Does the correction vanish between empty-spoke states even for a single excited rim? Verify the dilation argument and the two estimates for the old connectors. |
| Rigorous numerics | [Local bounds and replay](estimates.md) | Can each local weighted inequality be reconstructed for the integrated vertex, including both orientations and the corrected forced output? |
| Probability | Section 4.5 | Under the comparison state the shared labels must be deterministic. Check the absolute error at each tilt, the reduction of its argument by three, and both orders of the auxiliary limits. |
| Spin-foam refinement | Section 5 | Are the prescribed midpoint law and the routed return computed with the full intermediate space? |

In Section 4.4, extend each finite matrix by zero at fixed depth. The singular values and the supremum of the Rayleigh quotient then converge by H3. Check that the lower bound survives division by the disk norms and that the projection estimate is uniform before sending the power to infinity. A failed sufficient test in Appendix C leaves the actual spectral ratio undecided.

## What would break each claim?

| Step | Attempt to falsify it | Finding and consequence |
| --- | --- | --- |
| H1, Gram form | Reverse a bivalent on a path carrying an odd doubled spin. Replace real transpose by complex bilinear reflection. | The first reverses the sign of that path. The second fails positivity already for a scalar imaginary test. Positivity is conditional on consistent intrinsic orders and real reflection. The paper fixes both. |
| H1, leaf comparison | Give the Gram matrix a null vector while retaining a nonzero evaluation on it. | A positive diagonal matrix with entries 1 and 0 and evaluation on coordinate two violates the comparison. The open cell must factor through the same integrated map. Section 2 states this separately. Appendix A.1 uses independent radii in the two frame integrals to identify the strong limit. |
| H2, angular gain | Make the two selected axes parallel, use the scalar leg, or let the common multiplicity approach its minimum. | The determinant bound alone is singular. The trivial operator bound and weighted cap law supply the uniform estimate. For a leg of dimension one use the bounded branch. The trace-weighted cap estimate cancels the inverse multiplicity. Reanchoring is legal for a separated star integral, never as an independence assumption on the full scalar law. |
| H2, power counting | Spend the endpoint margins on the comparison loss before summing the new labels. | The first seam exponent becomes 0.5009497 and the center exponent becomes 2.0047993 before its dimension weight. Both sums converge. The later first-step exponents are 0.51084 and 2.3463. Replacing 0.503 by 0.5 would invalidate this interpolation. |
| H3, cutoff removal | Allow a three-valent original vertex and growth in the number of internal channels. | After one subdivision the retained corner power is 0.79. At valence three the exponent after the vertex dimension is 1 − 3 × 0.79 = −1.37. Doubling at subsequent splits improves it. The proof uses a Frobenius bound over channels before summation. An entrywise bound without multiplicity control would fail. The result is for fixed positive depth. |
| H4 and (P) | Append a signed nonzero row to the tensor cube of a two-by-two all-ones matrix. Test the empty column and the maximizing vector separately. | The examples in Section 5.1 separate the two tests in both directions. The proof for the actual tensor needs the paired ordering and the strictly positive maximizing vector. A single nonzero history is insufficient. If that identification fails, retain only the corresponding conditional occupation claims. |
| (B), regions | Optimize each region with different shared connector labels or use a hard projection in the strip. | Neither is justified. The strip comparison fixes a common zero connector, takes the limit for each fixed opposing connector and only then uses compactness in the cutoff. It needs strictly positive weights. The hard mask occurs in the global comparison only. |
| Adaptive reflection | Let different summands choose different lower tests, bound an entangled norm by product tests alone, or substitute an auxiliary lower bound in an upper recursion. | Each fails in general. Fix one test for all summands, lift a maximal-volume basis with the rank cost, then iterate the auxiliary variable. The latter recurrence has positive slack δ/6 + δ²/12. The estimate is qualitative. |
| Cut information | Copy one common bit many times. | The bound still permits perfect unconditional correlations. Only the information in fresh observations conditioned on both prefixes is limited. |
| Vector statement | Change a single sign in a uniform two-by-two product amplitude. | The probabilities remain product but the amplitude matrix acquires rank two. Section 5.2 estimates the signed vector remainder before normalization. This controls one prepared column in the same Hilbert space at each depth. |
| Large parameter | Apply the leaf estimate after summing over outputs without pairing the spoke weights, or extrapolate analyticity at zero to unit activity. | The naive center sum diverges. The first split must retain both copies of each spoke. Unit activity is reached by a separate uniform complex estimate only in the stated large-parameter regime. |

The recurrence counterexample in the code isolates the two inequalities alone. Even if the error sequence is required to be nonincreasing, the invalid elimination still fails. With zero remainder, take δ = 1, three successive errors all equal to 1 and auxiliary values 3 and 1. The two original comparisons hold, while the proposed bound on the third error would be 2/3. The manuscript instead bounds the next auxiliary term first.

## Two calculations worth checking by hand

**Angular estimate.** Let the selected weights obey wᵢ ≤ wⱼ and write M for the larger and L for the smaller selected dimension. For two independent uniform axes the probability of sin θ ≤ t is 1 − √(1 − t²) ≤ t². In the trace-weighted law each common intermediate dimension J carries total mass 1/m. If M < 2L, the dimensions below Lt cost at most Lt/m and the others cost at most (M/tm)t². If M ≥ 2L, use J ≥ M/2 directly. Integrating the resulting cap bound against the distribution of the clipped power costs 9L√wⱼ/m. Multiplying by the trace restores m and leaves a final factor wᵢ/√(wₖ wₗ) ≤ 1. The limiting angular configurations therefore do not require a positive lower bound on the angle.

**Vector normalization.** Let a be the prepared vector and b its zero-connector term. The triangle inequality gives ‖a−b‖ ≤ ε‖b‖. The reverse triangle inequality bounds the error in replacing the denominator by ‖b‖ by ε, so the normalized distance is at most 2ε. Counting probabilities differ in total variation by at most that distance. This argument does not identify a fixed product vector across depths and supplies no bound for a different input or for the full normalized operator.

## Remaining high-value review

1. Starting from the ordered all-outgoing simplex, independently reconstruct the real duals on the four paths and the two inner children of each sector, especially for odd labels. Verify that every factor on a shared trivalent channel is paired in the same basis used by the outer kernel. A sign depending on the three input loop labels would require revisiting H4 even if (P) survived.
2. Check the unshifted radial magnetic formula and compact-fiber normalization against an independent physical realization. In Appendix A.1, retain the binomial normalization when bounding the magnetic entries. The maximum of the reflected draws controls the factor at 1−X. In particular inspect the common normalization of the Gram vector and the tested leaf, angular reanchoring, and the scalar floor in Appendix E.4. The numerical Fourier comparison in the supplement is a check of the stated formula, not of an external implementation.
3. Verify the full singular-sector comparison on the integrated tensor and the order of the limits in the regional lower bound. In the large-parameter theorem check the separate positive-center estimate at the first join and the denominator for complex activity. A failed large-parameter constant need not change the growth theorem.

## Independent checks for the relative gap and vacuum product

The [local estimate guide](estimates.md) separates the analytical propagation from the integrated leaf inequalities. The upper bound 0.52 is sufficient. It gives neither the optimum ratio nor a particle mass.

1. Reconstruct a weighted leaf in both directions with all channel copies. A positive witness for the squared matrix need not give the same unweighted row bound. Check the product of square roots before taking the global Schur estimate.
2. At a stopped disk verify that fixing the rim yields orthogonal blocks. A freely open channel would invalidate the two-incidence Cauchy argument. For three active corners, retain the scalar center term in the multiple-corner bound in Appendix B.
3. Compare the old-vertex bound with a valence-three vertex. On the small part check the cost of counting both assignments and weights. On the large part retain the growing corner exponent before taking a supremum. The negative exponential must dominate the absolute prefactor.
4. For the vacuum return retain every intermediate label. A prematurely inserted coarse projection can falsely give rank one. Test the routing rule at every ancestor, including the case of a new loop inside an empty parent.
5. The alternative growth argument in Section 4.4 requires identical ordered disk norms after relabeling. Section 3 provides the independent reflection route under H1–H3. A gap by itself supplies no uniform vacuum overlap.

R292's eight sampling events are absent from these proofs. The analytical inequalities and computer-assisted integral enclosures still require specialist review. Papers-repository revision `f6f19b7` preserves the previous conditional argument and the associated code. The prepared-loop, history and gluing questions are reserved for a separate manuscript.

## Literature and priority

The comparison in Section 1 covers fixed-label integrability, modified vertex weights, radiative corrections, transfer operators, cylindrical consistency, spin-net coarse graining, coupled semiclassical limits and reflection estimates. Searches used combinations of Lorentzian EPRL, growth rate, operator norm, cutoff removal, thermodynamic limit, refinement, transfer operator, spin-foam convergence, cylindrical consistency, renormalization and chessboard estimates. The bibliography gives the primary records. No exact match for the ordered-sphere joint log-rate theorem or the stated vacuum-vector estimate was identified in that search. This is a scoped assessment, not a proof of priority.

The closest points of comparison are [fixed-label integrability](https://arxiv.org/abs/1010.5384), [dimension-rescaled summability](https://arxiv.org/abs/1101.3294), [transfer operators](https://arxiv.org/abs/1209.4539), [cylindrical dynamics](https://arxiv.org/abs/1205.6127) and [structural limits of amplitudes](https://arxiv.org/abs/2603.16999). A competing theorem would need to be compared on the same geometry, weights, cutoff, boundary optimization and limiting quantity. No priority claim is made for standard angular averaging, state normalization, general reflection arguments or the information chain rule.

A further search covered Lorentzian EPRL transfer spectra, singular-value gaps under refinement, spin-foam transfer operators, coarse graining and projector constructions. [Dittrich, Hellmann and Kamiński](https://arxiv.org/abs/1209.4539) treat how boundary Hilbert spaces and simplicity constraints enter transfer operators. [Thiemann and Zipfel](https://arxiv.org/abs/1307.5885) analyze a transfer matrix in a proposed rigging-map construction. The present question concerns the first two singular values of a spatially refined ordered slab and its vacuum column in counting units. This limited search did not identify an identical uniform bound. It cannot establish priority.

Appendix C gives a second, analytical check on the form of the infinite tails. Inspect the H^(1/8) split, the count of allowed outputs against the shorter side of the triangle and the two directions of the Schur test. The explicit matrix error requires the angular constant K. No numerical value of K or certification of the finite inequalities by this route is claimed.

## Tests specific to the revised argument

* A rank-one projection onto an equal superposition of the all-empty and all-occupied states has the largest possible relative gap and a bimodal counting law. The proof uses a sequence of product comparisons. Check that none is inferred from the gap alone.
* For the improved disk bound, a perturbation on the first diagonal block would permit 0.328 + 0.222 > 0.477. Its exclusion uses fusion on the three spokes when **both** sets of labels vanish. A single empty slice would not justify that step.
* Look for phase cancellations in the zero-connector nine-face row before using H4. Under (L) the other connector sectors are strictly submaximal. The result under H1–H4 alone still has to allow an arbitrary maximizing sector.
* [Anshu](https://arxiv.org/abs/1508.07873) studies concentration under spatial correlation-length assumptions. Here the product law is approached in counting space at successive refinement heights. The theorem centers on the finite-depth expectation and does not imply a fixed limiting density. [Donà and Frisoni](https://arxiv.org/abs/2302.00072) address numerical bulk spin sums. [Qu et al.](https://arxiv.org/abs/2611.25031) test a quadratic effective action in a large-spin expansion. Neither comparison supplies (L).
