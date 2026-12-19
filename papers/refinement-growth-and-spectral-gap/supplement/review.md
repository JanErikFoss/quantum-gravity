# Guide for specialist review

16 December 2026 · [Manuscript](../regulator-independent-growth-and-a-uniform-spectral-gap-in-refined-lorentzian-eprl-spin-foams.pdf) · [Replay instructions](README.md)

The author is seeking independent mathematical review. The checks below are internal. The 40-page manuscript separates the global implications from their local inputs so each part can be challenged independently.

## Where a referee can make the most difference

| If you work on | Start with | Decisive question |
| --- | --- | --- |
| Lorentzian representation theory | Sections 2–4 and the [local notes](estimates.md) | Do the integrated leaf and its reflected copy implement the same ordered map on the actual sewn channels, including odd doubled labels? |
| Operator inequalities | Sections 14.1–14.3 | Does a positive local witness bound both row and column sums after the seam restrictions and the diagonal stops? |
| Rigorous numerics | Section 14, [dimension ranges and replay](estimates.md) | Can the angular and multiplicity estimates in each band be reconstructed with outward rounding? Start with the corrected forced-output factor and the transition to the unbounded tail. |
| Spin-foam refinement | Sections 14.4–15 | Does the argument respect the distinction between full fine inputs and the routed subspace at every ancestor? |

The strongest claims to challenge first are the uniformity in real γ and in the common cutoff, and the application of the explicit local criterion to the integrated model. A counterexample to an overlap premise would affect the corresponding occupation claim separately. A failed sufficient upper bound alone would leave the actual spectral ratio undecided.

## What would break each claim?

| Step | Attempt to falsify it | Finding and consequence |
| --- | --- | --- |
| H1, Gram form | Reverse a bivalent on a path carrying an odd doubled spin. Replace real transpose by complex bilinear reflection. | The first reverses the sign of that path. The second fails positivity already for a scalar imaginary test. Positivity is conditional on consistent intrinsic orders and real reflection. The paper fixes both. |
| H1, leaf comparison | Give the Gram matrix a null vector while retaining a nonzero evaluation on it. | A positive diagonal matrix with entries 1 and 0 and evaluation on coordinate two violates the comparison. The open cell must factor through the same integrated map. Section 2 states this separately. Section 3 uses independent radii in the two frame integrals to identify the strong limit. |
| H2, angular gain | Make the two selected axes parallel, use the scalar leg, or let the common multiplicity approach its minimum. | The determinant bound alone is singular. The trivial operator bound and weighted cap law supply the uniform estimate. For a leg of dimension one use the bounded branch. The trace-weighted cap estimate cancels the inverse multiplicity. Reanchoring is legal for a separated star integral, never as an independence assumption on the full scalar law. |
| H2, power counting | Spend the endpoint margins on the comparison loss before summing the new labels. | The first seam exponent becomes 0.5009497 and the center exponent becomes 2.0047993 before its dimension weight. Both sums converge. The later first-step exponents are 0.51084 and 2.3463. Replacing 0.503 by 0.5 would invalidate this interpolation. |
| H3, cutoff removal | Allow a three-valent original vertex and growth in the number of internal channels. | After one subdivision the retained corner power is 0.79. At valence three the exponent after the vertex dimension is 1 − 3 × 0.79 = −1.37. Doubling at subsequent splits improves it. The proof uses a Frobenius bound over channels before summation. An entrywise bound without multiplicity control would fail. The result is for fixed positive depth. |
| H4 and (P) | Append a signed nonzero row to the tensor cube of a two-by-two all-ones matrix. Test the empty column and the maximizing vector separately. | The examples in Section 10 separate the two tests in both directions. The proof for the actual tensor needs the paired ordering and the strictly positive maximizing vector. A single nonzero history is insufficient. If that identification fails, retain only the corresponding conditional occupation claims. |
| (B), regions | Optimize each region with different shared connector labels or use a hard projection in the strip. | Neither is justified. The strip comparison fixes a common zero connector, takes the limit for each fixed opposing connector and only then uses compactness in the cutoff. It needs strictly positive weights. The hard mask occurs in the global comparison only. |
| Adaptive reflection | Let different summands choose different lower tests, bound an entangled norm by product tests alone, or substitute an auxiliary lower bound in an upper recursion. | Each fails in general. Fix one test for all summands, lift a maximal-volume basis with the rank cost, then iterate the auxiliary variable. The latter recurrence has positive slack δ/6 + δ²/12. The estimate is qualitative. |
| Cut information | Copy one common bit many times. | The bound still permits perfect unconditional correlations. Only the information in fresh observations conditioned on both prefixes is limited. |
| Vector statement | Change a single sign in a uniform two-by-two product amplitude. | The probabilities remain product but the amplitude matrix acquires rank two. Section 12 instead estimates the signed vector remainder before normalization. This controls one prepared column in the same Hilbert space at each depth. |
| Large parameter | Apply the leaf estimate after summing over outputs without pairing the spoke weights, or extrapolate analyticity at zero to unit activity. | The naive center sum diverges. The first split must retain both copies of each spoke. Unit activity is reached by a separate uniform complex estimate only in the stated large-parameter regime. |

The recurrence counterexample in the code isolates the two inequalities alone. Even if the error sequence is required to be nonincreasing, the invalid elimination still fails. With zero remainder, take δ = 1, three successive errors all equal to 1 and auxiliary values 3 and 1. The two original comparisons hold, while the proposed bound on the third error would be 2/3. The manuscript instead bounds the next auxiliary term first.

## Two calculations worth checking by hand

**Angular estimate.** Let the selected weights obey wᵢ ≤ wⱼ and write M for the larger and L for the smaller selected dimension. For two independent uniform axes the probability of sin θ ≤ t is 1 − √(1 − t²) ≤ t². In the trace-weighted law each common intermediate dimension J carries total mass 1/m. If M < 2L, the dimensions below Lt cost at most Lt/m and the others cost at most (M/tm)t². If M ≥ 2L, use J ≥ M/2 directly. Integrating the resulting cap bound against the distribution of the clipped power costs 9L√wⱼ/m. Multiplying by the trace restores m and leaves a final factor wᵢ/√(wₖ wₗ) ≤ 1. The limiting angular configurations therefore do not require a positive lower bound on the angle.

**Vector normalization.** Let a be the prepared vector and b its zero-connector term. The triangle inequality gives ‖a−b‖ ≤ ε‖b‖. The reverse triangle inequality bounds the error in replacing the denominator by ‖b‖ by ε, so the normalized distance is at most 2ε. Counting probabilities differ in total variation by at most that distance. This argument does not identify a fixed product vector across depths and supplies no bound for a different input or for the full normalized operator.

## Remaining high-value review

1. Starting from the ordered all-outgoing simplex, independently reconstruct the real duals on the four paths and the two inner children of each sector, especially for odd labels. Verify that every factor on a shared trivalent channel is paired in the same basis used by the outer kernel. A sign depending on the three input loop labels would require revisiting H4 even if (P) survived.
2. Check the unshifted radial magnetic formula and compact-fiber normalization against an independent physical realization. In particular inspect the common normalization of the Gram vector and the tested leaf, angular reanchoring, and the scalar floor in Section 13. The numerical Fourier comparison in the supplement is a check of the stated formula, not of an external implementation.
3. Verify the full singular-sector comparison on the integrated tensor and the order of the limits in the regional lower bound. In the large-parameter theorem check the separate positive-center estimate at the first join and the denominator for complex activity. A failed large-parameter constant need not change the growth theorem.

## Independent checks for the relative gap and vacuum product

The [local estimate guide](estimates.md) maps the proof to the deterministic bounds. The numerical target 0.56 is a sufficient upper bound. It is neither an estimate of the optimum ratio nor a lower bound on a physical energy gap.

1. Reconstruct a weighted leaf in both directions with all channel copies. A positive witness for the squared matrix need not give the same unweighted row bound. Check the product of square roots before taking the global Schur estimate.
2. At a stopped disk verify that fixing the rim yields orthogonal blocks. A freely open channel would invalidate the two-incidence Cauchy argument. At a multiple parent with three active corners include center dimension one in the table excess.
3. Compare the old-vertex bound with a valence-three vertex. Dropping the extra corner powers before summation cannot justify the limit. The leading sign also needs the positive compression witness.
4. For the vacuum return retain every intermediate label. A prematurely inserted coarse projection can falsely give rank one. Test the routing rule at every ancestor, including the case of a new loop inside an empty parent.
5. The alternative growth argument in Section 14 requires identical ordered disk norms after relabeling. Section 7 provides the independent reflection route under H1–H3. A gap by itself supplies no uniform vacuum overlap.

R292's eight sampling events are absent from these proofs. The analytical inequalities and computer-assisted integral enclosures still require specialist review. Papers-repository revision `f6f19b7` preserves the previous conditional argument and the associated code. The prepared-loop, history and gluing questions are reserved for a separate manuscript.

## Literature and priority

The comparison in Section 1 covers fixed-label integrability, modified vertex weights, radiative corrections, transfer operators, cylindrical consistency, spin-net coarse graining, coupled semiclassical limits and reflection estimates. Searches used combinations of Lorentzian EPRL, growth rate, operator norm, cutoff removal, thermodynamic limit, refinement, transfer operator, spin-foam convergence, cylindrical consistency, renormalization and chessboard estimates. The bibliography gives the primary records. No exact match for the ordered-sphere joint log-rate theorem or the stated vacuum-vector estimate was identified in that search. This is a scoped assessment, not a proof of priority.

The closest points of comparison are [fixed-label integrability](https://arxiv.org/abs/1010.5384), [dimension-rescaled summability](https://arxiv.org/abs/1101.3294), [transfer operators](https://arxiv.org/abs/1209.4539), [cylindrical dynamics](https://arxiv.org/abs/1205.6127) and [structural limits of amplitudes](https://arxiv.org/abs/2603.16999). A competing theorem would need to be compared on the same geometry, weights, cutoff, boundary optimization and limiting quantity. No priority claim is made for standard angular averaging, state normalization, general reflection arguments or the information chain rule.

A further search covered Lorentzian EPRL transfer spectra, singular-value gaps under refinement, spin-foam transfer operators, coarse graining and projector constructions. [Dittrich, Hellmann and Kamiński](https://arxiv.org/abs/1209.4539) treat how boundary Hilbert spaces and simplicity constraints enter transfer operators. [Thiemann and Zipfel](https://arxiv.org/abs/1307.5885) analyze a transfer matrix in a proposed rigging-map construction. The present question concerns the first two singular values of a spatially refined ordered slab and its vacuum column in counting units. This limited search did not identify an identical uniform bound. It cannot establish priority.
