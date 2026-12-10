# Fixed-boundary absolute spin summability for the split patch

The normalized Lorentzian EPRL single-simplex split patch has an absolutely summable internal spin series at fixed exterior data and with the old internal label in its bounded admissible range. The terms of the series are the **geometrically integrated** amplitudes at fixed spins. This is not an assertion that the sum of the absolute values of the unaveraged group and spin integrand is finite. It also supplies no bound uniform in arbitrary exterior labels or in the number of refinements.

## Cover of the normalized label directions

Normalize the ten apex labels by their largest label $k$. At an unbounded sequence, a subsequence of normalized labels converges to a symmetric nonnegative distance table on the five old vertices. The bounded contributions of the other labels vanish after division by $k$. Admissibility then gives the triangle inequalities. This is a pseudometric, so the zero distances define clusters and the quotient distance between distinct clusters is positive. At least two quotient points survive, because a normalized edge attains one. The set of possible normalized limiting pseudometrics is compact.

The fixed-width sector estimates give open neighborhoods in this direction space. For a positive quotient, margins for strictly positive edges and strictly nondegenerate triangles are chosen locally around that quotient. Saturated triangles use the independently varying wall widths. The list of neighborhoods is

- Five distinct points, from [whole comparable-spin summability](SPINFOAM_COMPARABLE_SPIN_SUMMABILITY.md).
- Four distinct points, from the [one-collapsed-edge endpoint](SPINFOAM_SATURATED_QUOTIENT_ENDPOINT.md).
- Three distinct points with a strict triangle, from the [strict collapsed quotient bounds](SPINFOAM_STRICT_TRIPLE_FULL_WIDTH.md) and the linked strict two-pair result. Saturated triangles use the [saturated three-point fixed-width estimate](SPINFOAM_SATURATED_THREE_POINT_FULL_WIDTH.md).
- Two distinct points, of shape `3+2` or `4+1`. These use the [3+2 full-width proof](SPINFOAM_CUT_FULL_WIDTH_32.md) and the [4+1 full-width proof](SPINFOAM_CUT_FULL_WIDTH_41.md).

In the last two shapes all internal slow labels can vary through the corresponding fixed normalized widths. A condition such as a common rate strictly below one would not give a neighborhood and would not suffice for this argument. The conditional geometric estimates use the fixed-spin integrable radial envelope and the shared compact projection where needed, before taking an absolute value. General fixed-spin background is in [Kamiński](https://arxiv.org/abs/1010.5384).

## Pass from local sectors to the spin sum

Extract a finite subcover of the compact set of limiting pseudometrics. All sufficiently large admissible shells lie in that subcover; otherwise an unbounded sequence outside the open union would have an admissible limiting direction outside it. Each selected neighborhood has a summable dyadic bound for the sum of the absolute geometrically integrated amplitudes in its sector. Take the sum of these finitely many tails. Bounded shells contain finitely many spins, with their geometric integrals already controlled by the spin-uniform fixed-spin envelope. This concludes the fixed-patch absolute spin summability assertion.

The claim is specific to this fixed normalization, bounded old labels and fixed exterior data. It does not establish a uniform gluing norm, a refinement fixed point, a physical Hilbert space, or recovery of the low-energy observables. Independent review of the conditional transport estimates and this cover is still needed. The unbounded edge-star calculation (`SPINFOAM_UNBOUNDED_EDGE_STAR_GLUE.md`) now covers full gluing for an unrefined edge star and selected tubes after splitting one parent, but not the full split-star spin sum.
