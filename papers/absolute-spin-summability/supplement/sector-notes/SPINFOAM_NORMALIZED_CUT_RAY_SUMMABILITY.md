# Normalized cut-ray tails with arbitrary boosts

For the single-simplex split in the connected patch, all 15 cut directions give absolutely summable **geometrically integrated** tails at the normalized vertex weights. This includes arbitrary simultaneous co-boosts and arbitrary mixtures of short and long active wedges. It is not an absolute bound on the unaveraged spin-and-group integrand. The essential cancellation is the local compact SU(2) average, before taking a modulus.

## Scope and result

Write the ten apex labels as \(n_f\), fix the exterior labels, and keep the old interior label in its bounded admissible range. In the normalized coherent group representation, after the wedge projective integrals have been turned into normalized matrix elements, the polynomial weight is degree four per apex face. Consider a cut increment \(d\in\{0,1\}^{10}\) with support \(s=4\) or \(s=6\). On the exact ray \(n=n_0+kd\), let \(\mathcal A_k\) be the interior geometric integral including this spin weight. Then the derived bound is

\[
|\mathcal A_k|
 \le C (1+k)^{-s/2}(1+\log(1+k))^{3s/2}.
\]

Thus the four-face and six-face powers are \(-2\) and \(-3\), respectively, up to logs. Constants may depend on the fixed exterior and offset labels, \(\gamma\), and the split complex, but not on \(k\) or on a boost cutoff. The argument also works on growing neighborhoods of the rays. The bounds below specify the size of those neighborhoods. Fixed-spin group integration is legitimate by the spin-uniform integrable vertex majorant. [Kamiński, fixed-spin Lorentzian graph integrability](https://arxiv.org/abs/1010.5384)

## Geometry and routing of the angular integrals

In each active daughter the large-spin wedges form one triangle or quadrilateral. Every active tetrahedron has two high-spin legs and two spectator legs. Each of the \(s\) growing apex faces passes through three daughters, giving \(3s\) active group incidences. Each of the \(E=3s/2\) shared active tetrahedra is counted twice. Gauge fix an inactive group in each child. For the numerical fixture this is already the fixed group.

Choose a fixed rapidity threshold \(R_*\ge\log24\). Partition the boost variables by whether each active relative rapidity is short or long. This partition is independent of the right SU(2) rotations. Fix the positive group representatives for the partly long children.

- At any node touching a long active wedge, select one of its half-link angular bounds. Integrating that node's rotation gives \(O(k^{-1})\), uniformly in its two ray directions. A long wedge can supply this bound to both endpoints since its two envelopes separate.
- The short arcs in a partly long cycle are paths ending at marked nodes. For each unmarked node choose one short edge toward a marked root and integrate rotations from the leaves. A short normalized wedge also gives \(O_{R_*}(k^{-1})\) under a free endpoint rotation. In its normalized projective representation the first overlap averages to \(2/(n+2)\), the projective integral of the second is at most \(C_{R_*}/(n+1)\), and the vertex factor \(n+1\) restores one of these powers. Hold all other variables in the wedge fixed. No short wedge is counted twice.

An all-short child has bounded relative active boosts, even when its common boost escapes. Factor the positive representative of an active anchor out of the active block, using Haar invariance. Near antipodal shared-ray pairs, the first and last active tetrahedra in the vertex order have two distinct projective targets. They break the alignment-incidence cycle. The mismatch map in the relative group and wedge projective variables has real rank \(4L\) at saturation, where \(L\) is the length of the active cycle. Fixing the common active group removes only variations in its exact symmetry. By compactness of the relative chart, the real part gives \(k^{-2L}\) for the raw projective integral, and the \(L\) normalized wedge factors leave \(k^{-L}\). The bound is uniform for coherent pairs in a fixed neighborhood of antipodal alignment. It does not require the common positive representative to be bounded.

In both cases the conditional angular or compact-relative estimate gains one inverse power of \(k\) for every active incidence. After integrating the chosen blocks at all children, the bound is \(C W k^{-3s}\) on the near-antipodal region, with \(W\) an integrable, spin-independent radial envelope for the remaining boost variables. In an all-short child compare the distances in the inactive wedges to those with the active group representatives collapsed to the anchor. The distances change by a bounded amount. The collapsed radial integral is bounded by the original full-vertex integrable majorant times a constant: thicken every relative coordinate in the collapsed cluster by a fixed ball of positive Haar volume. This uses the normalized group kernel and retains every crossing edge, including inactive ones. The same comparison retains a uniform exponential radial tail for a joint boost cutoff.

## The local projection restores the missing powers

At an excited tetrahedron the right rotation acts on the four coherent SU(2) states (using the equivalent dual representation on an oppositely oriented leg). Haar averaging is the invariant projector. If the spectator pair has total spin at most \(J_*\), only the total-spin \(\le J_*\) component of the high pair can contribute. The projection can be inserted on the high pair alone, prior to averaging. This is a local statement, independent of all other groups and rays. [Livine and Speziale, coherent intertwiner group average](https://arxiv.org/abs/0705.0674)

Let \(n_1,n_2\) be the high-pair doubled labels and \(\Delta=|\langle u,v\rangle|^2\) the squared overlap of their outward coherent spinors. Rotate the first to its highest magnetic state. In the second spin, the number \(q\) of excitations away from the opposite extremal state is binomial with parameters \(n_2,\Delta\). The pair's total magnetic number is \((n_1-n_2)/2+q\). In particular

\[
\|P_{\le J_*}(|j_1,u\rangle\otimes |j_2,v\rangle)\|^2
 \le \Pr\{q\le J_*-(n_1-n_2)/2\}.
\]

On a fixed-offset ray this gives a bound \(C e^{-c k\Delta}\) for the norm. No large-spin Clebsch–Gordan approximation is required. The bound on the matrix element after inserting the projection keeps each wedge operator norm. The two active legs at the selected tetrahedron are in different remaining wedge factors, so the linear functional on their tensor product has norm at most the product of the individual normalized operator norms. The spectator factors are still bounded by their own radial envelopes.

For fixed rays, choose the shared active tetrahedron with **largest** \(\Delta\) and apply the projection at one incidence. Other coordinates remain integrated in the same conditional amplitude as above. At an all-short child perform this projection using the free right rotation before any relative gauge simplification. Because the boost sector and its domain are right-rotation invariant, the projection is exact. This gives the second conditional bound \(C W \exp(-c k\max_e\Delta_e)\), also outside the near-antipodal region.

Split the ray integral at
\[
\max_e\Delta_e=C_1\frac{\log k}{k}.
\]
On the near side, the \(E\) antipodal widths supply \((C_1\log k/k)^E\) while the conditional angular estimate gives \(k^{-3s}\). The projective measure of each width is its upper cutoff: with one normalized ray fixed, the squared overlap of the other is uniform on \([0,1]\). Distinct tetrahedra have independent pairs before the amplitudes are applied. On the far side use the projection and take \(C_1\) large enough to give a smaller contribution. Multiplying by the degree-\(4s\) spin weight and integrating \(W\) gives the stated bound. This avoids spending the same suppression twice: the first estimate is conditional on **all** shared rays and the projection is a second upper bound on that same conditional amplitude, not an extra factor inserted into its modulus.

The argument treats all boost patterns, including several co-boosted children simultaneously. The older forest proof is still useful for direct absolute-integrand sectors; the extension here uses cancellation under a compact gauge average and does not assert absolute integrability of the unaveraged integrand.

## Growing tubes and limitations

Choose \(k\) to be one specified active apex label. Within a tube, let the other active labels differ from \(k\) by \(O(k^\eta)\) and all inactive apex labels be \(O(k^\eta)\). The angular bound still uses the lower active scale \(\asymp k\). The magnetic cutoff now grows as \(O(k^\eta)\), but applying the binomial Chernoff estimate at parameter 1 gives \(\Pr(q\le L)\le \exp(L-(1-e^{-1})n_2\Delta)\). Split the ray integral at \(C(k^\eta+\log k)/k\) instead. The new volume loss is \(k^{\eta E}\) (up to logs). The other nine apex labels give at most \(O(k^{9\eta})\) tuples at fixed \(k\). Spectator apex face weights add \(k^{4(10-s)\eta}\). A sufficient exponent range for absolute tube summability is therefore
\[
 \eta<\frac{s/2-1}{4(10-s)+3s/2+9}.
\]
This is \(\eta<1/39\) for a \(1+4\) cut and \(\eta<1/17\) for a \(2+3\) cut. It is a deliberately conservative bound. It covers growing transverse label neighborhoods, not general comparable-spin mixtures of rays. It does not settle the \(K_{2,3}\) or strict interior metric sectors, or prove finiteness of the full normalized state sum. The constants here are at fixed exterior labels and fixed refinement.

## Comparable pairs of cut directions

There is also a comparable-spin extension \(n=n_0+kd+\ell d'\) for two distinct cuts with \(k,\ell\asymp K\) and fixed offsets. It applies if at least one of the five daughters has a bounded relative active block. The common boost of that block need not be bounded. The other daughters may have arbitrary relative boosts. Here the bounded blocks are defined by declaring a daughter compact when none of its active wedges exceeds the fixed long threshold. Enlarging a compact block by a fixed additional distance only changes constants where the same power count applies.

The union of the two active graphs is connected in each daughter of this configuration. At a shared active tetrahedron, the two cuts may induce the same partition of the old triple, giving a pair of equal high-spin increments. Otherwise three faces grow, with the heavy increment exactly equal to the sum of the other two. At a triple, rotate the heavy coherent spinor to its highest magnetic state. The two lighter states have independent binomial excitations away from the opposite direction, and their sum must stay bounded after the SU(2) projection onto the spectator spin. This produces two antipodal widths instead of one. The Chernoff argument applies conditional on the heavy ray using the larger of the two defects, with \(n_i\asymp K\).

In a partly long daughter, mark the nodes touching a long edge and choose a short-edge forest rooted there, now in the connected union graph. This gives one inverse power per active group. In an all-short daughter, the compact-relative alignment bound can do better. To count it, group the incidences at each tetrahedron by distinct target lines in the ideal saturated normal pattern. The two light normals point opposite the heavy normal, and the half-wedge source introduces its dual as before. The incidence graph between projective wedge variables and these target slots has complex difference rank equal to its number of nodes minus its number of connected components. After the normalized wedge factors are restored, the inverse power is the number of slots minus the number of components. Near the ideal saturated pattern the same lower rank holds uniformly on saturation by compactness. If there are no saturated configurations there, use exponential damping instead. The common-group gauge again removes only symmetry directions of the alignment constraints.

The code enumerates all 105 distinct pairs. In the table \(s'\) is the union support, \(g\) the group powers before compact bonuses, and \(E'\) the number of independent projective widths recovered by the projection. The dyadic shell calculation uses degree \(4s'\) and two spin parameters, so its exponent is \(4s'+2-g-E'\).

| Union support \(s'\) | Cut pairs | \(g\) | \(E'\) | Shell exponent without compact bonus | Minimum gain from one compact child |
| --- | ---: | ---: | ---: | ---: | ---: |
| 7 | 30 | 18 | 12 | 0 | at least 1 |
| 8 | 45 | 20 | 14 | 0 | at least 1 |
| 9 | 30 | 20 | 17 | 1 | at least 2 |

Every nonempty selection of compact daughters in the audit gives a strict inverse power in the comparable dyadic sum, even after closure logarithms. This is a conditional two-parameter region of the normalized spin sum, not a count only on a single ray. If all five daughters have at least one long active wedge, the current bound has no strict decay in the comparable shell. In particular the table does not prove actual divergence at the uncovered exponents. Intermediate hierarchies in \(k/\ell\) outside the thin-tube estimates also remain open.

## Checks

    julia spinfoam_cut_ray_projection.jl
    julia test_spinfoam_cut_ray_projection.jl
    julia spinfoam_two_cut_sector.jl
    julia test_spinfoam_two_cut_sector.jl

The code checks every long/short pattern in the triangle and quadrilateral daughters of all 15 cuts. It also checks the coherent projection inequality against exact low-total-spin spectral projectors, including unequal high-spin offsets, and verifies the tube exponents independently.

For a numerical cross-check using a formulation independent of these coherent-integral bounds, the Lorentzian vertex study (`Dona-Fanizza-Sarno-Speziale-Numerical-Lorentzian-EPRL-1903.12624.pdf`) uses the representation and booster decomposition. The dipole-transition study (`Sarno-Speziale-Stagno-Two-Vertex-Dipoles-1801.03771.pdf`) provides examples of large-spin powers depending on face routing, but its nonsimplicial two-vertex complexes are not the split patch proved here. [Donà et al.](https://arxiv.org/abs/1903.12624) · [Sarno, Speziale and Stagno](https://arxiv.org/abs/1801.03771)
