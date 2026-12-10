# Boost-axis localization closes the comparable two-cut sectors

This note applies to the normalized coherent group representation of the fixed Lorentzian split patch. It uses the geometric integral with the compact group projection performed before taking its modulus. It does not assert absolute convergence of the original unaveraged integrand, or of all interior spins summed together.

**Results.** The 105 comparable two-cut sectors are summable with arbitrary boosts, including the case where no daughter's active tetrahedra have bounded relative boosts. The same hyperbolic angle estimate and a different projection at one tetrahedron give summability along all ten non-cut \(K_{2,3}\) extreme rays. Together with the preceding cut-ray result, this covers all 25 exact extreme rays, plus thin growing tubes around them and comparable two-cut sheets.

## A uniform angular cost in the boost geometry

Use \(g_i=H_i U_i\), with \(H_i\) the positive \(\mathrm{SL}(2,\mathbb C)/\mathrm{SU}(2)\) representative. The left singular axis of \(H_i^{-1}H_j\) is the direction from \(H_i\) to \(H_j\) in the hyperbolic tangent sphere at \(H_i\). In the defining spinor representation \(H_i^{-1}H_j^2H_i^{-1}\) decomposes into \(\cosh r_{ij}\) times the identity and \(\sinh r_{ij}\) times that unit tangent vector contracted with the Pauli matrices. This verifies the angle identity independently of the coherent-ray phase convention. [Kamiński, hyperbolic boost representatives and distance](https://arxiv.org/abs/1010.5384)

Take a smooth short/long partition on each active relative rapidity, constant near zero. Each short edge has uniformly bounded length. Each long edge lies above the threshold used in the magnetic angular envelope. If the short graph of a daughter is connected, the whole active block is a bounded relative cluster. Otherwise a **witness** is a tetrahedron with two incident long edges. Let \(\theta\) be the angle between their boost directions. If the two corresponding outward coherent rays are projectively close, the same right rotation cannot place them near both pole axes unless the axes agree up to reversal with comparable accuracy.

More precisely, for spin labels comparable to \(k\), a long half-wedge envelope outside angular error \(C\sqrt{\log k/k}\) decays faster than any desired inverse power of \(k\) by making \(C\) large. When two outward normals are within \(O(\sqrt{\log k/k})\) of being collinear, the two long edges therefore force
\[
  1-|\cos\theta| \ \lesssim\ \log k/k.
\]
Split the envelope into two fixed positive powers. Use one part for the off-angle penalty and the other to keep the previous conditional angular estimate; a fixed power of the envelope still gives \(O(k^{-1})\) under the free rotation. For a pair at a fixed angle strictly between 0 and \(\pi\), the condition is instead a band in \(\cos\theta\) of width \(O(\sqrt{\log k/k})\).

The required angular measure can be extracted without fixing the relative boosts. Use the normalized-wedge majorant \(C e^{-0.99 r}\) on every edge of \(K_5\). The rational certificate in \`spinfoam_boost_angle_certificate.jl\` forms a convex combination of spanning-tree exponents of size \(51/25>2\). A fraction \(9/20\) of the trees contains **both** marked edges of the prescribed angle, and no edge uses more than its available \(0.99\) weight. The unused weight on every edge is at least \(9/125\). Integrate each tree in hyperbolic polar coordinates. On a cap tree, at least one marked edge can be integrated as a child edge conditional on the other direction. The allowed sphere fraction is \(O(\log k/k)\) for a cap pair and \(O(\sqrt{\log k/k})\) for a nondegenerate band. Hölder therefore yields extra powers \(k^{-9/20}\) and \(k^{-9/40}\), up to logs. The unused edge weight also permits a small uniform exponential cutoff remainder in the maximum root distance. No common-boost ansatz is imposed.

## Full comparable two-cut sectors

Let both cut coefficients be comparable to \(k\), with fixed label offsets. The local SU(2) projection from the previous note imposes the antipodal widths. At a two-legged active tetrahedron it imposes one width; at a saturated three-legged tetrahedron it imposes two, with both light rays close to the antipode of the heavy one. Off those widths one can use the exponential projection estimate with the largest defect and keep the radial majorant. On the near region the conditional angular routing still gives its original powers. The angular cap is imposed before integrating the hyperbolic variables and depends only on boosts, not on the shared rays. Thus the cap-trees do not count the earlier ray or rotation integrals a second time.

For each active graph, the certificate tests **every** allowed short/long marking. It checks whether a disconnected short graph always has a vertex incident to two long edges. The counts of qualifying daughters and the resulting dyadic powers below use the actual ordered tetrahedra of the split patch.

| Union support | Pairs | Previous power with no compact child | Guaranteed cap daughters | Improved dyadic power |
| ---: | ---: | ---: | ---: | ---: |
| 7 | 30 | 0 | 5 | \(-9/4\) |
| 8 | 45 | 0 | 4 | \(-9/5\) |
| 9 | 30 | 1 | 5 | \(-5/4\) |

If any active short graph is connected, the earlier compact-relative argument for one bounded daughter applies. Otherwise take the indicated cap gain at the qualifying daughters. The independent boost integrals multiply their gains. All 105 comparable pairs are therefore summable for arbitrary simultaneous boosts at normalized weights.

The same count permits a growing tube around each comparable two-cut sheet. Choose two apex label coordinates giving an invertible \(2\times2\) cut matrix (its determinant is \(\pm1\)). Bound the other eight coordinate offsets by \(O(k^\eta)\). There are \(O(k^{8\eta})\) extra offsets in each slice. Spectator dimensions cost \(4(10-s)\eta\), closure widths cost \(E\eta\), and in the disconnected case the cap gains are multiplied by \(1-\eta\). In the compact case there is no cap penalty. The budget yields a common safe range \(\eta<1/32\), at fixed comparability \(c<k/\ell<C\). This is not a bound for the multirate crossover between comparable sheets and one-ray tubes.

## The ten non-cut exact rays

For the graph metric of \(K_{2,3}\), all ten apex faces grow. Nine shared tetrahedra have a saturated heavy/light/light triangle and one has the strict equilateral high-spin triangle. Three active daughters have only saturated tetrahedra, and two contain the strict tetrahedron. Every active daughter has a \(K_4\) wedge graph.

### Closure on a strict triple

The local SU(2) average projects the three high legs to total spin at most the fixed spectator spin \(J_*\). For unit normals \(u_i\) and doubled labels \(n_i\), choose the magnetic axis parallel to \(\sum_i n_i u_i\). A coherent spin \(n_i/2\) gives \(n_i\) independent spin-\(\tfrac12\) magnetic trials. The norm of the low-total-spin projection is therefore bounded by
\[
\exp\!\left[-\frac{\big(\|\sum_i n_i u_i\|/2-J_*\big)_+^2}{\sum_i n_i}\right]
\]
by Hoeffding. For the equilateral normalized weights, this localizes \(\|u_1+u_2+u_3\|\) to \(O(\sqrt{\log k/k})\), up to fixed offsets in the doubled labels. Three independent unit vectors have probability \(t^3/6\) of satisfying \(\|u_1+u_2+u_3\|\le t\), for \(t\le1\). Indeed \(|u_1+u_2|\) has density \(r/2\), and for \(1-t\le r\le1+t\) the last direction has cap fraction \([t^2-(r-1)^2]/(4r)\). This gives \(k^{-3/2}\) up to logs. Every pair of normals then has scalar product near \(-1/2\), so a witness at this tetrahedron uses the nondegenerate angle band rather than a cap pair.

On the nine saturated tetrahedra the previous high-triplet magnetic cutoff gives two antipodal widths each. As before the projector can be inserted at the site of the largest violation and yields a second bound on the same angularly integrated amplitude. Splitting ray integration at the appropriate widths is legitimate without multiplying two bounds on the same spin variables.

### Compact and noncompact boosts on the non-cut rays

If the short graph is connected in a daughter, its relative active block is compact. On these rays each of the five active daughters has the saturated-bivector sign obstruction proved in the [mixed stationary sector audit](SPINFOAM_MIXED_NORMALIZED_TAIL.md). There is no finite point with Cauchy saturation, closure, and projective stationarity. Localize using smooth rapidity cutoffs, not sharp relative boundaries. On a compact relative block, regions with a fixed negative real part give exponential suppression; on the rest the nonzero gradient gives arbitrarily many integrations by parts. This applies with all ray directions held as compact parameters, by the uniform exclusion of stationary points at maximum modulus. The common boost can remain unbounded. Derivatives in compact relative coordinates hit only bounded-spin spectator matrix elements on the crossing wedges. A fixed number of Lie derivatives of finite \(K\)-type vectors lies in finitely many \(K\)-types, so these terms still obey the fixed-spin exponential radial majorant. The collapsed comparison with the full radial tree integral then retains an integrable envelope. [Kamiński, finite \(K\)-type coefficient estimate, Eq. 2.6](https://arxiv.org/pdf/1010.5384#page=5)

Otherwise every active \(K_4\) daughter has a double-long witness. In three daughters a cap pair is guaranteed. In the remaining two a witness may be at the strict tetrahedron, so budget only a band. Combining all pieces gives the exact fixed-ray powers:

| Suppression or cost | Power in \(k\), omitting logs |
| --- | ---: |
| Group angular integrals, \(4\) per daughter | \(-20\) |
| Nine saturated and one strict shared tetrahedron | \(-18-3/2\) |
| Three cap pairs and two bands with fraction \(9/20\) | \(-9/5\) |
| Normalized coherent-group spin weight | \(+40\) |
| **Per ray label** | **\(-13/10\)** |

This gives an absolutely summable series of the geometrically integrated coefficients on every \(K_{2,3}\) ray. It includes arbitrary simultaneous boosts. It is not a pointwise modulus bound on the unaveraged integrand, nor an unconditional bound on a full-dimensional neighborhood of these rays.

## Tubes and next gap

Allow other labels within \(O(k^\eta)\) of their exact cut-pair or non-cut ray increments. Choose the large coordinates from independent rows of the integer directions. The projection argument can tolerate \(O(k^\eta)\) errors at saturated triangles, changing their width scale to \((\log k+k^\eta)/k\). The cap gains are reduced by a factor \(1-\eta\); a strict band retains its power for \(\eta<1/2\). Comparable two-cut sheets have eight offset coordinates; the incidence and weight budget gives a common sufficient range \(\eta<1/32\). For the non-cut rays, fixing one cross-part label determines \(k\) and leaves nine offset coordinates. The total power loss is \((9+18+3\cdot9/20)\eta\), giving \(\eta<2/189\). In the compact non-cut block the no-stationary estimate is uniform for sufficiently small variations of the normalized ray by continuity.

These results do not control arbitrary combinations of three or more comparable directions, hierarchy regions outside the ray and pair tubes, or the full strict interior of the normalized metric cone. In particular, absolute summability along all extreme rays does not imply summability over an integer cone. The natural next test is to combine the boost-axis constraint with the higher-rank strict-tetrahedron shape equations in those higher-dimensional sectors.

## Reproduce

    julia spinfoam_boost_angle_certificate.jl
    julia spinfoam_noncut_boost_sector.jl
    julia test_spinfoam_boost_angle_certificate.jl
