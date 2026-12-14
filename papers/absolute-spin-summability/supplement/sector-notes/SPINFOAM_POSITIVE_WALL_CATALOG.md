# Every positive saturation stratum in a uniform thin label layer

Fix the same normalized Lorentzian EPRL split patch, with bounded old labels and ten apex doubled spins comparable to \(k\). Choose any subset of the ten old triples. In each selected triple one specified side can approach the sum of its other two, with signed slack \(O(k^\eta)\). Require the other triples to have a fixed normalized strictness margin. For **every** choice of subset, with no Gram assumption and arbitrary common and relative boosts, the sum of absolute geometrically integrated coefficients in this layer converges if
\[
                  0\le \eta < \frac1{61}.
\]
The sector with no selected triples is the strict interior already covered. For one or two selections the [horospherical wall estimate](SPINFOAM_HOROSPHERICAL_WALL_CLUSTERS.md) gives wider ranges. This note supplies the cases of three or more, including simultaneous saturation of all ten triples. The statement is uniform for each fixed comparable-label range and strictness margin, not as an additional unsaturated triple approaches a wall at an intermediate rate.

## Daughter with three wall nodes and one strict node

As in the [two-wall bounded-relative obstruction](SPINFOAM_TWO_TRIANGLE_WALLS.md), two adjacent saturated nodes force all transported active bivectors of a stationary bounded daughter onto a line. The remaining strict node makes that impossible. The proof is unchanged when the third node is saturated too. The bounded-relative sector has rapid decay by compact nonstationarity, leaving the unrestricted common boost in the integrable spectator envelope. [Barrett et al., saturation, orientation matching and closure](https://arxiv.org/html/0907.2440#S4.SS2)

Call the strict node \(D\) and the wall nodes \(A_i\), \(i=1,2,3\). Mark active edges short or long using the same fixed threshold and smooth decomposition as before. Work inside the closure and long-pole windows after discarding the corresponding rapid tails. If no wall node is isolated in the short graph, either it is connected or \(D\) is outside a short component of size at least two. In the latter case its angles to two nodes of the bounded component would collapse if it escaped, contradicting strictness and bounding its distance. If exactly two wall nodes are isolated, the remaining wall node has a short edge to \(D\). If only one wall node is isolated, the three other nodes are either in a connected short component, or the remaining two wall nodes form a short pair outside \(D\). In both cases \(D\) is a bounded distance from a wall node that is not isolated, by the same strict-node angle test in the second case. Use the [one-link null obstruction](SPINFOAM_NULL_BRIDGE_TWO_WALLS.md#the-one-isolated-node-remainder-is-rapidly-suppressed) on that bounded wall-to-strict link. If an isolated wall node escapes from the bounded link, both ends see the same ideal ray along its long edges, and the short link cannot be maximum-modulus and projectively stationary. It suffices to vary its own projective spinor, keeping all other links frozen. This proof does not require the fourth node to be bounded relative to that link. If none of the isolated nodes escapes the bounded link, the whole region is relatively bounded and already controlled. Hence the only polynomial contribution for three wall nodes has all three isolated and, in particular, all six active edges long. The finite list of short graphs is checked in the test.

Gauge-fix the **group** at \(D\) to the identity, now integrating the former inactive root \(E\). The three long incidence windows at \(D\) each constrain one independent spherical boost direction of an \(A_i\) to area \(O(k^{-1}\log k)\). At each \(A_i\) at least one long incidence gives another factor of this size from its right rotation. That is six angular powers conditional on the radial variables, not three rotations at the fixed node. In the contributing windows all direction pairs at \(D\) have a uniform sine floor by strict closure, and all direction pairs at each \(A_i\) are collinear projectively within angle \(O(\sqrt{(k^\eta+\log k)/k})\) by magnetic saturation. For \(r_i=r_{D A_i}\), the hyperbolic sine law in \(D A_i A_j\) and \(r_{ij}\le r_i+r_j\) imply
\[
      r_i\ \ge\ \tfrac12(1-\eta)\log k-O(\log\log k) .
\]
The angle law at \(D\) also gives \(r_{ij}\ge r_i+r_j-O(1)\). The six active radial factors with exponent \(a=99/100\) thus give \(\exp(-3a\sum_i r_i)\) up to constants.

To integrate the remaining node \(E\), write \(q=r_{DE}\) and \(p_i=r_{EA_i}\). At most one of the three separated directions of the \(A_i\) at \(D\) is close to the direction of \(E\). The other two have \(p_i\ge r_i+q-O(1)\) by the cosine law, and the third always has \(p_i\ge r_i-q\). Hence \(\sum p_i\ge\sum r_i+q-O(1)\), while the opposite triangle inequality gives \(\sum p_i\ge3q-\sum r_i\). Split the spectator radial weight into \(a-\delta\) and \(\delta\), \(\delta=1/50\), to obtain
\[
      a(q+\textstyle\sum p_i)\ge(a-2\delta)\textstyle\sum r_i+(2a+2\delta)q-O(1).
\]
Since \(2a+2\delta>2\), the \(E\) integration preserves the displayed radial weights on the three walls. After the Haar radial volume at each wall, the remaining exponent per \(r_i\) is \(4a-2\delta-2=48/25\). Integrating from their logarithmic lower bounds gives \(k^{-(72/25)(1-\eta)}\), up to logs. The conditional daughter power from its full boost and rotation integral is thus **\(6+(72/25)(1-\eta)\)**. No boost-tree angular gain is also used for the restricted three spherical directions. [Kamiński, hyperbolic graph integrability](https://arxiv.org/abs/1010.5384)

## Daughter with four wall nodes

In a bounded-relative chart fix all coherent rays. At any maximum-modulus stationary point at exact saturation all six matched bivectors are proportional. With the rays fixed, a linearized group variation preserves matching only if the difference of the two infinitesimal left generators lies in the common centralizer, of real dimension two. Fixing the common left gauge leaves at most six such real directions on three groups. Wedge variations are fixed by linearized saturation. Therefore in the 30 real relative-group and projective integration coordinates the Hessian has transverse rank at least 24. As in the [fixed-ray estimate](SPINFOAM_SINGLE_TRIANGLE_WALL.md#fixed-shared-ray-estimates-inside-a-daughter), the negative-semidefinite real part promotes the real-kernel count to the complex rank statement, and the partial-gradient bound applies uniformly to small wall slacks and to parameters with no stationary point. Restoring the six normalized wedge prefactors gives \(k^{-6}\). The common boost is handled by the fixed-spin envelope.

If the short graph is disconnected with an isolated node, use its usual three-long-axis star and retain all four conditional polar-rotation integrations. In the thin layer the gain beyond the four rotations is \(\frac9{10}(1-\eta)\) from the two projective caps and the star-tree mass \(9/20\). If the disconnected short graph has no isolated node, it consists of two short pairs with all four cross-edges long. There is a different exact tree packing for this case. For pairs \(12\) and \(34\), take the tree with edges \(13,23,24,45\) at mass \(3/5\), and the tree \(12,34,15,35\) at mass \(2/5\). Average each over exchange of the pairs and of the labels within them. The first family contains a three-cross-edge path starting from one endpoint adjacent to the inactive root 5. Its two interior angles are integrated as nested tree-child caps in order from the far leaf. This gives two independent spherical caps. Each cross edge uses probability \(9/20\), each short-pair edge \(2/5\), and each root edge \(7/20\), so with tree exponent \(51/25\) the radial capacity remains below \(99/100\). Weighted Hölder gives gain \(\frac65(1-\eta)\) beyond the four rotations. Thus all fully saturated daughters admit at least **\(4+\frac9{10}(1-\eta)\)** conditional inverse powers in the thin layer. This is the weakest daughter type in the catalog. Both boost estimates are on geometric integrals, not factorwise claims about the spin-lattice sum.

## Integer slices for all masks of the ten triples

For each wall triple use its signed slack as an integer linear form in the ten doubled labels. Its support is its three edges, with coefficients \(\pm1\). A subset of these rows is peelable when one row has an edge private to it and the same is true after successively removing rows. Selecting those private edges in order gives a triangular minor with diagonal \(\pm1\), for **any choice of heavy side**. If a pattern contains a peelable subset of \(r\) rows, then \(r\) edge labels can be determined from the others and their respective \(O(k^\eta)\) slack intervals. Therefore its shell contains \(O(k^{10-r+r\eta})\) integer tuples irrespective of parity or other admissibility conditions. Take the maximum peelable size by recursion over submasks. The enumeration includes even infeasible saturation patterns, making it a conservative estimate without any assumption on realizability in the five-point metric cone.

Let \(m\) be the number of wall triples and \(w_i\) the wall count of each daughter, with \(\sum_i w_i=2m\). The closure-volume estimate is \(k^{-15-m(1/2-2\eta)}\) up to logs for \(\eta<1/4\). It acts on the shared rays, whereas the daughter estimates are conditional on the closure-localized rays, so it can be multiplied once with those estimates. The geometric inverse-power budget for \(w=0,1,2,3,4\) is, respectively,
\[
    d_w=\left(8,\ 6+\frac{24}{25}x,\ 5+\left(\frac9{10}+\frac{1111}{2500}\right)x,\
              6+\frac{72}{25}x,\ 4+\frac9{10}x\right),\qquad x=1-\eta.
\]
The entries for one and two wall nodes are the [horospherical cluster](SPINFOAM_HOROSPHERICAL_WALL_CLUSTERS.md) and [null-bridge two-isolation](SPINFOAM_NULL_BRIDGE_TWO_WALLS.md) estimates. For each mask the normalized dyadic shell exponent is therefore
\[
    40-\sum_i d_{w_i}-15-m(1/2-2\eta) +10-r(1-\eta).
\]

| Saturated triples \(m\) | Largest shell exponent at bounded slack |
| ---: | ---: |
| 3 | -3.6844 |
| 4 | -2.7400 |
| 5 | -3.0088 |
| 6 | -3.2776 |
| 7 | -2.3332 |
| 8 | -8.9044 |
| 9 | -7.9600 |
| 10 | -0.5000 |

For \(m=10\) the peelable size is six and the slope in \(\eta\) is \(61/2\), giving the common threshold. For \(3\le m\le9\), an exact rational enumeration gives a shell exponent at most \(-1\) even at \(\eta=1/61\). The logarithmic factors are harmless strictly below the common threshold. The fully saturated sector's small margin is why an all-short estimate or simple angular-pair bound alone does not settle this catalog.

Reproduce the rational budgets over all \(2^{10}\) masks, graph reductions, path-tree packing and radial geometry with `julia test_spinfoam_positive_wall_catalog.jl`. This now covers a fixed-margin interior and sufficiently thin growing layers of **every positive saturation pattern**. Intermediate rates in which different triangle slacks shrink at different speeds, and regimes where some apex labels are not comparable to \(k\), remain outside the result. Passing these estimates on this patch is not a claim about physical gluing, refinement, or the low-energy limit.
