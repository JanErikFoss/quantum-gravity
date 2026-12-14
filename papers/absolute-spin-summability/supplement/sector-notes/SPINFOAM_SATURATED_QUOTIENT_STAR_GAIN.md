# Pure active stars and saturated quotients above two thirds

In the fixed normalized Lorentzian EPRL split patch with bounded old spectators, let one edge have slow scale \(M\) and nine edges be comparable to \(k\). At each positive four-point quotient, keep fixed strict margins on the nonsaturated triangles. All selected quotient slacks may range independently through sufficiently small fixed normalized widths. The absolute geometrically integrated sum converges for
\[
                   M=O(k^\eta),\qquad \eta<1026/1525 .
\]
This sufficient rate is about \(0.67279\), just above two thirds. The [previous short-link estimate](SPINFOAM_SATURATED_QUOTIENT_SHORT_GAIN.md) stopped at about \(0.62075\). Neither estimate assumes Gram nonvanishing or bounds the common or relative boost distances.

## Replace the uniform tree average by four stars

The earlier radial packing put nearly full mass on the uniform 16-tree mixture on the four active nodes. Instead, put conditional weight \(1/4\) on the star at each active center and attach the inactive spectator as a leaf, uniformly among the four active nodes. An active edge belongs to exactly two of the four stars, so its mean usage is still \(1/2\). A spectator edge has the same mean usage as in the earlier 16-tree mixture. More precisely take mass \(p=1-4\epsilon\) on the active mixture, use the inactive-root star for the remaining \(1-p\), and use radial tree exponent \(2+\epsilon\) and radial capacity \(1-\epsilon\). The active expenditure per edge is \((2+\epsilon)p/2\); the spectator expenditure is \((2+\epsilon)(p/4+1-p)\). Both are strictly below \(1-\epsilon\) for sufficiently small fixed \(\epsilon>0\). Weighted Hölder gives the resulting gain up to an arbitrarily small power loss. The background graph integrability result is due to [Kamiński](https://arxiv.org/abs/1010.5384); the angular allocation here is specific to these spin-dependent windows.

In the mixed graph \(AB\) is slow, \(C,D\) are fast-triple centers, and the other five links are fast. A star at \(A\) or \(B\) uses the slow edge only as a radial leaf and has one fast relative polar annulus. A star at \(C\) or \(D\) has two fast polar annuli plus the third-angle restriction on the remaining relative azimuth. The two annulus sines are of the local tilt scale \(\alpha\). At fixed coherent rays the third-angle cosine window has width \(O(t(\alpha+t))\), so its azimuth measure is \(O(\sqrt{t/\alpha})\) at \(\alpha\gg t\), even at a turning point. This uses an internal azimuth at the star, not the right rotations already averaged at fixed boosts. Conditional on the active star center the tree radial integration separates, and the spectator leaf integrates independently.

For the mixed daughter write \(x,y\) for the two fast-triple rates, \(e=(\eta-1/2)_+\), and \(g=\max(r_i,r_j)/2\) for the slow azimuth contribution from the [previous lattice trade](SPINFOAM_SATURATED_QUOTIENT_SQUARE_ROOT.md#a-slow-rotation-constraint-with-a-compensating-integer-count). The fast-pair annuli contribute \(1-e\) where marked; the other annuli contribute \(1-x/2,1-y/2\) at their respective centers, each with two copies in its star. The third-angle gains are \(x/4,y/4\) at the latter centers. Including four conditional fast rotations gives mixed all-long power
\[
                  11/2-(3/16)(x+y)-e/2+g.
\]
The pure stars increase the total fast-pair angular-band mass from \(3/8\) to \(1/2\), and the third-angle mass per fast-triple center from \(1/16\) to \(1/4\). In fact a fast-pair node incurs a band, in the edge-balanced average, exactly in proportion to its probability of having only the slow edge at that node: mean fast degree is one and the relevant count is \((d_{\rm fast}-1)_+\). The total of those two isolation probabilities is at most \(1/2\), since it requires the slow edge and at most one of its endpoints can be a leaf of that type in a spanning tree. Likewise both possible fast-triple stars use the connecting edge \(CD\), so together carry at most \(1/2\). The pure stars attain both unweighted limits while preserving radial budgets.

For a wholly fast four-wall daughter the two mean annuli still give \(2-\sum s_i/4\), while the mean third-angle power is now \(\sum s_i/16\). The resulting complete all-long alternative is \(6+(5/16)\sum s_i\). With exactly two walls and two strict nodes, keep the previous annulus accounting and use only the third-angle benefit at the two strict centers. Those stars now have total mass \(1/2\), so the complete all-long power there is \(13/2+\sum s_i/4+1/8\). Neither replacement changes the short or diamond alternatives. The underlying short-match geometry follows [Barrett et al.](https://arxiv.org/html/0907.2440#S5.SS1).

## The near-straight triangle chooses the larger rate

In the direct mixed all-long estimate use \(m=\min(x,y)\), \(h=\max(x,y)\) and take this branch only if \(m>53/100\). On the audited interval \(\eta\le17/25\) the two pair-node angular widths are power-smaller than the fast-triple tilts, so a nearly straight angle in \(ACD\) or \(BCD\) can only occur at \(C\) or \(D\). If it occurs at \(C\), then
\[
                   \angle D \le \pi-\angle C
\]
by the hyperbolic triangle angle sum. The actual tilt lower bound at \(D\) and upper bound at \(C\) force the rate at \(C\) to be at least the rate at \(D\), up to constant-factor slack bin errors. The reverse holds when the near-straight vertex is \(D\). Thus the earlier radial penalty \((293/100)(1-s_{\rm root})\) must use the **larger** rate, not the smaller. The extra rotation and pair radii evaluate at the other, smaller rate. The strengthened direct alternative is
\[
                  6+(121/50)m-(293/100)(1-h)-(96/25)e+g.
\]
If both triangles are all small, retain the preceding direct root-at-larger-rate lower bound \(6+85/100+(203/100)h-(46/100)m-(96/25)e+g\). It dominates this near-straight branch since their difference is \((378/100)-(90/100)h-(288/100)m\ge0\). Keep the previous mixed compact, two-component and one-short-pair bounds. The dependence on \(r_i,r_j\) is still at most \(1/2\) per daughter, so the same monotone trade sets the worst envelope at \(r_i=\eta\).

## Exact endpoint

The shared-ray powers and lattice cuts within each quotient face are unchanged. Use the tree branch below \(m=53/100\), direct above it, and the weaker value at equality in the vertex audit. The wholly fast compact/diamond/singleton bounds stay as in the short-link proof. The exact envelope is negative for every mask at \(H=67/100\), with worst exponent \(-17/800\). It reaches zero at \(H=1026/1525\). The order cells in this interval have the same affine endpoint types, so convex interpolation gives a strict margin up to but excluding the zero. The extremal assignment has each duplicate pair at \(53/100,H\) and the unpaired wall at \(53/100\). This is the loss of margin of this piecewise-affine certificate, not a divergence or saddle claim.

Run the saturated quotient star-gain Julia test for the exact radial capacities, angular exposures and shell vertices. This is a fixed-patch result for one collapsing edge. Faster ratios, multiple nested collapses, consistent gluing and refinement, and low-energy physical dynamics are not concluded.
