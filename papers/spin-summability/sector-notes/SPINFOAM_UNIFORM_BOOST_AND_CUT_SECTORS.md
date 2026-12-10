# Uniform boost tails and summable noncompact cut-ray sectors

The two-face marginal factor does not describe the full radial tail of a bounded relative cluster of tetrahedra. The remaining crossing faces supply exponential damping, uniform in all doubled spins. Combined with an angular estimate, the same method proves summability of some joint spin-and-boost sectors in the normalized coherent model. It still does not control all spin directions and all relative-boost hierarchies at once.

## Spin-uniform bound for a normalized wedge

Write \(r\) for the hyperbolic rapidity, \(n=2j\), \(h=0,\ldots,n\) for the magnetic index, and \(\rho=\gamma n/2\). The normalized beta representation gives a gamma-zero majorant for the modulus. Substituting \(t/(1-t)=e^r e^x\) in that majorant gives the exact normalized expectation

\[
 \frac{\int_0^\infty \cosh(mx)(\cosh r+\cosh x)^{-N}\,dx}
      {\int_0^\infty \cosh(mx)(1+\cosh x)^{-N}\,dx},
 \qquad N=1+n/2,\quad m=|n/2-h|.
\]

The ratio of the integrands without \(\cosh(mx)\) is an increasing function of \(x\ge0\). Increasing \(m\) tilts the normalized measure toward larger \(x\), since \(\cosh(m_2x)/\cosh(m_1x)\) is nondecreasing for \(m_2\ge m_1\ge0\). Thus the modulus is bounded by the gamma-zero extremal magnetic coefficient. For \(n\ge1\) the latter is at most \(2(1+1/n)e^{-r}\). For \(n=0\) it is exactly \(r/\sinh r\). The unitary polar rotations and \(K\)-type compression preserve the operator-norm bound, so the estimate applies to every pair of unit coherent rays. This complements fixed-label graph integrability with an explicit spin-independent majorant in this normalization. [Kamiński, integrability of three-edge-connected Lorentzian spin networks](https://arxiv.org/abs/1010.5384)

There is a sharper magnetic estimate away from the endpoints. Put \(m=\min(h,n-h)\) in this next estimate. When \(2m<n\), replacing \(1-t+t e^{-2r}\) by \(1-t\) in the beta integral leaves the ratio
\[
 C_{n,m}=\frac{\Gamma(n+2)\Gamma(n/2-m)}
                {\Gamma(n-m+1)\Gamma(n/2+1)}.
\]
It decreases with \(n\) at fixed \(m\), by writing it as the extremal \(C_{n,0}\) times a product of the factors \((n-j+1)/(n/2-j)\) for \(1\le j\le m\). At \(n=2m+1\) it equals \(4^{m+1}\). At the even central index the remaining bound is \((2m+1)\binom{2m}{m}\, e^{-(m+1)r}2r/(1-e^{-2r})\), with the binomial factor bounded by \(12^m\). Together these imply, for \(q=12e^{-r}<1\), a bound by \(C(r)q^m\) with \(C(r)=4e^{-r}2r/(1-e^{-2r})\).

For a coherent ray with pole probability \(p\), the magnetic probabilities form a binomial law. Cauchy–Schwarz in the magnetic sum gives separate input and output envelopes, with each angular factor bounded by
\[
\big[(1-p+pq)^n+(p+(1-p)q)^n\big]^{1/2}.
\]
A free unitary rotation or a free projective ray makes \(p\) uniform on \([0,1]\). Bounding the square root of the sum by the sum of square roots gives angular mass at most \(4/((n+2)(1-q))\); the absolute operator bound may be smaller. The half-link envelope integrates to \(O((n+1)^{-1})\) when \(r\ge\log24\). The numerical magnetic scan covers spins up to \(n=2048\), and the angular formula was evaluated through \(n=4096\).

## Uniform boost-radius tail at an entire vertex

Fix one vertex group. In the polar decomposition \(g_i=H_i U_i\), the relative rapidities are hyperbolic distances between the five positive representatives \(H_i\), independent of the rotations \(U_i\). Absorb the polynomial in the uniform magnetic bound into a constant times \(e^{-\alpha r}\) with \(\alpha=99/100\).

To take a moment of the distance \(d_{12}\) from the fixed node to a far one, allocate \(29/30\) of its edge exponent to the direct path, and \(11/90\) to each of the three length-two paths. The triangle inequality buys an exponential moment of order \(4/3\). The exact remaining edge coefficients dominate a convex combination of spanning trees with tree exponent \(51/25>2\). The two tree shapes in the certificate have two and three endpoint-to-middle edges respectively and no direct endpoint edge, with weights \(9/20\) and \(11/20\) after symmetrizing. For example the used capacity is \(867/1000<781/900\) on each bridge and \(493/500<99/100\) on each middle edge. Hölder's inequality reduces the integral to tree integrals, each of which is finite by integrating the hyperbolic leaves. This proves
\[
\int_{\max_i d_{1i}>R}\prod_{\{a,b\}}|\text{normalized wedge}_{ab}|\,\prod_{i=2}^5 dg_i
\le C e^{-4R/3},
\]
uniformly in the ten spins and the unit coherent rays. The constant is a proof bound, not a useful numerical prefactor. At finitely many glued vertices the same estimate applies to the union of their boost tails, conditional on the unit gluing rays.

For a finite spin cutoff \(\Lambda\) on this patch, the normalized coherent-ray representation after the vertex-spinor integrals has face and gluing weight degree 4 per apex spin. A crude global estimate is \(C(1+\Lambda)^{50}e^{-4R/3}\). Thus \(R>(37.5+\delta)\log(1+\Lambda)\) makes the omitted boost remainder vanish on that diagonal, for any \(\delta>0\). This does **not** establish that the spin-cutoff amplitude converges. It says that this joint removal schedule does not itself lose an extra boost-tail contribution.

## Fixed relative clusters in the glued fixture

The cut \(1+4\) mixed fixture gives an explicit sign-and-ray assignment in the split simplex. A common left boost is applied to a subset of tetrahedra in one child, while all relative transforms in the subset stay fixed and all other groups are unitary. The aperture uses doubled labels \(n_0=2\) plus cut increments \(k=16,64\); the fixed finite label is a test assignment, not the large background label of the near-geometric run. The reported slopes are log modulus per unit rapidity between 6 and 8, after multiplying by the radial Haar factor. Internal edges of the moving cluster are independent of the boost.

| Moving cluster | Crossing faces | Large-spin crossing faces | Large-spin factors only | All crossing factors |
| --- | ---: | ---: | ---: | ---: |
| One active tetrahedron | 4 | 2 | \(+0.00001\) | \(-1.976\) |
| Two active tetrahedra | 6 | 2 | \(+0.00001\) | \(-3.941\) |
| Entire active triangle | 6 | 0 | \(+2.00001\) | \(-3.919\) |
| All four unfixed tetrahedra | 4 | 0 | \(+2.00001\) | \(-1.928\) |

The two omitted finite faces cure the original isolated marginal factor. More generally a bounded relative cluster of size \(s\) has \(s(5-s)\) crossing edges, each with rapidity \(r+O(1)\). The rigorous bound is \({\rm poly}(r)e^{-[s(5-s)-2]r}\), independent of the labels. When the active triangle moves together, none of its three large-spin wedges crosses the cut. A radial bound in that region alone therefore does not gain inverse powers of spin.

## Angular forest for joint spin and boost growth

Along an exact cut ray with \(s=4\) or \(6\) growing apex labels, each crossed internal tetrahedron has two such faces. At fixed boosts its angular variables are two independent polar rotations (one at each adjacent vertex) and two shared projective rays. The long-wedge endpoint envelopes form a subgraph of \(K_{2,2}\) on these four variables. Select a forest of its available links. Successively integrating leaves costs \(C/(1+k)\) per retained link when the long wedge is on the growing cut ray. This avoids counting the same angular comparison twice. The radial majorant remains unchanged and can still carry the uniform \(e^{-4R/3}\) boost tail. Both polar rotations are free at the tetrahedra used by the certificates.

There are \(3s/2\) such tetrahedra. If all active wedges are long, each link graph contributes three angular powers and the total spin gain is \(g=9s/2\). After the \((1+k)^{4s}\) normalized weights, the ray summand is \(O(k^{-2})\) for \(s=4\) and \(O(k^{-3})\) for \(s=6\). On a region with some short active wedges, the same argument works whenever the remaining forest count satisfies \(g\ge4s+2\), giving cutoff remainders \(O(K^{4s-g+1} e^{-4R/3})\) with both a spin-tail cutoff \(K\) and a boost-tail cutoff \(R\).

The mask audit uses the actual incidence data. For cut \(1+4\), all single-short patterns work, as do 30 of 66 double-short and 8 of 220 triple-short patterns. For cut \(2+3\), all double-short patterns work, as do 634 of 816 triple-short patterns. Regions outside those counts are not proven divergent.

## Recovering one bounded relative active cycle

If one child co-boosts with its whole active cut cycle of length \(L\) in a bounded relative chart, the angular forest loses \(L\) powers there. A near-closure condition on the coherent rays of that child provides a substitute. At its minimum and maximum ordered active tetrahedra, the two half-wedge roles agree. Near the opposite-normal closure relation, this supplies two distinct projective targets at those tetrahedra. Splitting their two target slots breaks the cycle in the alignment-incidence graph. At a saturated point the derivative of all alignment mismatches with respect to the group and projective variables then has real row rank \(4L\). Fixing the common active group removes only gauge tangent directions, so the rank is retained. The code verifies this independently of the shared-ray variations in the triangle and quadrilateral witnesses.

On a compact relative domain with the above target separation kept uniformly positive, the normalized \(L\)-wedge product integrated in the relative groups is \(O(k^{-L})\). To see this, insert its \(L\) projective spinor integrals before bounding the modulus. Near the real-part maxima there are \(4L\) Gaussian directions from the mismatch map, giving \(k^{-2L}\) against the \(k^L\) normalized wedge factors. Away from maxima there is exponential damping. The bounded other faces crossing the co-boost cluster still supply the radial majorant. Thus one such child can be covered along with the angular forest on the other, long active wedges, recovering the all-long cutoff exponents for these exact rays. This argument does not control arbitrary short cycles with coherent rays far from the stated closure neighborhood, or simultaneous clusters that remove both sides of too many angular comparisons.

The complete normalized spin-lattice sum across arbitrary directions and all boost hierarchies remains open. In particular, exact-ray estimates do not imply uniform control in multirate tubes around those rays. The proof uses the physical normalized wedge matrix elements and ordinary gluing resolution powers, rather than extrapolating a compact result from a different face normalization. [Miković and Vojinović, dependence on vertex weights and mixed large-spin regimes](https://arxiv.org/abs/1101.3294)

## Reproduce

    julia spinfoam_uniform_boost_bound.jl
    julia spinfoam_boost_cluster_probe.jl
    julia spinfoam_boost_tree_certificate.jl
    julia spinfoam_cut_ray_angular_forest.jl
    julia test_spinfoam_uniform_boost_bound.jl
    julia test_spinfoam_cut_ray_angular_forest.jl
