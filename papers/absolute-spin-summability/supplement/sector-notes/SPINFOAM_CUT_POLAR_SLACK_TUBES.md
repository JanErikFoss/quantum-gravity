# Polar slack bounds on the two-point cut tubes

The fixed normalized Lorentzian EPRL split patch is absolutely summable in arbitrary-boost two-point tubes with independently varying slow labels of common rate ceiling $\eta<97/375$ for `4+1` and $\eta<302/577$ for `3+2`. In particular `3+2` now includes the square-root slow scale. This combines the [fast-cycle estimates](SPINFOAM_CUT_FAST_CYCLE_BOOSTS.md) with a transverse-plus-polar closure bound and sparse additional rotation gates. Exterior labels and the old interior label remain bounded. The worst rate estimates are sufficient, not divergence tests.

## Fix the transverse mismatch before estimating the polar height

Consider a shared node with two fast labels $a\ge b\asymp k$ and slow label $c$ of rate $U$. Write the admissible slack $\Delta=c-(a-b)$, and define $p$ by the dyadic size of $1+\Delta_+$, so $0\le p\le U$ up to bounded bin factors. The argument keeps the known [polar magnetic estimate](SPINFOAM_SATURATED_QUOTIENT_SQUARE_ROOT.md#a-slow-rotation-constraint-with-a-compensating-integer-count) and changes coordinates for its ray volume.

Use the larger fast ray as north pole, put the other fast ray in a south-pole chart with transverse coordinate $u$, and write the slow unit ray as $(\sqrt{1-z^2}e,z)$, where $e$ runs on the unit circle. The near set from the SU(2) projection first imposes ordinary vector closure at the scale $\sqrt{k\log k}$. In particular the transverse mismatch $P=b u+c\sqrt{1-z^2}e$ has that bound, and $u$ lies in the south chart for sufficiently small $c/k$. In the polar-axis magnetic measurement the centered mean is

$$ F=-\Delta+c(1+z)+Q,\qquad Q=b(1-\sqrt{1-|u|^2}). $$

The pole ray contributes no variance and the other two contribute at most a constant times $c(1+z)+Q$. Testing the bounded magnetic channel and using a Bernstein tail shows that $F$ is at most $O(k^{p/2})$ up to logarithms. Indeed, the initial Bernstein bound has width $O(\sqrt{1+c(1+z)+Q}\log k+\log^2 k)$, which first bounds $c(1+z)+Q$ by $O(1+\Delta_++\log^4 k)$ and then yields the claimed width. Away from these windows the original bounded-channel projector gives arbitrarily large inverse powers. As in the [vector-closure proof](SPINFOAM_CUT_TUBE_VECTOR_CLOSURE.md), that is an alternative bound on the ray-conditioned integral, not an extra multiplier on the near-region estimates. The original coherent average is described by [Livine and Speziale](https://arxiv.org/abs/0705.0674).

At fixed $z,e$, change $u$ to $P$. The Jacobian is $b^2$ and the sphere chart density is bounded. Thus the transverse disk costs $k^{-1}$ up to logs. At fixed $P,e$ use $F$ to bound the remaining $z$ integral. For polynomial polar bins, the earlier estimate $Q\lesssim\log k+(c/k)c(1+z)$ and $\Delta\le c$ give $1+z\asymp k^{p-U}$ and $1-z\gtrsim1$. Differentiate the expression for $Q$ with $u=(P-c\sqrt{1-z^2}e)/b$. On this height interval,

$$ |\partial_z Q|/c\ \lesssim\ c/k+\sqrt{\log k}\, k^{(U-p-1)/2}. $$

Both terms are small on the rate boxes used here. The bound holds throughout the interval between accepted heights by first bounding $1+z$ above and below and keeping $1-z$ bounded away from zero. Therefore $F$ has derivative at least $c/2$ there, giving $z$ width $O(k^{-U+p/2})$ up to logs. At a floor bin $p\le\epsilon$, use the cap $1+z\lesssim k^{p-U}$ up to logs and lose at most $\epsilon/2$ in this exponent. For bounded $c$ take the trivial height estimate. The combined relative ray measure is thus $k^{-1-U+p/2}$, up to logs and arbitrarily small fixed losses. This includes $U>1/2$. A Cartesian bound at fixed slow height alone would not give this joint volume.

Two other consequences of the same windows are useful. The difference $a-b$ lies in two signed intervals of width $O(k^p)$ at the appropriate endpoints of the allowed interval. Thus the minimum difference spanning tree uses weights $p$, not $U$. Also the fast-pair projective sine is $O(k^{-1/2}\sqrt{\log k}+k^{(U+p)/2-1})$, and the slow-to-fast projective sine is comparable to $k^{(p-U)/2}$ for positive polynomial $p$. The second fast ray can replace the larger one in this comparison, since its projective separation from the larger is of strictly higher decay order in the tested boxes.

## Spare rotations conditional on the boost geometry

At fixed boosts with one fast polar window already used, the slow coherent direction moves around a circle of radius at least the fast–slow sine just bounded. A long slow wedge supplies its polar window and a short one supplies its bounded bivector moment window, in both cases of width $k^{-U/2}$ with the customary small losses. If short, hold the group at the target endpoint fixed. This gives a spare right azimuth of inverse power $p/2$ without changing a boost position. Use only the following sparse subsets, so that no short wedge is spent at both ends.

- In an all-long fast triangle retain the slow spectator's primary wedge at its strongest link. First integrate one spare fast-node azimuth on a different slow wedge conditional on the spectator group. The primary wedge then constrains the spectator rotation conditional on its own fast endpoint. The best of the two remaining polar rates is at least the median of the three. The bounded and two-component alternatives keep their existing four fast powers and need not retain this extra slow azimuth.
- In an all-long fast square the two slow wedges are disjoint. On each use the larger of its two spare rates. In the exactly-one-fast-short case `A–B`, with cycle `A–B–D–C–A`, the rules of the preceding boost estimate leave one slow azimuth at each of the singleton nodes `C,D`. Their slow targets are `B,A` respectively, held fixed during the azimuth integrations. The short orbit gate on `A–B`, the root cap and the boost witness at `C` do not depend on either of these spare azimuths. Take the smaller endpoint rate on each slow pair as a label-symmetric lower bound for this case. In the remaining square markings use the conservative six fast powers with no spare gain.

In each use the original small-loss fixed-width moment or pole gates, including the spin-uniform radial factors. Background for the moment and transport conditions is in [Barrett et al.](https://arxiv.org/html/0907.2440#S5.SS1). The boost geometry remains the established radial packing and compact comparison. This argument does not substitute a slow wedge for an already-used fast or ray gate.

## Rational shell audit

The ray correction to the previous baseline fast-pair inverse power one is now $U-p/2$ per shared pair. The slow-only triples can use the weaker inverse power $h/2+\ell$, with $h,\ell$ the largest and smallest slow rates. In the boosts each cap can use $b_i=\min(1,2-U_i-p_i)$, and for the box audit lower-bound every $b_i$ by $\min(1,2-2H)$ at common ceiling $H$. For the triangle take the lesser of the compact excess one and the all-long excess $(6/25)\sum b_i+\operatorname{median}(p)/2$. For the square take the least of the excess two, the all-long excess $(3/10)\sum b_i+\sum_{\rm pairs}\max(p)/2$, and the one-short excess $1+(9/20)\min_i b_i+\sum_{\rm pairs}\min(p)/2$.

On each total-order chamber of the slow rates and polar rates, the greedy minimum spanning tree and the weakened slow-triple rate are affine. The daughter bounds are minima of affine forms and hence the shell upper exponent is convex. Under $0\le p_i\le U_i\le H$ all vertices of these closed ordered cells have entries in $\{0,H\}$. There are 729 admissible configurations for `4+1` and 1,125 for `3+2`, counting the rate configurations before identifying permutations. Between box ceilings 0 and $1/2$, and separately between $1/2$ and one, the upper envelope of the optimized vertex values is convex in $H$. Exact shell values are

| Cut | Ceiling $H$ | Worst shell power |
| --- | --- | ---: |
| `4+1` | $0$ | $-97/25$ |
| `4+1` | $97/375$ | $0$ |
| `3+2` | $0$ | $-176/25$ |
| `3+2` | $1/2$ | $-27/50$ |
| `3+2` | $302/577$ | $0$ |

Convexity gives strictly negative powers below the respective roots within the corresponding ceiling ranges. They absorb the window and bin losses. Run `julia test_spinfoam_cut_tube_rates.jl` for the executable rate audit and regressions. The tests check the finite budgets, not the analytic projection and transport estimates independently. The broader two-point layers and refinement remain open.
