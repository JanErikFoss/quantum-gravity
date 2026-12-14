# Mixed large-spin stationary points and a normalization-dependent compact bound

The previous local result excluded large-spin stationary points near a regular geometric saddle. This audit tests what happens away from that neighborhood. Finite-boost stationary points do exist for both cut metrics and interior metrics, including a spatial five-point integer metric. Their presence does not imply a divergence. The real damping, the oscillatory transverse modes, and the spin normalization must be counted separately.

## Compact critical point witnesses

For five Euclidean points \(p_1,\ldots,p_5\), use \(d_{ij}=\|p_i-p_j\|\) for the apex triangle \((i,j,7)\) and leave the old internal label bounded. At each daughter its four apex tetrahedra have active graph \(K_4\). The normal on a link between tetrahedra omitting \(a,b\) is proportional to \(\epsilon_{abcd}(p_d-p_c)\) in one tetrahedron and its negative in the other. Each closure equation telescopes around a triangle of old points. Choose the shared coherent rays with opposite dual lifts, then realize the desired world normals by unitary rotations at the tetrahedra. Reversing all normals of a triangle is a rotation by \(\pi\) about its plane normal, also possible in the collinear case. The projective wedge rays can be chosen to saturate the overlaps at every active wedge. Since the groups are unitary, both sides of the projective stationary equation agree. Phase variations of the normalized shared rays cancel under the glued duals. This uses bounded group elements and does not require a meridian chart at its collinear singularity. [Barrett et al., EPRL critical equations 25–30](https://arxiv.org/html/0907.2440)

The same construction works for cut metrics by letting the two sides sit at two distinct points and taking only the positive distance labels. An odd cycle of active wedges is **not** an obstruction. The two oriented half-wedge roles differ by a dual on one side, so two opposite outward normals can require the same projective \(z\) target at that tetrahedron. Conversely, a \(K_{2,3}\) path-metric extreme ray does give an obstruction. At every saturated tetrahedron with weights \(1,1,2\), the two light bivectors must point in the same direction and the heavy one in the opposite direction. Propagate signs on the common bivector through all connected saturated tetrahedra. In a \(2+2\) daughter the light square forces equal light signs at pairs joined by a heavy edge, but orientation matching requires opposite signs there. In a \(1+3\) daughter the three saturated nodes already make an impossible odd cycle of light edges. This rules out a simultaneous finite-group saturation-and-stationary point for each of these ten exact ray directions.

The spatial example uses three rational-chord points on a circle of radius \(3\cdot65^2\) and the two opposite poles at heights \(\pm4\cdot65^2\). Every pole–circle distance is \(5\cdot65^2\), and the base chords are even integers. All five old tetrahedra are noncoplanar. All reported directions belong to the original parity lattice. The checks evaluate the holomorphic EPRL wedge derivatives, and an independent first-order mismatch Jacobian \(J\) reproduces \(-\Re H=J^\mathsf T J\).

| Ray geometry | Positive apex labels | Real damping rank | Complex Hessian rank |
| --- | ---: | ---: | ---: |
| Cut \(1+4\) | 4 | 48 | 68 |
| Cut \(2+3\) | 6 | 72 | 106 |
| Collinear five points | 10 | 120 | 154 |
| Planar five points with strict triangles | 10 | 120 | 170 |
| Spatial five points with strict triangles | 10 | 120 | 180 |

For the spatial witness, recombining the two local mirror choices at each of five daughters yields 32 phase assignments. Exactly two, complementary masks 10 and 21 with children ordered as in the fixture, have trivial phase on all the tested primitive apex-lattice generators. The integer generators tested consist of all even coordinate steps and the cut parity increments. The result does not state that all 32 assignments contribute with equal weights or that the spin sum localizes on the two phase-flat ones.

## Compact modulus theorem and weights

There are three vertex projective spinors and three shared tetrahedral rays on each apex face. The six normalized overlap magnitudes form a cycle, one link for each endpoint of each wedge. With bounded boosts the projective area Jacobian of every group action is uniformly bounded, and the positive wedge density is bounded in normalized projective coordinates. A normalized overlap raised to label \(n\), integrated over one projective spinor with invariant probability measure, gives \(1/(1+n/2)\).

For each face but one, drop one link and integrate the five remaining links as a tree from its leaves. This gives a factor bounded by \(C(n+1)^{-5}\). Choose the remaining face to have the largest apex label \(N\), and choose its dropped link to use a free group at one incidence. That group occurs just once on this face. After the other faces have been bounded uniformly in the groups, average this one link over the free right polar rotation; it gives another \(C(N+1)^{-1}\). Then integrate its five-link tree as well. This works on compact boost domains, across degenerate normals and without any fixed ratios between the ten large spin labels. It assumes the admissible spin sum, as in the workspace; a compact boost restriction preserving the full right \(SU(2)\) integrations also preserves the intertwiner selection. No stationary phase is used.

For the degree-4 **expanded** weight used in the earlier wedge prototype, the resulting modulus majorant per spin tuple is

\[
C\,\frac{1}{1+N}\prod_{f\ {\rm apex}}(1+n_f)^{-1}.
\]

The old spin is bounded. In a dyadic maximum-label shell the absolute sum is \(O(2^{-j}(1+j)^{10})\). Consequently all compact-boost contributions in that reduced normalization are absolutely summable, including multiscale approaches to boundary rays. This result is stronger there than the single-saddle convergence result. It does not control how the constant grows with boost radius.

**Normalization matters.** In a normalized vertex matrix element a projective wedge integral carries \(n+1\); with both groups equal to the identity the raw projective integral for a matched coherent state is \(1/(n+1)\), whereas the matrix element is 1. There is also one \(n+1\) for each coherent shared-ray resolution, and one linear face factor in the convention audited here. Thus for an apex triangle the fully expanded normalized convention has degree \(1+3+3=7\), not 4. If the three shared rays have already been evaluated exactly, their resolutions contract without extra powers and the normalized degree is 4 **in the contracted three-spinor representation**. The two occurrences of degree 4 correspond to different geometric integrands. The compact modulus bound for the earlier prototype does not prove convergence in the normalized convention. The preceding local regular-sector proof by repeated integrations by parts remains valid with either polynomial weight. [Han, contracted coherent face formula and explicit face-polynomial convention](https://arxiv.org/html/2611.25033v1#S2)

## What the normalized calculation does establish

For the spatial integer ray, the exact leading stationary phase has a 60-dimensional symmetry orbit in the 240 active real coordinates. Ten shared tetrahedra allow compact rotations of their coherent frames. Each of the five active daughter subsystems also admits its own simultaneous left Lorentz transformation, because the fixed group is at the opposite inactive tetrahedron. These actions are independent at the witness: a left infinitesimal Lorentz transformation fixing three distinct projective wedge rays vanishes, after which vanishing group variations force the compact right transformations to vanish.

The analytic linearized equations explain the observed rank 180. Strict triangles fix changes of their outward normals, at fixed lengths and closure, up to a tetrahedral rotation. After removing those variations, the linearized projective equation forces relative boosts parallel to the corresponding old edge; linearized saturation then imposes the same parallel condition on relative rotations. Around any triangle of the daughter dual graph the relevant three edge vectors are the vectors from the fourth old point to the other three. They are independent for the spatial witness, so the only remaining infinitesimal motions are common left Lorentz transformations. This leaves precisely the 60 symmetry directions. Locally on that smooth orbit the transverse complex Hessian is nonsingular, giving compact stationary-phase decay \(k^{-90}\) before spin powers. With degree 70 along the expanded normalized ray, this contribution is \(O(k^{-20})\). The emphasis is on a fixed integer ray and a neighborhood of its explicit orbit. The lower Hessian ranks in the planar and collinear examples are not used as stationary-phase estimates without further control of the extra null directions.

Thus there are bona fide bounded mixed stationary points outside the earlier geometric chart, and at least one such normalized sector is summable. The main unresolved tasks are uniform normalized estimates as spin ratios approach degenerate faces, and the boost tail where the compact modulus constant need not be bounded. Neither the compact result for the reduced convention nor the localized ray result establishes a finite unrestricted normalized amplitude or a continuum theory.

## A marginal noncompact factor

At a cut tetrahedron, two active opposite normals can lie on a boost axis. The normalized extremal magnetic matrix element in this aligned channel can be written as a beta expectation. With \(n=2j\geq1\), \(\rho=\gamma n/2\), and rapidity \(r\geq0\), the code evaluates

\[
D_n(r)= e^{-r-i\rho r}(n+1)
\int_0^1 \frac{(1-t)^n\,dt}{(1-t+t e^{-2r})^{1+n/2+i\rho}}.
\]

Replacing the denominator modulus by its \(r=\infty\) upper envelope gives \(|D_n(r)|\leq 2(1+1/n)e^{-r}\). Dominated convergence at each \(n\) gives \(e^r|D_n(r)|\to 2(1+1/n)/\sqrt{1+\gamma^2}\). The opposite extremal orientation has the same modulus. Two aligned active factors therefore cancel the leading exponential growth of the radial Haar density, and \(\sinh^2 r\,|D_n(r)|^2\to (1+1/n)^2/(1+\gamma^2)\). The radial computation gives \(0.8800143732\) at \(n=4096\), \(r=20\), \(\gamma=0.37\). This identifies a marginal factor worth tracking in the noncompact problem, rather than a divergent amplitude. The other faces, angular localization, and boosts shared across neighboring wedges are not accounted for by this product.

## Reproduce

    julia spinfoam_mixed_stationary_sector.jl .002
    julia spinfoam_compact_face_bound.jl
    julia spinfoam_aligned_boost_tail.jl
    julia test_spinfoam_mixed_stationary_sector.jl
