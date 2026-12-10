# A scale bridge beyond square-root slow spins

On the fixed normalized Lorentzian EPRL split patch with bounded old spectator labels, take one apex doubled label at most \(O(k^\eta)\), the other nine comparable to \(k\), and all triangles of the four-point quotient uniformly strict. The earlier square-root cutoff was a derivative bound on a compact mixed daughter, not a dynamical or lattice restriction. Rewriting the slow wedge in the first endpoint's projective frame removes that cutoff. A separate annular estimate strengthens the arbitrary-boost bound for a slow spin above the square-root scale.

**Convergence ranges.** With no condition on the quotient Gram determinant, the sector is absolutely summable for \(\eta<23/34\). With Gram determinant bounded away from zero in normalized variables it is summable for \(\eta<363/388\). For the strict three-point quotient of type \((2,2,1)\) with one pair edge bounded, the other pair edge can grow at any \(\eta<207/292\). These are sufficient growth rates, not claims of divergence beyond them. The guarantees include all radii of all boosts. Actual squared ray widths and lattice counts use the dyadic slow scales; taking the stated upper rates is valid since the resulting shell bounds increase with each rate.

## Reanchor the slow wedge before differentiating the fast variables

On a bounded-relative mixed daughter, the five fast wedges have the [fixed-ray compact rank 24](SPINFOAM_ONE_SLOW_APEX_FACE.md#all-fast-and-bounded-mixed-daughters) at limiting maximum-modulus stationary points. The former treatment of the normalized slow matrix coefficient differentiated it as an amplitude and cost \(M^m\) after \(m\) derivatives, with \(M=1+n_{12}\). It therefore used \(M\lesssim\sqrt{k}\). For larger \(M\), expand its normalized wedge with prefactor \(n+1\), and use \([w]=[g_a^\dagger z]\) instead of its usual projective coordinate \([z]\). For a unit lift \(w\) define \(G=g_b^\dagger g_a^{-\dagger}\). The first endpoint overlap is then independent of the fast group variables. In unit projective measure the slow wedge factor, up to fixed phases, is
\[
    (n+1)\,\langle w,\xi_a\rangle^n
       \left(\frac{\langle J\xi_b,Gw\rangle}{\|Gw\|}\right)^n
       \exp(i\rho\log\|Gw\|^2)\,\frac{d\nu(w)}{\|Gw\|^2}.
\]
Here \(\rho/n\) is fixed by the representation convention. The inverse-adjoint projective Jacobian cancels the common lift factors in the denominators. The ratio-dependent density and its derivatives are smooth and uniformly bounded on a bounded relative block. [Barrett et al., normalized projective propagator](https://arxiv.org/html/0907.2440#S3.SS3)

For \(n\ge\sqrt{k}\), smoothly split off the region where the modulus of the normalized second overlap is less than, say, \(3/4\). There the exponential in \(n\) beats any power of \(k\), even counting all spin prefactors; the fixed-spin radial envelope for the unbounded common boost is still integrable. On the retained region the second overlap is bounded away from zero. Use local logarithms and put its log and the norm phase into the fast phase with coefficient \(n/k\). The first overlap, including its complex phase, is left outside the integration in fast variables. Its fixed projective mass satisfies
\[
      (n+1)\int_{\mathbb{CP}^1}|\langle w,\xi_a\rangle|^n\,d\nu(w)
       =\frac{n+1}{1+n/2}<2 .
\]
Thus the slow normalization is canceled **without taking any high-order slow-label derivative**. Changing the other projective variables is unnecessary, so the fast phase is unchanged before adding the perturbation. Cutoff derivatives in the retained region are uniform.

The retained full phase still has nonpositive real part. For each chart near a fast stationary point choose the invertible 24-dimensional complex Hessian block and real gradient projection as before. The perturbation of the selected gradient Jacobian is uniformly \(O(n/k)\), independent of \(w\). A finite cover preserves the quantitative inverse bound for sufficiently small \(n/k\); the same perturbation preserves a fixed gradient or real-deficit gap on the original compact off-critical supports. Apply the partial-gradient volume bound and integration by parts in the 24 fast coordinates while holding \(w\) fixed. They give \(k^{-12}\), so the five fast wedge normalizations leave \(k^{-7}\). The remaining first-endpoint mass is uniformly bounded as above. For \(n\lesssim\sqrt{k}\) the old differentiated-amplitude argument already applies. The same separation works for finitely many slow wedges on a compact relative block if their total slow-to-fast ratio is small: reanchor each at its own first endpoint and integrate their independent endpoint masses. A wedge below square-root scale can instead remain a differentiated amplitude. This lemma is local to the compact part of the phase argument and does not supply estimates on new unbounded-relative graphs.

## The actual slow scale improves the ray measure

For fast labels \(a,b\asymp k\) and a third label \(c\asymp k^\eta\), the magnetic projection to the bounded old spectator gives the full closure defect threshold \(t=C\sqrt{k\log k}\). At \(c\lesssim t\), the two fast rays have measure \(O(k^{-1}\log k)\) as in [the full weighted closure estimate](SPINFOAM_THREE_CLUSTER_SCALES.md#fast-pair-angles-from-the-full-weighted-closure-projection). At \(c>2t\), the length \(r=|a u+b v|\) has density \(r/(2ab)\), and the third normal contributes cap fraction \((t^2-(r-c)^2)_+/(4rc)\). Integration gives \(O(t^3/(abc))\). The transition region differs only by log factors. Hence the shared-ray inverse power of a fast pair triple is \(p=\max(1,1/2+\eta)\). At fixed retained coherent rays the projective angle between the two fast lines is at most \(b=C(c+t)/k\). For the two long axes at a far pair node, the corresponding projective angle must be within \(O(k^{-1/2}\sqrt{\log k})\) of the **actual fixed pair angle**. Denote this angular tolerance by \(\tau\); then \(b\gtrsim\tau\). Replacing the annulus by a cap of radius \(b\) loses information. The annulus on a tangent sphere has area \(O(b\tau)\), uniformly also when its central angle is less than the tolerance. The angular center may depend on the shared rays, since the daughter estimate is conditional on all of them.

## One far pair node: annulus independent of height

Use the [one-far-pair geometry](SPINFOAM_ONE_SLOW_APEX_FACE.md#exactly-one-far-fast-pair-node), with one singleton \(A\) at height \(Z=e^r\), the fixed strict node \(C\) at \((0,1)\), and a second strict node \(D=(x,h)\) in the bounded cluster. The other pair node \(B\) is in the cluster as before. At \(A\) the visual angle \(\theta\) between the downward vertical and the direction to \(D\) satisfies exactly
\[
     \tan\theta=\frac{2Z|x|}{Z^2-|x|^2-h^2}.
\]
The positive denominator and small-angle chart hold once the near cluster is bounded and \(r\) exceeds a sufficiently large fixed constant. Define
\[
       y=\frac{Z^2x}{Z^2-|x|^2-h^2},\qquad \tan\theta=2|y|/Z .
\]
The map \((x,h)\mapsto(y,h)\) is a smooth uniformly bounded coordinate change there, \(C^1\)-close to the identity as \(r\to\infty\). In particular the bounded cluster's short-link target still has its nonzero height–azimuth Jacobian at fixed \(y\), by the same perturbation argument as in the [horospherical short-link estimate](SPINFOAM_HOROSPHERICAL_WALL_CLUSTERS.md#separate-the-four-transverse-variables-from-height-and-rotation). This avoids broadening a transverse annulus by taking the union over all heights.

At the fixed projective pair angle \(\theta_0\lesssim b\), the allowed \(y\) area is at most \(C\min(1,e^{2r}\tau(\theta_0+\tau))\). If \(\theta_0\le C\tau\), integrating the cap against \(e^{-(48/25)r}\) gives \(O(\tau^{48/25})\). If \(\theta_0>C\tau\) for a sufficiently large constant, the bounded cluster forces \(e^r\lesssim1/\theta_0\). Use the area bound without its minimum and integrate up to that radius to get \(O(\tau\theta_0^{23/25})\). Combining gives \(O(\tau b^{23/25})\), up to logs. This is independent of the height–azimuth and right-rotation factors because the annular coordinates are held fixed across those integrations. The original five conditional inverse powers therefore increase to \(5+1/2+(23/25)\min(1/2,1-\eta)\). The slow link still contributes its radial envelope on the long side of the cluster.

## Two far pair nodes and shell balance

For two isolated pair nodes use the [cross-path packing](SPINFOAM_POSITIVE_WALL_CATALOG.md#daughter-with-four-wall-nodes) and the original five fixed-boost rotation powers. On each marked path, the strict interior node has a cosine band of width \(O(\tau)\), and the fast pair interior node has its annular area \(O(b\tau)\). The two conditional child-direction measures give the gain \((3/5)(1+\min(1/2,1-\eta))\), in addition to the five powers. This uses conditional angles after the coherent-ray restriction and does not spend the shared ray volume again.

Write \(x=\min(1/2,1-\eta)\). The uniform mixed daughter inverse power is
\[
  d=\min\{7,\, 11/2+(23/25)x,\,5+(3/5)(1+x)\}.
\]
For one slow spin there are two wholly strict daughters, three such mixed daughters, seven all-fast strict triples and three fast pair triples. The slow label and the three fast differences cost four slow counting powers, in addition to its four face/gluing powers. If \(g\) of the wholly strict daughters are regular, the shell exponent is
\[
          42+8\eta-21/2-3p-16-g-3d.
\]
For \(\eta\le1/2\) this retains \(-26/5+8\eta-g\). Above \(1/2\) the two-far bound is the weaker one until \(11/16\), giving \(-23/5+(34/5)\eta-g\). After that the one-far bound is weaker and the shell exponent is \(-263/50+(194/25)\eta-g\). The roots at \(g=0,2\) give the stated ranges. For \((2,2,1)\), apply \(p,d\) separately at the two slow rates, use four strict fast triples, six fast pairs, and the square's four inverse powers, and retain the anisotropic tuple count of [the three-cluster estimate](SPINFOAM_THREE_CLUSTER_SCALES.md#type-221-with-independent-pair-scales). With one rate zero the one-far part gives the limiting root \(207/292\).

Reproduce with `julia test_spinfoam_phase_scale_bridge.jl`. It checks the complex wedge Jacobian including phases, normalized endpoint mass, visual annulus coordinate and the surviving height derivatives, and the exact envelope crossovers. The proof assumes fixed strictness margins for the quotient triangles. It does not close the intermediate asymptotics where the quotient slack, the slow spin, and the fast scale all vary without those margins. Nor does it address continuum gluing or equivalence to low-energy gravity.
