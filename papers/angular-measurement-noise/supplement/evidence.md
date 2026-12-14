# Intrinsic noise of a product coherent angle measurement

[Manuscript](../README.md) · [Supplement](README.md)

These excerpts preserve original notation and historical cross-references. Commands and paths inside them refer to the originating workspace. SHA-256 covers the cited lines joined by LF without a final newline.

## SPINFOAM_ANGULAR_NOISE_AND_SCALE.md lines 5-44

Source file · output/SPINFOAM_ANGULAR_NOISE_AND_SCALE.md

SHA-256 · bbd3cd0cb940c445b69e6f5f1030650275eebb953ec58ebb5de5337de186e58b

````text
## What one scale datum buys and costs

Use \(A\) for the cut normal-Gram derivative, \(B\) for the shared face-area Jacobian, and \(J\) for the original tensor readout on compatible length perturbations. Appending the area in one reference scale direction \(c^*B\), with \(c\) proportional to the unperturbed area vector of the 12 triangles, makes the compatible TT reconstruction bounded. On the two signed lattice directions at \(|k_xa|=8\times10^{-5}\), its transfer norms are 0.751 and 0.786 instead of 961 and 940 for angles alone. But if that datum is supplied by raw face spins, \(c^*B\,q\) becomes \(c^*(Bq+s)\). The gain of a unit departure in the raw spin readout is 0.219 and 0.194. An estimator unbiased for \(Jq\) and blind to an arbitrary \(s\) must ignore this datum, recovering the angular-only problem.

Add a different, restricted hypothesis that spin departures at fixed normals satisfy tetrahedral closure. On one tetrahedron the only surviving departure is a rescaling of all four areas. On a connected cut with shared triangle areas, the same fractional rescaling propagates along all shared faces. A nonzero Bloch character removes it. The explicit closure matrix \(D\) has rank 11 at zero character and rank 12 on both nonzero directions tested. This does not ensure a stable inverse under approximate closure. The norm of \(c^*D^+\) grows as \(1/|k_xa|\), and the near-dilation departure that would hide the angular weak mode has normalized closure residual only \(3.5\text{–}3.7\times10^{-5}\) at the smallest character. Exact closure of the compatible classical variable is therefore a different statement from approximate closure of coherent measurement outcomes.

## Exact intrinsic noise in the product coherent measurement

For a single leg with spin \(j\), let \(Q_j\) denote the normalized SU(2) coherent-state measurement quantization of functions of the outcome unit vector \(n\). Its first and second moments are
\[
Q_j(n_b)=J_b/(j+1),\qquad
Q_j(n_b n_c)=\frac{\{J_b,J_c\}+(j+1)\delta_{bc}I}{(j+1)(2j+3)}.
\]
One can derive the constants by SU(2) covariance and the beta distribution of north-pole data in a highest-weight state. The code independently integrates the moment matrices on a degree-exact sphere rule. Use the product coherent measurement on the four legs and then restrict to invariant intertwiners. For any normalized invariant state, including a superposition of intertwiners, the raw outcome \(C=\sum_\ell(j_\ell+1)n_\ell\) has zero mean and covariance \(\delta_{bc}\sum_\ell (j_\ell+1)/3\). In the second moment the cross-leg product quantization is exact and total angular momentum annihilates the invariant state. This noise is not a failure of quantum closure. It is a property of the measured directions.

There is a parallel state-independent statement for angle outcomes \(g_{\ell m}=n_\ell\cdot n_m\) under this **specific product coherent POVM**. For any real linear combination \(f\) of these six outcomes, its intrinsic variance operator is \(Q(f^2)-Q(f)^2=V^*M_f(I-VV^*)M_fV\), where \(V\) is the coherent-frame isometry and \(M_f\) multiplies by the outcome. If a nonzero state were in its kernel, \(f\) would equal the ratio of two coherent amplitudes on the open set where the state's amplitude is nonzero. These amplitudes are polynomials in a complex chart (or their conjugates), times the same section normalization. Their ratio cannot be a nonconstant real function on an open complex domain. In this family of angle functions, no nonzero coefficient vector gives a constant function. For example, integrating against one chosen \(g_{\ell m}\) using independent uniform directions isolates its coefficient. Compactness at fixed spins gives a positive uniform lower bound over normalized states and real unit coefficient vectors.

The independent numerical test yields lower spectral bounds for the entire ordered operator covariance block, stronger than sampling selected states. It works with the exact product moments and projects the result to intertwiners.

| Equal face spin | Lower eigenvalue of the ordered angle-noise block |
| ---: | ---: |
| 1/2 | 0.12346 |
| 1 | 0.05250 |
| 3/2 | 0.03730 |
| 2 | 0.02748 |

For a product of such POVMs over the cut at fixed spins, cross-tetrahedron quantization factorizes. The intrinsic noise for a sum of readouts is a sum of the local intrinsic noise operators, even on an entangled boundary state. For a Fourier observable use the real and imaginary parts. Thus with no growing local spin, and with a normalized cut mode, an unbiased linear angle-only reconstruction with columns growing as \(1/|ka|\) incurs a diverging variance in this product measurement. This argument does not constrain alternative collective POVMs, a calibrated independent scale input, or joint limits in which \(j\) grows sufficiently fast. The numerical bounds do not estimate a high-spin exponent, and equal-spin tests do not approximate the signed cut per-tetrahedron shape states.

## Alternative with exact helicity calibration

Let \(v\) be the weakest right singular vector of \(A\). Let \(Z\) contain the three metric vertex-shift directions and both physical transverse-traceless edge samples, evaluated at the same Bloch momentum. With \(w=(I-ZZ^+)v\), define
\[
J_{\rm reg}=J-(Jv)\,w^*/\|w\|^2 .
\]
This is the minimum-Frobenius change with \(J_{\rm reg}v=0\) and \(J_{\rm reg}Z=JZ\). At small character on the signed cut the angular transfer norms of this readout are 0.177 and 0.206. It agrees with the original operator on both prescribed tensor samples, but it changes the full readout by 34.3% and 40.0%, respectively, in Frobenius norm. The chart is not uniformly innocuous at coarse resolution, since the separation \(\|w\|\) can be very small even where reducing the weak angular response is possible.

No variant has yet been shown to descend to the full EPRL boundary data. In particular, checking \(J_{\rm reg}Z=JZ\) is not checking the dynamics or the differential quotient with respect to independent ray and shape-mismatch variables.

The least-noise linear readout under a white outcome metric is a second comparator. It solves only the gauge and TT calibration equations through \(F=(JZ)(AZ)^+\), then sets its length-space readout to \(FA\). It lowers transfer norms further to 0.117 and 0.134 on the near-continuum signed cut, but changes the full operator by 160% and 176%. A good pure-helicity calibration is therefore a poor substitute for agreement on off-shell data. The rank-one correction above is more conservative and was used in the actual bulk comparison.

````
