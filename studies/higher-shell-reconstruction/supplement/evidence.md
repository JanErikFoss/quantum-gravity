# Local vertex corrections for a six-cell higher-shell pairing

[Manuscript](../README.md) · [Supplement](README.md)

These excerpts preserve original notation and historical cross-references. Commands and paths inside them refer to the originating workspace. SHA-256 covers the cited lines joined by LF without a final newline.

## SPINFOAM_SLAB_OVERLAPPING_REFINEMENT.md lines 281-305

Source file · output/SPINFOAM_SLAB_OVERLAPPING_REFINEMENT.md

SHA-256 · baf192635b920a1223793f17a697772be3ea62bdf81b918813f0569d872d1765

````text
## 11. Predicting a fine pairing from local shell corrections

The exact fine frame used in section 10 is a diagnostic. Replace it with a frame predicted from the low-shell fine graph and the high-shell tensors of its individual 4-simplices. No complete fine transfer is used to choose the predicted frame, correct its vacuum sector weights or calibrate its phases. The complete higher-shell transfer enters the calculation only as the test of the proposed metric. This applies the idea of treating spin-foam vertices separately and then enforcing their gluing to a finite expansion in local amplitude corrections. [Asante, Simão and Steinhaus](https://arxiv.org/abs/2206.13540)

For each labelled history, let L and V be the projected local vertex tensors just below and at the test shell. Put a=<L,V>/<L,L> and D=V-aL. Expand the six-cell contraction using the factors aL+tD and retain the coefficients through a prescribed degree. The degree-zero approximation keeps local complex gains while preserving lower-shell vertex shapes. Degree one allows a shape correction at one vertex at a time. Degree two also retains simultaneous changes on every pair. This is a local expansion in shape differences after removing scalar growth. The all-orders identity is checked against the direct contraction. The local gains come from projected, oriented vertex data before sewing, and depend on the internal spin labels.

For the five-sector scale-8 packet at J=5, estimating shell 2 from shell 1 gives these maximum errors across sectors.

| Predictor | Relative fine tensor error | Largest deviation of true pairing eigenvalue from one |
|---|---:|---:|
| Uncorrected lower shell | .683 | 9.604 |
| Complex local gains | .0291 | .130 |
| One corrected vertex | 5.78e-4 | .00217 |
| Two corrected vertices | 8.49e-6 | 2.54e-5 |
| Three corrected vertices | 9.40e-8 | 1.95e-7 |

To test the metric, let U embed the seven-dimensional coherent shape frame, let P be the predicted transfer and F the full native transfer. Whiten using the Gram of P U. In the resulting frame the true return has Gram W (F U)* (F U) W*, with W obtained from P alone. The diagnostic weights the input packet by the predicted vacuum norms of the same returned operator. Both operations are determined before looking at the corresponding true Gram. The full-native comparison still retains the internal parity bit and tests both coherent and recorded outputs.

At degree two, the scale-8 packet retains effective spin participation 2.190 after sixteen returns, with combined tensor contrast .973 and within-sector contrast .668. The same stress test with the uncorrected lower shell gives participation 1.546, combined contrast .713 and within-sector contrast .094. At degree two the relative area-moment error after sixteen returns is .0702, essentially the .0702 of the exact-fine frame control. The residual moment error comes from the boundary preparation and matched shape projection even with the full fine frame. Reproducing that frame does not eliminate it.

Widening the physical spin cap from 5 to 7 at scale 8 and shell 2 gives a maximum degree-two transfer error of 8.22e-6 and a pairing eigenvalue deviation of 2.39e-5. Changing to scale 12 at cap 7 and shell 1 gives 1.83e-5 and 4.40e-5, respectively. The thinner rational embedding of the same triangulation, at scale 12, cap 5 and shell 2, gives 4.11e-7 and 1.13e-6. On that embedding the degree-two sixteen-return area error is .0650612, against .0650616 for exact whitening. Each comparison uses its own fixed packet and cutoffs. The thin embedding required a smaller BigFloat step for the angle derivative to keep the displaced simplices in the Lorentzian chart.

The local contraction also gives a bound without assembling the test transfer. At degree m, let A_m be the last retained coefficient in a fused cluster and let r_m bound its omitted remainder. Adding the next vertex V=B+D gives the recurrence r'_m ≤ ||V||_F r_m + ||Contract(A_m,D)||_F. Start with r_0=||D||_F for a cluster of one vertex and r_m=0 for higher degrees. Sum the final per-history bounds with the positive spin weights to obtain R_m ≥ ||F-P||_F. For the predicted whitening map W, set eta=R_m ||W||. The true whitened Gram then differs from identity by at most 2 eta + eta² in operator norm. This bound uses known local corrections and covers the omission of simultaneous higher-order corrections at the same shell. Its numerical evaluation uses ordinary floating point. At scale 8, cap 5 and shell 2, the worst pairing bound is .0223 at degree two and .000145 at degree three. At scale 12, cap 7 and shell 1, the bounds are .281 and .00215. The degree-three bounds on both satisfy the sufficient .0116 threshold in section 10 for sixteen reflected returns. On the thinner embedding, degree two already satisfies it with a bound of .000174. This method still computes high-shell simplex data throughout the patch and has no measured performance advantage over direct contraction here.

A separate forecast substitutes an extrapolated next-shell tensor at each simplex. It adds the last known increment times the complex least-squares ratio between the two last known increments. Forecasting shell 2 from shells 0 and 1 gives a worst transfer error of .128 and a worst pairing eigenvalue deviation of .434. Forecasting shell 3 from shells 0 through 2 gives .0213 and .0591, using four sectors at scale 8 and physical cap 4. These forecasts establish a gap between reconstructing the pairing from measured local corrections and actually predicting those corrections. The runs change physical cap and sector count, so the two errors alone give no convergence rate.
````
