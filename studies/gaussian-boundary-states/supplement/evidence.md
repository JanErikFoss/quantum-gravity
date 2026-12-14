# When two boundary displacement planes admit no common Gaussian vacuum

[Manuscript](../README.md) · [Supplement](README.md)

These excerpts preserve original notation and historical cross-references. Commands and paths inside them refer to the originating workspace. SHA-256 covers the cited lines joined by LF without a final newline.

## README.md lines 22781-22795

Source file · Quantum gravity research/README.md

SHA-256 · fa9a674594e7a74b8a6a7da7470660e465b953069df246301253c1155b2a1b01

````text
For coherent states with real displacement plane `U`, the frame ratio between endpoints separated by `d` is `exp(||(I−P_U)J d||²/4)` after diagonal normalization. Thus phase directions must close under the complex structure to obtain the same overlap, even when the candidate spans are symplectic and of the right dimension. An independent direct two-dimensional Gaussian quadrature verifies this formula for an oblique plane. On the 128-cell wavelength, the joint physical phases and the conditional microscopic metric leave a 27.5–28.3% worst excess at unit Fock separation across axes and durations. Keeping the real spin tilts or varying the spin packet width by a factor two does not remove it. A refinement from `n=8`, 128 cells, four time steps to `n=16`, 256 cells, eight steps holds physical wave vector and duration fixed. The two tested axes still give about 28.0% and 27.6%. Even adding all independent shape displacements to the allowed plane leaves a worst excess of about 23–28% in these cases. Changing the shape response alone with the tested spin phases held fixed cannot complete this family. See `.signature-continuum-micro-boundary-certified.log` and `.signature-continuum-micro-boundary-refine.log`.

One can nevertheless project the physical phase columns to the complex hull of the geometric TT states. That gives a closed coherent span in the tested Gaussian reduction. It is not an isometry of the full states. If the original nonmetric component is kept and traced as an independent coherent environment, the overlap is suppressed by `exp(−||Δz_environment||²/2)`. The phase separation is normalized with the actual spin-and-shape symplectic cross form, so changing the units of the external momenta does not remove this effect. Already at `n=8`, 128 cells and four time steps, the largest environmental displacement per unit canonical momentum is 6.5–15.1 in the conditional metric. This is a finite packet-model obstruction to a simple trace, not a claim about decoherence in the exact spin-foam theory.

#### A fitted squeezed vacuum works on one interval but cannot be universal in the tested family

For a single nondegenerate symplectic displacement plane `U`, build an exact comparison Gaussian with a compatible metric on that plane and its symplectic complement `V`. In Euclidean orthonormal columns, set `K_U=sqrt[−(Uᵀ J U)^2]` and analogously for `V`; transport `diag(K_U,K_V)` to the ambient coordinates. The resulting positive metric satisfies the pure Gaussian condition `G J G=J`, and the transformed coherent plane is closed with the corresponding phase-space density. This construction is a changed covariance, not a scalar or phase convention. For the conditional spin-and-shape probes at fixed wavelength, the constructed repair has off-diagonal excess below `4×10^−27` in the analytical test, with Gaussian purity residual below `2×10^−12` for the phase-only reference runs. Its largest squeezing parameter is 1.30–1.74 across the reported meshes. The squared overlap with the old vacuum is only about 0.18–1.7%. Independently, a necessary lower bound on the largest squeezing parameter of any compatible pure Gaussian is `−log(σ_min(Uᵀ J U))/2`, since the restricted metric would have to make the symplectic form orthogonal. These are comparison vacua, not vacua derived from the spin foam. See `.signature-continuum-micro-boundary-squeezed.log`.

An independent four-step fit reused at eight steps on the same intrinsic cap and in the same spin-and-shape reference coordinates gives a 26.0–28.2% worst off-diagonal excess. The spectrum of the product of the two symplectic projectors supplies a stronger test than that failed transfer. If one positive compatible metric made both planes complex, their symplectic projectors would be orthogonal in that metric. Their product on the first plane would then have real spectrum in `[0,1]`. For axis 2 a computed eigenvalue is `1.0277929562`; for axis 3 the maximum imaginary part is `0.00101313`. These violate the necessary condition by much more than the solve residuals. Axis 1 passes this necessary test, which is not a proof of feasibility. The comparison uses the geometric TT configurations and the truncated microscopic spin-phase-plus-shape response in the same normalized reference chart. It does not exclude a changed physical phase embedding, a larger boundary space, a non-Gaussian boundary measure or the exact nonlinear spin foam. All 14 regressions pass, including a two-plane analytic counterexample and an exactly compatible control. See `.signature-continuum-micro-boundary-common-seed.log`.

The next useful alternative is to retain the coupled nonmetric phase directions as boundary data rather than erase them through a trace or fit a different vacuum for each interval. A candidate enlarged boundary state must use the same positive metric and trace for inequivalent durations, and preserve the TT Gram after propagating and sewing. The compact spinor phase in a nonlinear common ray section remains a separate possible modification of the physical phase embedding.

#### Enlarged common seam, nested composition and two exact parity traces

`spinfoam_continuum_enlarged_seam.jl` transports the two shape polarizations into a common complex chart. It retains the TT oscillators, all 12 complex shape oscillators and the 22 real spin coordinates of one non-self-conjugate Fourier pair in the scalar-charge-neutral sector. No duration-dependent vacuum is fitted. The coherent gluing measure is a common identity and the spin regulator is a common geometric-null envelope, computed from the cap geometry rather than a fitted response. The full enlarged trace agrees with the direct TT kernel through the moved cuts. On the `n=16`, 256-cell wavelength, cuts 5 and 7 give relative TT discrepancies below `6.4×10^−11`, scalar log drift `5.3×10^−9` and phase drift `7.7×10^−10`. These phases still refer to the tested spin/shape Gaussian conventions and the scalar still contains the declared null volume. See `.signature-continuum-enlarged-seam-refine.log`.
````

## README.md lines 27592-27609

Source file · Quantum gravity research/README.md

SHA-256 · feb27bdeaaad8afee4d5b64818ff107da9f1e7ab36017405b23926e25199bf43

````text

For the overlapping 3-to-3 comparison a better-shaped rational fixture and sparse moment-preserving rounding now give explicit parity- and polygon-admissible boundary packets. Three readouts (flat, mismatch, candidate exterior boost phase) fit into 31 spin histories, with about 0.11 radians of candidate phase dispersion around an order-one classical phase target at doubled-spin scale 200,000. The native low-spin nine-sector tests go outside the small metric chart to obtain spin variation, and their log-response mismatch changes sign with the inner cutoff. They do not establish the Regge separation. Next evaluate the high-scale candidate with orientation and coherent phase control using a saddle-based method. See [packet construction, test and caveats](../output/SPINFOAM_OVERLAP_BOUNDARY_SPIN_PACKET.md).

### Regge positive-frequency and spin-foam-selected compact covariances

Transplanting the Darboux-corrected Regge frequency plane into a pure squeezed spin and shape boundary state gives unit incoming Gram and conjugate leakage below 3e-24 on both meshes. The regulated transfer remains below 0.026%. Iterating the compact transfer adjoint times transfer gives 81% and 89% best-channel transfer, with nearly equal input norms for the two frequencies. Fine-mesh transfer of either held coarse seed drops below 0.31% for three canonical spin matchings. Four outgoing spin windows and analytic oscillator checks support the distinction. See [construction, reproduction and results](../output/SPINFOAM_COMPACT_BOUNDARY_COVARIANCE.md).

### Fixed-mesh Gaussian composition with tensor seam ports

The unprobed 24-step cap kernel can be reconstructed from two independently built 12-step cap kernels at resolution 240. The spin and shape cut leaves a 0.322% mixed-block discrepancy. Retaining the tensor source ports and projecting out four numerically decoupled seam directions reduces the full kernel mismatch to 6.76e-11. Positive Abel damping yields the same normalized transfer and exposes a delta^(-2) volume factor. Absolute phase and normalization, the canonical status of the four directions and transport across different spatial discretizations remain open. See [the sewing and null-volume audit](../output/SPINFOAM_COMPACT_SLAB_SEWING.md).

### Geometric reduction and associative slab gluing

At a second momentum and an 8 + 16 split the quadratic kernel still composes to about 3e-11. The four flat directions have a spin-position projection predicted by the intrinsic Regge area Jacobian, tangential displacements and TT cap lengths intersected with the actual spin section. Their complex orthogonal complement sews with positive real precision on 28 oscillators and retains the direct tensor transfer. Two coordinate slices agree after their Jacobians, and both orders of gluing three slabs agree in the seam log-magnitude and phase. The earlier compact-only Regge source has a large symplectic defect in the reduced space. See [the geometry, normalization and reduced source tests](../output/SPINFOAM_COMPACT_SLAB_SEWING.md).

### Compact preparation of the tensor modes

A Gaussian projection on the four seam nulls prepares the direct Regge positive-frequency source subspace using compact spin and shape inputs. The gentler shared settings give 2.50–3.31% worst-case finite preparation probabilities and at least 93.4% conditional transfer on a coarse mesh and two fine momenta. A single integer Fourier profile fails the reciprocal-lattice norm test. Balanced rounding instead gives parity- and polygon-admissible spin assignments while controlling their retained Fourier errors. The preparation probabilities still refer to the continuous Gaussian model. See [the compact preparation and exact-label audit](../output/SPINFOAM_COMPACT_TENSOR_PREPARATION.md).
````
