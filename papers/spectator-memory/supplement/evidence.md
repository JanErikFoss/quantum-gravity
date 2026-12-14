# Recursive compression of spectator return amplitudes

[Manuscript](../README.md) · [Supplement](README.md)

These excerpts preserve original notation and historical cross-references. Commands and paths inside them refer to the originating workspace. SHA-256 covers the cited lines joined by LF without a final newline.

## README.md lines 27619-27678

Source file · Quantum gravity research/README.md

SHA-256 · 18bfbbc60d2916450004861838c9450ce2a31e9b2ab8811a75d87b058c2bb931

````text
### Positive preparation norm and spectator interference

Integrating on the eight shared spin coordinates gives a positive variational calculation for the rounded-cell preparation. The weakest numerical preparation brackets are 2.494–2.500% on the coarse mesh and 3.304–3.312% at the alternate fine momentum. The full fundamental output Gram remains close to its continuous Gaussian comparator. At matched physical momentum, inserting a single dressed spectator vacuum at the midpoint keeps only 24.8% and 43.7% of the vacuum output on the respective meshes. The lost branch interferes with the retained branch and is required for composition. See [the fibre norm, positive variational bracket, and spectator occupation test](../output/SPINFOAM_SPIN_FIBRE_AND_SPECTATOR_NORM.md).

### Spectator occupations and delayed tensor response

The Gaussian left-slab kernel, restricted to the four tensor inputs, has eight physical input and output labels combined. Undoing the local spectator squeeze eliminates its pure spectator quadratic block. The spectator coordinates then occur only through the column span of their cross block with those eight physical labels. This bounds the spectator support by eight oscillator modes for any incoming tensor state with the prescribed spectator vacuum. At the first three matched resolutions, keeping all occupations through eight changes the output tangent by at most 0.55%, 0.047% and 0.0019% in Hilbert-space norm, respectively. This is a distinct truncation of the number of quanta, with their phases retained. [Finest-mesh oscillator audit](../output/SPINFOAM_SPECTATOR_OCCUPATIONS_960.txt)

For a repeated-slab test, propagate the normalized reference Gaussian through each cut. If its Bargmann matrix is \(Z\), the tangent coefficients have Gram \((I-ZZ^\dagger)^{-1}\). An incoming linear source \(h\) is mapped exactly to \(B(I-ZC)^{-1}h\), where \(B\) is the output–input block and \(C\) the input–input block of the Gaussian kernel. Once normalized by the vacuum, the two-slab tangent Gram agrees with the existing two-cut audit to better than \(10^{-15}\) in all four cases. At each cut the tensor axes are the four existing Regge tensor sources in the tangent metric. Their orthogonal complement defines the spectators. The test follows the complex amplitudes that leave these tensor axes, propagate solely in the spectators for a chosen duration and return to the tensor axes. It also compares the complete tensor transfer with coherent reinjection allowed.

The eight-mode basis generated only by the adjacent source and readout misses delayed paths. Retaining the leading six left singular vectors of the source directions propagated from the present and preceding three cuts restores them on these archives. The basis uses only earlier transfers, and the final readout uses the regulated right cap. The table gives absolute operator-norm errors for twelve slabs. The underlying complete tangent transfer has norm close to one.

| Cells and momentum | Worst delayed return error, adjacent eight | Worst delayed return error, past four cuts and six modes | Complete tensor transfer error, past four cuts and six modes |
| --- | ---: | ---: | ---: |
| 240, matched | 4.89e-3 | 4.13e-7 | 2.66e-6 |
| 480, matched | 2.51e-4 | 1.36e-11 | 1.53e-10 |
| 960, matched | 2.89e-6 | 7.14e-14 | 7.08e-13 |
| 360, alternate | 6.90e-4 | 1.14e-13 | 9.00e-13 |

The delayed-return matrix at the middle cut is the product of a past source matrix and a future readout matrix. Its sixth singular value ranges from 2e-5 to 4e-3 at twelve slabs, and its seventh is no larger than 7.3e-11. This is a finite-horizon numerical separation. The source and readout split, moving vacuum, repeated Gaussian bulk kernel and regulator define its scope. The extraction combines dynamical coarse-to-fine embeddings with reachability and observability in linear model reduction. [Dittrich and Steinhaus](https://arxiv.org/abs/1311.7565) [Moore](https://doi.org/10.1109/TAC.1981.1102568) [Four-archive replay](../output/SPINFOAM_SPECTATOR_MEMORY_CAUSAL.txt)

The polar part of the eight-dimensional refinement map gives an isometric identification in the dressed spectator coordinates. Moving the leading six with that isometry gives a worst first-refinement tangent error of 0.43% across the three tested preparations. The original source map gives 0.021% on the same tests, and the local modes give 0.021% after rounding to two significant figures. Finding an isometric embedding that also preserves the stronger accuracy is an open problem. [Isometry and paired source-map replay](../output/SPINFOAM_KERNEL_MODE_ISOMETRY_120_240.txt)

Run from this directory using the bundled Julia runtime and the retained archives.

```powershell
$env:JULIA_DEPOT_PATH = (Resolve-Path 'vendor/runtime/depot').Path
$julia = './vendor/runtime/julia-1.12.3/bin/julia.exe'
& $julia --startup-file=no --project=vendor/Effective-Spinfoam audit_native_spectator_memory.jl `
    .native-compact-unprobed-120-240-6.jls .native-compact-unprobed-120-240-12.jls
```

The other equal-split archive pairs use `240-12` and `240-24`, or `480-960-24` and `480-960-48`. For the alternate momentum pass the three archives ending in `240-360-8`, `240-360-16` and `240-360-24`. Setting `SPINFOAM_MEMORY_SLABS=32,64` runs the extended repetition test. At 64 slabs, the six-mode error in complete tensor transfer was 6.25e-6 on the 240-cell mesh and 5.73e-12 on the 960-cell mesh. The worst delayed return errors were 4.13e-7 and 7.14e-14. The next physical test is whether the same effective support survives independently assembled, nonidentical interior slabs and the first non-Gaussian corrections. The exact spin measure, normalization of physical probabilities and recovery of nonlinear low-energy GR remain separate requirements. [Extended repetition log](../output/SPINFOAM_SPECTATOR_MEMORY_LONG.txt)

### Unequal-duration slabs and recursive spectator retention

The alternate-momentum archive has independently assembled 8- and 16-step slabs. At fixed total duration, the cuts `8+8+16+16` and `8+16+8+16` reproduce the standalone 48-step tangent Gram to relative errors of 1.31e-10 and 9.78e-11. The vacuum covariance agrees within 6e-11 in relative Frobenius norm. This comparison uses the same gauge quotient, Gaussian preparation and final window as the original two-slab calculation. The archived comparison does not include the absolute normalization of the microscopic spin amplitudes.

Across both orderings of 64 unequal-duration slabs, the worst delayed-return error was 9.49e-9 with six modes from the preceding four cuts. The corresponding error in the complete tensor transfer was 1.66e-7 or smaller. With eight modes the complete-transfer error was below 6e-11. A second update stores only the preceding six directions and their singular values. It propagates this factor of the reachability Gram, appends the current tensor sources and truncates the result by SVD. On the same 64-slab checks the six-mode errors were at most 9.49e-9 for delayed returns and 1.65e-7 for complete transfer. No future readout enters the mode choice. [Mixed-duration and recursive replay](../output/SPINFOAM_SPECTATOR_MEMORY_MIXED_VERIFIED.txt)

```powershell
$env:SPINFOAM_MEMORY_SLABS = '2,4,8,12,32,64'
& $julia --startup-file=no --project=vendor/Effective-Spinfoam audit_native_spectator_memory.jl `
    .native-compact-unprobed-240-360-8.jls .native-compact-unprobed-240-360-16.jls `
    .native-compact-unprobed-240-360-24.jls .native-compact-unprobed-240-360-48.jls
```

The next nonlinear comparison needs a momentum-conserving triad and an independently evaluated three-point observable. The contribution of a cubic insertion can contain terms with spectators on several legs, so one can compare the whole cut tensor and its contraction after propagating each leg in its own momentum sector. The existing microscopic shape-vertex audit evaluates oblique triads and independently checks cubics across a joined cut. This provides a starting point for projecting the cubic response against the Gaussian spectator basis. Keeping just the single momentum of the quadratic transfer would omit allowed intermediate momentum channels. [Microscopic cubic code](audit_spinfoam_full_interface_shape_cubic.jl) [Rovelli and Zhang's Euclidean three-point calculation](https://arxiv.org/abs/1105.0566)

### Held cut directions for the microscopic cubic response

The cubic audit uses the stationary quadratic spin, shape and intrinsic metric coordinates in three momentum sectors that sum to zero. The 28 cut coordinates on each leg consist of 12 area-compensated shape directions, 12 auxiliary spin coordinates and four intrinsic length directions after the tangential quotient. The coordinate scales are set from the training responses, one scale for each of the three blocks. Neither the cubic response nor the quadratic solution at the test cut enters the held basis. Independent past and future tensor sources at two earlier cuts give eight training columns. The coordinates are matched by face and edge keys and checked for consistent shape and metric bases. These directions are classical stationary cut coordinates, distinct from the earlier Fock-space spectator modes.

The full split and uncut six-term hybrid responses agree to better than 6e-11 on the eight- and sixteen-layer cases. The hardest numerical issue appears in the projection itself. Let \(A\) be the gauge-fixed stationary matrix, \(F\) the scaled cut readout, and \(W\) an orthonormal basis for the discarded coordinates. The exact constrained correction, when defined, is \(-A^{-1}F^\dagger W(W^\dagger FA^{-1}F^\dagger W)^{-1}W^\dagger F x\). Computing this response once per leg replaces the separate bulk factorization for every candidate basis. The core constrained solve agrees with direct subspace elimination on a well-conditioned complex test to 5.1e-15.

On the sixteen-layer case the six-direction constraint block has condition numbers between 3.7e17 and 5.7e17. Inverting it without a rank cutoff changes the cubic by 259%. Using a threshold of 1e-9 relative to its largest singular value keeps 21 of the 22 discarded constraint responses on each leg, leaves the actual pin residual below 1.8e-12 in scaled coordinates and gives relative cubic error 6.21e-5 across all eight polarization combinations. Raising the threshold to 1e-6 gives 6.22e-5 but leaves a larger pin residual. The quadratic near-null direction therefore has to be resolved before treating a hard pin as a physical truncation.

| Layers and momentum triad | Four held directions | Six held directions | Eight held directions |
| --- | ---: | ---: | ---: |
| 8, first oblique triad | 4.72e-3 | 4.82e-3 | 7.48e-4 |
````
