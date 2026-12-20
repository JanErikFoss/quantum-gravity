# Four-wave interaction · Reproduction guide

The article separates the regular phase comparison from the extra conditions needed for the nonlinear fourth cumulant. These tests concern finite identities, scale arithmetic and counterexamples. They do not verify the continuum estimates or evaluate the growing EPRL integrals.

## Replay

Extract [controls.zip](controls.zip) into an empty directory. Enter the extracted `113-bulk-tensors` directory. Leave the two sibling directories in place. Run the commands separately with Julia 1.12.3 and its standard libraries.

~~~sh
julia --startup-file=no --history-file=no --compiled-modules=existing --check-bounds=yes -t1 -O1 nonlinear_regge_check.jl
julia --startup-file=no --history-file=no --compiled-modules=existing --check-bounds=yes -t1 -O1 fine_return_check.jl
julia --startup-file=no --history-file=no --compiled-modules=existing --check-bounds=yes -t1 -O1 four_waves_check.jl
julia --startup-file=no --history-file=no --compiled-modules=existing --check-bounds=yes -t1 -O1 common_test_check.jl
julia --startup-file=no --history-file=no --compiled-modules=existing --check-bounds=yes -t1 -O1 common_star_check.jl
julia --startup-file=no --history-file=no --compiled-modules=existing --check-bounds=yes -t1 -O1 fine_detector_check.jl
julia --startup-file=no --history-file=no --compiled-modules=existing --check-bounds=yes -t1 -O1 angle_shift_check.jl
julia --startup-file=no --history-file=no --compiled-modules=existing --check-bounds=yes -t1 -O1 detector_transport_check.jl
julia --startup-file=no --history-file=no --compiled-modules=existing --check-bounds=yes -t1 -O1 packet_family_check.jl
julia --startup-file=no --history-file=no --compiled-modules=existing --check-bounds=yes -t1 -O1 cut_rotation_check.jl
~~~

| Entry point | Primary assertions | Interpretation |
| --- | ---: | --- |
| `nonlinear_regge_check.jl` | 63 | Tests the face counts, flat variations, quadratic metric polynomials and constant-curvature normalization on one periodic template. |
| `fine_return_check.jl` | 183 | Checks rational exponents for the incident and returning waves at d = 13, 13.5 and 14. |
| `four_waves_check.jl` | 40 | Tests the right-angle kernel, the three signed exchanges, all current conservation identities, pure gauge substitutions and two oblique configurations. |
| `common_test_check.jl` | 434 | Tests open rows, curvature symbols, normal integration at zero frequency and powers in the final estimate. |
| `common_star_check.jl` | 90 | Assembles a rational Lorentzian stellar subdivision independently of the first program. The last test set compares five clamped columns with all fifteen geometric columns. |
| `fine_detector_check.jl` | 109 | Checks scale exponents and the complex bilinear exchange, including the first derivative in the weak weight. |
| `angle_shift_check.jl` | 72 | Integrates a finite example by an exact product rule and checks a surviving finite term when the residue vanishes. |
| `detector_transport_check.jl` | 219 | Checks the calibrated detector on one history, a coupled Gaussian example, two strengths with the apparatus fixed and overlapping time windows. |
| `packet_family_check.jl` | 88 | Tests the oriented response matrices, complex changes of basis, consistency on overlapping lists, rank costs and a finite spectral projection. |
| `cut_rotation_check.jl` | 188 | Tests the change from one shared spin record to two interior records by direct matrix inversion and a separate expansion of the connected Wick moment. |

The stellar subdivision script also runs earlier tests that define its geometry. The 90 count covers its final test set only. All ten entries passed with 1,486 primary assertions from a fresh extraction on 20 December 2026. Use one OpenBLAS thread for the reference replay.

## Provenance

The 40 Julia files are copied without modification from the research snapshot `f3d5608bbb78ca3c62ffb961151ede628caee559`, under `Quantum gravity research/experiments/`. The archive retains relative includes. No access to that checkout is required.

SHA-256 of the ZIP file is `b0c196e07603fd44f99cbfc24291ba2fdc6613151278800f0b5e229769949d73`.

The source assertions correspond to the metric expansion (R1866), refinement estimates (R2161), the continuum kernel (R1889), the common geometric test (R2172), the nonlinear detector reduction (R2173), the finite correction example (R2155), calibration on a fixed list (R2174), the apparatus defined before the choice of packets (R2175) and the cut rotation (R2177) in the [review guide](review.md). The last two rotation checks, the seven projection checks and some inherited geometric checks use floating point. Assertions about individual symbols cannot certify the uniform estimates over a refining family.
