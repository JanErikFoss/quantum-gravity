# Four-wave interaction · Reproduction guide

The article separates the regular phase comparison from the extra conditions needed for the nonlinear fourth cumulant. These tests concern finite identities, scale arithmetic and counterexamples. They do not verify the continuum estimates or evaluate the growing EPRL integrals.

## Replay

Extract [controls.zip](controls.zip) into an empty directory. Enter the extracted `113-bulk-tensors` directory. Leave the two sibling directories in place. Run the commands separately with Julia 1.12.3 and its standard libraries.

~~~sh
julia --startup-file=no --history-file=no --compiled-modules=existing --check-bounds=yes -t1 -O1 common_test_check.jl
julia --startup-file=no --history-file=no --compiled-modules=existing --check-bounds=yes -t1 -O1 common_star_check.jl
julia --startup-file=no --history-file=no --compiled-modules=existing --check-bounds=yes -t1 -O1 fine_detector_check.jl
julia --startup-file=no --history-file=no --compiled-modules=existing --check-bounds=yes -t1 -O1 angle_shift_check.jl
julia --startup-file=no --history-file=no --compiled-modules=existing --check-bounds=yes -t1 -O1 detector_transport_check.jl
~~~

| Entry point | Primary assertions | Interpretation |
| --- | ---: | --- |
| `common_test_check.jl` | 434 | Tests open rows, curvature symbols, normal integration at zero frequency and powers in the final estimate. |
| `common_star_check.jl` | 90 | Assembles a rational Lorentzian stellar subdivision independently of the first program. The last test set compares five clamped columns with all fifteen geometric columns. |
| `fine_detector_check.jl` | 109 | Checks scale exponents and the complex bilinear exchange, including the first derivative in the weak weight. |
| `angle_shift_check.jl` | 72 | Integrates a finite example by an exact product rule and checks a surviving finite term when the residue vanishes. |
| `detector_transport_check.jl` | 219 | Checks the calibrated detector on one history, a coupled Gaussian example, two strengths with the apparatus fixed and overlapping time windows. |

The stellar subdivision script also runs earlier tests that define its geometry. The 90 count covers its final test set only. All five entries passed from a fresh extraction on 20 December 2026. Use one OpenBLAS thread for the reference replay.

## Provenance

The 27 Julia files are copied without modification from the research snapshot `e2625e8a362cded15c2c3716ed99c59db2e401bf`, under `Quantum gravity research/experiments/`. The archive retains relative includes. No access to that checkout is required.

SHA-256 of the ZIP file is `93314876e02ae6268216b56a09afe4ea54cc3930ccfc1a16a451f388dbc9b69e`.

The source assertions correspond to the common geometric test (R2172), the nonlinear detector reduction (R2173) the finite correction example (R2155) and the calibrated detector (R2174). Some inherited geometric checks use floating point. Assertions about individual symbols cannot certify the uniform estimates over a refining family.
