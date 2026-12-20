# Four-wave interaction · Reproduction guide

The [manuscript](../recovering-the-einstein-four-wave-interaction-in-lorentzian-eprl-spin-foams.pdf) gives the argument for one prepared family on pages 1–10, followed by a proof guide, the boundary estimate and Appendices A–K. The controls test finite identities, examples, signs and scale arithmetic used throughout the paper. They do not evaluate a growing spin sum or prove the uniform estimates. See the [review guide](review.md) for the mathematical dependencies and a second set of exact checks.

## Replay

Extract [controls.zip](controls.zip) into an empty directory. Enter the extracted `113-bulk-tensors` directory. Keep its two sibling directories in place. All twenty entry points use Julia 1.12.3 with standard libraries. The reference run uses one Julia thread and one OpenBLAS thread. Set `OPENBLAS_NUM_THREADS=1` in the environment. For a single check, run

~~~sh
julia --startup-file=no --history-file=no --compiled-modules=existing --check-bounds=yes -t1 -O1 four_waves_check.jl
~~~

For a full replay, paste this block into a fresh Julia session in that directory. Each program gets a separate process. This prevents reuse of definitions from previous tests.

~~~julia
ENV["OPENBLAS_NUM_THREADS"] = "1"
programs = [
    "nonlinear_regge", "fine_return", "four_waves", "common_test",
    "common_star", "fine_detector", "angle_shift", "detector_transport",
    "packet_family", "cut_rotation", "slab_mesh", "free_strain",
    "exit_traction", "metric_dispersion", "exterior_contact", "mixed_continuum",
    "counting_grid", "spin_selection", "strain_metric", "common_pole",
]
for program in programs
    file = program * "_check.jl"
    run(`$(Base.julia_cmd()) --startup-file=no --history-file=no --compiled-modules=existing --check-bounds=yes -t1 -O1 $file`)
end
~~~

## Expected results

| Entry point | Assertions counted | Interpretation |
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
| `slab_mesh_check.jl` | 122 | Tests the unperturbed walls and cuts, parity signs and multiplicity. The exact parent checks in the review guide use the particular bases of Appendix A. |
| `free_strain_check.jl` | 250 | Tests the half-space longitudinal mode, angular mean and shear constants used in Lemma 23. |
| `exit_traction_check.jl` | 194 | Checks the common traction on a tilted end and the sign of the displacement. |
| `metric_dispersion_check.jl` | 62 | Tests all ten metric polarizations and the frequency margin used in Appendix E. |
| `exterior_contact_check.jl` | 204 | Tests a moving output and projection terms in a finite fourth derivative. |
| `mixed_continuum_check.jl` | 1,015 | Compares dyadic bounds and the powers of the incoming remainder in Appendix J. |
| `counting_grid_check.jl` | 577 | Checks extensions with fixed rim, the phase grid within a parity class and the localization exponents. |
| `spin_selection_check.jl` | 452 | Tests both endpoints of the translated grids, closure and the number of summation differences. |
| `strain_metric_check.jl` | 124 | Compares the spin Gram matrix and direct displacement strain. Checks the Hardy and first derivative estimates. |
| `common_pole_check.jl` | 146 | Checks the inverse and separate Laurent coefficients on a finite moving section. |

The 20 processes passed on 21 December 2026 from a fresh extraction. They reported **6,156 assertions including inherited tests**. The table counts 4,632 after omitting the 1,506 setup assertions run before the final 90 in `common_star_check.jl` and the nine assertions of `lattice_signs_check.jl` repeated inside each of `slab_mesh_check.jl` and `counting_grid_check.jl`. The counts carry no statistical confidence interpretation. Some finite matrix, projection, geometry and rotation controls use floating point. The [additional checks](review.md#additional-exact-checks) use exact arithmetic and give 138 passes separately, including source elimination, distinct packets, record changes and three proof checks.

## Provenance

The 64 Julia files are copies of the Git blobs in research commit `b50ee97137b91809f60ff88b2a107e5f1237dcf0` under `Quantum gravity research/experiments/`. The archive includes the relative dependencies of every listed entry point. No research checkout or network connection is needed for replay.

SHA-256 of the archive is `c067a97258b666926435588b9a2c0a4c6231069e92e30d2a2cd29a3d3de17cfd`.

The [paper overview](../README.md) gives the LaTeX build command. The commit printed in the paper pins the archive and this guide in the papers repository. Its identifier differs from the research commit above.
