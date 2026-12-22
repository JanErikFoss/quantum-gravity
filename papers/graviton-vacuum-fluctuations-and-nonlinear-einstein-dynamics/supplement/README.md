# Reproducing the finite checks

These controls accompany *Graviton Vacuum Fluctuations and Nonlinear Einstein Dynamics from Lorentzian EPRL Spin Foams*. They test finite identities, signs, distances, model examples and powers in the estimates. They do not evaluate the growing signed integral, establish uniform estimates or certify a joint geometric family.

## Replay

Extract [controls.zip](controls.zip) into a fresh directory, preserving its layout. In the extracted `113-bulk-tensors` directory start Julia 1.12.3 with `julia --startup-file=no` and paste the following. The 71 programs run in separate processes and require only Julia and its standard libraries. The archived paths resolve all local includes.

~~~julia
ENV["OPENBLAS_NUM_THREADS"] = "1"
programs = [
    "incident_scattering", "parallel_scattering", "terminal_slope",
    "terminal_depth", "driven_legs", "forced_motion",
    "direct_current", "remote_wave", "remote_launch",
    "active_pivot", "active_channels", "return_packets",
    "triangle_current", "signed_return", "derivative_trace",
    "pole_secant", "profile_screen", "parallel_current",
    "sheet_release", "collar_change", "pole_shell",
    "shell_interaction", "earlier_shell", "recorded_tree",
    "terminal_calibration", "phase_probes", "stencil_probes",
    "array_recovery", "patch_yield", "position_response",
    "radiation_gate", "pointer_leakage", "interaction_leakage",
    "driven_compatibility", "collision_einstein", "driven_tides",
    "radiative_test", "radiative_slice", "vacuum_moments",
    "entrance_readout", "soft_fluctuations", "tidal_reference",
    "soft_preparation", "soft_dynamics", "soft_scattering",
    "long_tides", "soft_quadratures", "tidal_transfer",
    "late_tides", "driven_readout", "joined_electric",
    "stack_tides", "shell_vacuum", "motion_mass",
    "projected_width", "paired_optimum", "spin_cycle",
    "curvature_trace", "exit_precision", "harmonic_recursion",
    "harmonic_tides", "remote_tides", "tidal_window",
    "selected_scattering", "all_pole_cuts", "band_loss",
    "weight_frontier", "laboratory_release", "detector_split",
    "end_loss", "motion_slice",
]
for program in programs
    file = program * "_check.jl"
    run(`$(Base.julia_cmd()) --startup-file=no --history-file=no --compiled-modules=existing --check-bounds=yes -t1 -O1 $file`)
end
~~~

For a single check from that same directory, use

~~~sh
julia --startup-file=no --history-file=no --compiled-modules=existing --check-bounds=yes -t1 -O1 tidal_window_check.jl
~~~

## Where to start

- For the local equation and its sign run `collision_einstein`. For passage from early to late curvature and the separate covariance range run `driven_readout`, `shell_vacuum`, `remote_tides` and `tidal_window`.
- For the common four-wave result run `selected_scattering`. For release at the detectors and both physical ends run `detector_split` and `end_loss`. For the separate transverse-weight extension run `motion_slice`.
- The earlier group through `earlier_shell` tests the underlying incoming-state and layer calculations, including the zero extra phase option. The position and recovery checks concern the appendix only.
- Some programs deliberately include alternative weights, failed estimates and illustrative finite matrices. Their presence in the archive does not extend the theorems to those cases.

## Reference replay

The 71 entry points passed 41,232 assertions on 22 December 2026 using Julia 1.12.3. Each count includes any repeated test sets run by that entry point. Research record numbers identify provenance only. All programs and their local dependencies are in the archive.

| Entry point | Passed | Research record |
| --- | ---: | --- |
| `incident_scattering_check.jl` | 158 | R2270 |
| `parallel_scattering_check.jl` | 247 | R2321 |
| `terminal_slope_check.jl` | 137 | R2339 |
| `terminal_depth_check.jl` | 147 | R2342 |
| `driven_legs_check.jl` | 2055 | R2387 |
| `forced_motion_check.jl` | 568 | R2388 |
| `direct_current_check.jl` | 3851 | R2389 |
| `remote_wave_check.jl` | 443 | R2390 |
| `remote_launch_check.jl` | 423 | R2391 |
| `active_pivot_check.jl` | 453 | R2392 |
| `active_channels_check.jl` | 602 | R2393 |
| `return_packets_check.jl` | 869 | R2394 |
| `triangle_current_check.jl` | 360 | R2395 |
| `signed_return_check.jl` | 935 | R2396 |
| `derivative_trace_check.jl` | 1032 | R2397 |
| `pole_secant_check.jl` | 428 | R2398 |
| `profile_screen_check.jl` | 546 | R2399 |
| `parallel_current_check.jl` | 751 | R2400 |
| `sheet_release_check.jl` | 335 | R2407 |
| `collar_change_check.jl` | 271 | R2408 |
| `pole_shell_check.jl` | 945 | R2409 |
| `shell_interaction_check.jl` | 1137 | R2410 |
| `earlier_shell_check.jl` | 132 | R2411 |
| `recorded_tree_check.jl` | 639 | R2414 |
| `terminal_calibration_check.jl` | 870 | R2421 |
| `phase_probes_check.jl` | 895 | R2433 |
| `stencil_probes_check.jl` | 294 | R2434 |
| `array_recovery_check.jl` | 408 | R2435 |
| `patch_yield_check.jl` | 859 | R2436 |
| `position_response_check.jl` | 830 | R2437 |
| `radiation_gate_check.jl` | 1516 | R2438 |
| `pointer_leakage_check.jl` | 913 | R2439 |
| `interaction_leakage_check.jl` | 572 | R2440 |
| `driven_compatibility_check.jl` | 476 | R2447 |
| `collision_einstein_check.jl` | 338 | R2448 |
| `driven_tides_check.jl` | 541 | R2449 |
| `radiative_test_check.jl` | 1181 | R2450 |
| `radiative_slice_check.jl` | 925 | R2451 |
| `vacuum_moments_check.jl` | 743 | R2452 |
| `entrance_readout_check.jl` | 260 | R2453 |
| `soft_fluctuations_check.jl` | 364 | R2454 |
| `tidal_reference_check.jl` | 508 | R2455 |
| `soft_preparation_check.jl` | 320 | R2457 |
| `soft_dynamics_check.jl` | 666 | R2458 |
| `soft_scattering_check.jl` | 199 | R2459 |
| `long_tides_check.jl` | 166 | R2461 |
| `soft_quadratures_check.jl` | 782 | R2462 |
| `tidal_transfer_check.jl` | 144 | R2463 |
| `late_tides_check.jl` | 174 | R2465 |
| `driven_readout_check.jl` | 144 | R2466 |
| `joined_electric_check.jl` | 39 | R2467 |
| `stack_tides_check.jl` | 79 | R2468 |
| `shell_vacuum_check.jl` | 90 | R2469 |
| `motion_mass_check.jl` | 624 | R2507 |
| `projected_width_check.jl` | 326 | R2510 |
| `paired_optimum_check.jl` | 670 | R2512 |
| `spin_cycle_check.jl` | 341 | R2513 |
| `curvature_trace_check.jl` | 250 | R2520 |
| `exit_precision_check.jl` | 308 | R2524 |
| `harmonic_recursion_check.jl` | 678 | R2525 |
| `harmonic_tides_check.jl` | 293 | R2528 |
| `remote_tides_check.jl` | 196 | R2529 |
| `tidal_window_check.jl` | 512 | R2530 |
| `selected_scattering_check.jl` | 159 | R2531 |
| `all_pole_cuts_check.jl` | 845 | R2532 |
| `band_loss_check.jl` | 441 | R2533 |
| `weight_frontier_check.jl` | 810 | R2534 |
| `laboratory_release_check.jl` | 371 | R2535 |
| `detector_split_check.jl` | 474 | R2536 |
| `end_loss_check.jl` | 621 | R2537 |
| `motion_slice_check.jl` | 553 | R2538 |

## What to check in the position reconstruction

The seven programs from `recorded_tree` through `position_response` exercise the recorded tree, history assignments, phase and curvature probes, Gaussian response, patch weights and polynomial extrapolation. `position_response_check.jl` includes the two-variable disturbance example and tests the interpolation degree and weights. The next two programs check the free radiation comparison and recovery examples, including cases outside the manuscript. The interaction leakage program checks the feedback bound, including the finite Gram normalization, a factorized control and interpolation. Its spectral checks use floating-point tolerances and its interpolation checks use rational arithmetic. The reference count includes setup assertions repeated across programs. The proof uses one particular patch size and no intermediate measurement. The archive also checks alternatives that are outside the stated theorems.

## Provenance

The archive contains 191 Julia files from research revision `551814b22b85d5a6291a10305ec12b051562409c` under `Quantum gravity research/experiments/`. Paths are relative to that directory, and line endings are normalized to LF. The archive preserves all 107 original sources and adds the controls for the enlarged preparation, curvature response and displacement estimates. No checkout of the research repository is required. The SHA-256 digest of the ZIP is `4f4427017e6eb514590633998b57e2473793a24ddf9902538cd41d29f5a7a0dd`.

For the original one-region comparison and controls use [the predecessor's fixed source release](https://github.com/JanErikFoss/quantum-gravity/tree/d27dbdd91794241f70cb98fcdbdf274d6ac58424/papers/einstein-four-wave-interaction/supplement). Its incident marks and removal schedule differ.
