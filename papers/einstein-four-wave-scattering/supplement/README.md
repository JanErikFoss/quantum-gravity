# Reproducing the finite checks

These controls accompany *Einstein Four-Wave Scattering from Incoming Quantum States in Lorentzian EPRL Spin Foams*. They test finite identities, signs, distances, model examples and powers in the estimates. They do not evaluate the growing signed integral, establish uniform estimates or certify a joint geometric family.

## Replay

Extract [controls.zip](controls.zip) into a fresh directory, preserving its layout. In the extracted `113-bulk-tensors` directory start Julia 1.12.3 with `julia --startup-file=no` and paste the following. The 23 programs run in separate processes and require only Julia and its standard libraries. The archived paths resolve all local includes.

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
    "shell_interaction", "earlier_shell",
]
for program in programs
    file = program * "_check.jl"
    run(`$(Base.julia_cmd()) --startup-file=no --history-file=no --compiled-modules=existing --check-bounds=yes -t1 -O1 $file`)
end
~~~

For a single check from that same directory, use

~~~sh
julia --startup-file=no --history-file=no --compiled-modules=existing --check-bounds=yes -t1 -O1 earlier_shell_check.jl
~~~

## Reference replay

A clean extraction on 22 December 2026 passed 16,825 assertions. Each row counts the passed assertions reported by the Julia test sets for the named entry point. The tests also cover comparisons with other parameter schedules. The manuscript uses the single choice `b = c L^(-55)`.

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

## Provenance

The archive contains 84 Julia files copied byte for byte from research revision `3a8d97d933ad2f5b7f9b705d886c6f9f791edd86` under `Quantum gravity research/experiments/`, retaining paths relative to that directory. It contains the listed entry points and their local include dependencies. That revision is for provenance. No checkout of the research repository is needed. The SHA-256 digest of the ZIP is `71ae365a1340fcfef75600ebbddca843754a8516f24574c9afa32aa2d80937b3`.

For the original one-region comparison and controls use [the predecessor's fixed source release](https://github.com/JanErikFoss/quantum-gravity/tree/d27dbdd91794241f70cb98fcdbdf274d6ac58424/papers/einstein-four-wave-interaction/supplement). Its incident marks and removal schedule differ.
