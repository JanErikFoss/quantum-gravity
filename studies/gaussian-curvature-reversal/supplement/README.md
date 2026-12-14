# Gaussian curvature reversal · Supporting calculations

[Read the paper](../README.md) · [Original research excerpts](evidence.md)

## Reproduce the fits

From this directory run `julia --startup-file=no julia/verify_source.jl` with Julia 1.12.3. The [verifier](julia/verify_source.jl) uses LinearAlgebra, DelimitedFiles and Test. It passed 153 checks. It reads the reported matrices, fits directional responses and recomputes differences from the 84 printed source nodes. The tolerance for printed differences is four times binary64 epsilon times the weighted sum of absolute node values. This allows for transcription precision and cancellation. It does not control truncation of the stationary expansion.

## Input layout

- [First geometry](data/0.002/) has twelve fitted pair directions followed by three controls. The fit uses two predictor nodes per direction and the controls use four solved nodes.
- [Second geometry](data/0.005/) has ten fitted directions followed by two controls. Each uses four solved nodes.
- Each directions.tsv lists the normalized source coordinates, step size, complex stationary and Gaussian second derivatives and absolute Gaussian step change. NaN identifies a predictor row with no half-step comparison. Each nodes.txt follows the same direction order.
- The matrices fixed, shift and leading store the fixed-geometry response, its geometric correction and their sum. Real columns precede imaginary columns. The original files store more digits than the binary64 precision used for the final real eigenvalue calculations.
- The chart control reports the combined change before rounding the two large component changes. It cannot be recovered by adding those printed components.

## Data provenance

The [exporter](julia/export_source.jl) reads the two original trusted saddle response checkpoints and the named logs. The exporter and [fit routines](julia/audit_saddle_area_source_modes.jl) are adjacent in the assembled directory. The independent replay needs only the supplied text files. The large original checkpoints are external.

~~~sh
julia --startup-file=no julia/export_source.jl CHECKPOINT_DIRECTORY LOG_DIRECTORY NEW_OUTPUT_DIRECTORY
julia --startup-file=no julia/verify_source.jl NEW_OUTPUT_DIRECTORY
~~~

The original [paired predictor](julia/endpoint_balanced_source_predictor.jl) and [full stationary solver](julia/endpoint_full_saddle_area_source.jl) use the [shared research environment](../../../shared/README.md) and require the soft geometry, snapped labels, admissible domain and frame checkpoints. This review did not repeat those microscopic solves.

The historical second-geometry run failed after reporting the ten directions. Its fifth prefactor differs from the original control by about 3.79 × 10⁻¹² because QR changed the tested direction. The retained driver projects the original control into the QR basis. The portable replay checks both the disagreement and the reconstructed prediction. The five separate directions are validation computations on the same geometries, with no claim of blind selection.
