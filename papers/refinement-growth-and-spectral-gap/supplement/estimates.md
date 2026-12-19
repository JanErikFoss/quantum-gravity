# Local estimates behind the relative spectral gap

[Paper](../README.md) · [Reproduction guide](README.md) · [Download the supporting derivations and selected Julia sources](local-estimates.zip)

The uniform spectral bound **σ₂/σ₁ < 0.52** is conditional on the integrated leaf inequalities (L), real self-adjoint counting sewing and uniform absolute H2. The alternative in the paper retains fixed-depth H3 with an additional power of 0.03 at large dimensions. No statistical confidence event is used. The two parts of verification have different status.

* **Propagation.** The paper gives an analytical proof using a two-block perturbation inequality, scalar upper bounds and tail integrals. [envelopes.jl](julia/envelopes.jl) checks the displayed rational inequalities and the concentration controls. [ordered_check.jl](julia/ordered_check.jl) and [return_check.jl](julia/return_check.jl) independently replay the earlier comparison through dimension 40 and the routed domain. The earlier calculation is unnecessary for the new bound.
* **Integrated vertex.** The ZIP contains selected technical sources from research revision `55a9488d09e384514fd763e9354981fb6ba1de0a`, principally experiment 110. These preserve the original notation and provenance. References to omitted studies are marked as archive references. The ZIP includes a SHA256SUMS manifest. They include bounding arguments and verification code. They are not a standalone rerun of the complete integral audit. Some links and commands in the archived notes refer to older studies or exploratory files outside this selection.

## Reading the technical sources

Extract the archive into an empty directory. Start in `110-transfer-gap` with `ORDERED.md` (R511) and `RETURNS.md` (R513). The archived `PAPER.md` supplies model conventions and historical comparisons. Follow the dimension table in `AUDIT.md` for the bounds used by the ordered calculation. Earlier constants and alternate comparisons occur in those notes. The manuscript uses the following chain.

| Required estimate | Main files inside the archive | Review question |
| --- | --- | --- |
| Scalar entry, fixed depth and surplus decay | MASS, SCALAR, TAIL, LIMIT | Is the same normalized vertex used on every face, including the empty one? |
| Single active connector | TRIANGLE, PATHS, SPECTATOR, SINGLE | Are both spectator sectors covered at the change of bound? |
| Multiple active connectors through 7 | SCHUR, VACUUM, LAYERS, MAGNETIC | Are all ordered copies and both time directions bounded by the positive weights? |
| 8–15 | FAR, SHELL, TERMINAL | Do the finite rows meet the analytical output tail? |
| 16–80 | MODES, ENDPOINTS | Are the angular estimates valid on the full endpoint intervals? |
| 81–199 | SQUARED, MIXED | Are simultaneous upper and lower endpoint comparisons enclosed? |
| 200–999 | MIXED, INTERVALS | Does grouped fusion retain the full support? |
| 1,000–10,000 | FORCED, HEIGHT | Does every forced output carry the corrected dimension factor? |
| 10,001 through dimensions below 10²⁶ | ALLOCATION, FORCED, HEIGHT, MULTIPLICITY | Does the multiplicity estimate retain the angular width before integrating? |
| 10²⁶ and above | PAIR, TAIL, SCHUR | Does the weighted bound apply after closing the network in both orientations? |

The historical scaling error recorded in ALLOCATION invalidated a shortcut using a forced label. The present argument uses the replacements in FORCED and MULTIPLICITY. Replaying the older constants alone would miss that issue. The sampled route through R292 is also outside this proof.

## Independent replay of selected local comparisons

Extract the ZIP in a fresh working directory. Change into its `110-transfer-gap` directory. Keep the sibling folders in place. Each command starts a separate process. For a quick check run `magnetic_join.jl` first. It reads the packaged density table. The density program independently regenerates all 384 integer entries, checks them one by one and prints the sum 346361779757.

~~~sh
julia --startup-file=no --compiled-modules=existing --check-bounds=yes -t2 -O1 density.jl
julia --startup-file=no --compiled-modules=existing --check-bounds=yes -t2 -O1 magnetic_join.jl
julia --startup-file=no --compiled-modules=existing --check-bounds=yes -t2 -O1 angular_power.jl
julia --startup-file=no --compiled-modules=existing --check-bounds=yes -t2 -O1 multiplicity_check.jl
julia --startup-file=no --compiled-modules=existing --check-bounds=yes -t2 -O1 verify.jl
julia --startup-file=no --compiled-modules=existing --check-bounds=yes -t2 -O1 forced_check.jl
julia --startup-file=no --compiled-modules=existing --check-bounds=yes -t2 -O1 height_check.jl
julia --startup-file=no --compiled-modules=existing --check-bounds=yes -t2 -O1 rank_check.jl
julia --startup-file=no --compiled-modules=existing --check-bounds=yes -t2 -O1 fifth_check.jl
~~~

The height calculation can take several minutes. The small-dimension program reconstructs positive witnesses for 77 multiple-corner entries. It also prints a historical size-31 comparison near 0.544507451. The earlier 0.56 proof used the size-40 calculation below. The current 0.52 proof uses the scalar recurrence. The local runs are separate from the 50,028 assertions in the twelve main suites.

Optional historical programs can read older sampled controls. None is required by the commands above. To investigate the interval calculation, see INTERVALS.md. The interval generator creates a temporary table named upper.tsv in a new output directory three levels above its script, under output/spinfoam/110-transfer-gap/runs. Pass the printed directory to interval_check.jl. Use a disposable workspace with the archive extracted under two nested folders for these generators. The constant table generator can rewrite constant_prices.tsv. The archive is a technical source selection. A complete independent enclosure of every band remains an open review task.

## Checking the analytical argument

From the supplement directory run the following with Julia 1.12.3.

~~~sh
julia --startup-file=no --compiled-modules=existing --check-bounds=yes -t1 -O1 julia/envelopes.jl
~~~

For the first single-corner sum in the scalar recurrence, retain the 21 entries with exactly one scalar corner. For sorted dimensions (1, m, H) with 2 ≤ m ≤ H ≤ 7, divide the printed integer by 1000H. The other 56 triples have three active corners. For H from 2 through 7 their respective bounds are 0.214, 0.170, 0.169, 0.163, 0.163 and 0.145. These six numbers already include the dimension factor. They also bound the first 21 entries after division.

The first step retains the single-corner coefficients through 31. Later sums use six terms and an integral bound on the tail. The 113 assertions check the arithmetic, finite generating-function examples and two counterexamples. The proof of concentration is analytical.

| Height | Active-center correction | Upper bound for all nonempty rims |
| ---: | ---: | ---: |
| 0 | 0.310 | 0.262 |
| 1 | 0.222 | 0.379 |
| 2 | 0.100 | 0.477 |
| 3 | 0.008 | 0.513 |
| 4 | Total remaining below 0.000063 | 0.514 |

The correction at height j enters the join to j+1. The second singular value in disk units stays below 0.515. Closing the sphere with an error below 0.002 gives 0.517/0.998 < 0.52. The argument does not provide a practical depth threshold. The small and large original connector bounds can be tested independently because their split is internal to the sum.

## Historical comparison through dimension 40

Use the commands in the [guide](README.md). The numerical values below are displays of bounds. The pass decisions use directed integer and rational calculations.

| Depth | Maximum rescaled active coefficient | Accumulated nontrivial-center bound |
| --- | ---: | ---: |
| 1 | 0.7155824144 | 0.3084291820 |
| 2 | 0.2914162762 | 0.5079195125 |
| 3 | 0.0421733165 | 0.5375330787 |
| 4 | 0.0010665705 | 0.5376180023 |
| 5 | 0.0000006766 | 0.5376180029 |

The table covers all ordered connector dimensions through 40, with integral majorants beyond. The remaining tail keeps the accumulated charge below 0.538. At depth five the routed upper bound is 0.0004624537. This is a disk estimate. It does not specify which subdivision depth makes the original sphere remainder less than 0.002.

In that earlier argument the isolated disk secondary ratio is at most 0.556. After sphere closure the final comparison is 0.558 / 0.998 < 0.56. The leading eigenvalue and the vacuum column use different units. Neither comparison specifies a physical time step.

For an additional negative control, run the following from the supplement directory.

~~~sh
julia --startup-file=no --compiled-modules=existing --check-bounds=yes -t1 -O1 julia/ordered_check.jl --control
~~~

This deliberately discards the subtraction for a dimension interval already accounted for. The test expects the deliberately weakened bound to fail its internal guard. Such failure says nothing about the measured spectrum.
