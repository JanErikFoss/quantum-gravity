# From integrated cells to the reference-coupling test

The [calculation in Section 14](latex/reference.tex) starts with a sufficient matrix of mixed norms. The matrix and its consequences have different evidence. The [complete interval comparison](julia/r292_all.jl) verifies the last residual bound given two entry estimates, then propagates the supplied matrix. It does not estimate the physical matrix from raw frame draws.

## Inputs to audit

Research revision `7cf1554370b5ede936d9c5e14ca1edc73f34e454`, experiment `109-refinement`, fixes the following evidence. Each sampled piece has nominal failure allowance 0.01. The union bound needs no independence between pieces. Each individual guarantee still requires its own sampling law, valid simultaneous selection rules, control of bias and the quoted arithmetic allowances. Reusing a pilot in a final test or missing a family of orderings can invalidate this accounting. The 0.92 figure gives no posterior probability for a physical conclusion.

| Study | Imported evidence | Specific issue for independent review |
| --- | --- | --- |
| R273 | Low-label integrated cells | Ten real means, simultaneous Hoeffding radius 0.01758651, ordered orbit phases |
| R274 | Cycle and two-edge path comparisons | Conditioning on the common frame and uniform angle estimate |
| R277 | Five occupied edges | Corrected upper score only, excluding the exploratory wrong-sign intervals |
| R279 | Fully occupied graph through doubled label 24 | Joint evaluation of representatives on six streams, simultaneous coverage |
| R281 | Triangle with three attached spins | Support restriction and crossed trace orientation |
| R283 | Attenuation through a trivalent node | Transition to the magnetic envelope and its dimension range |
| R285 | Old-dimension and distant-center estimates | Cancellation in the envelope, uniformity of the tail |
| R286 | Two crossed frame scores and the coefficient 0.025 | Fresh seeds 1286101–1286106 with 1,048,576 accepted draws each, clipping at 768, correction 0.0024 including arithmetic allowance 0.00001 |

The sampling programs, raw draws and full prior interval derivations are outside this supplement. Treat the matrix as a hypothesis when working from this repository alone. Other analytical inputs to the reduction include the active frame marginal (R276), spectator and diagonal estimates (R282), and opposite trace placements (R290). The rate and occupation proofs preceding Section 14 do not rely on this ledger.

## Numerical inputs and pass criteria

Use the [guide commands](README.md) with standard binary64 arithmetic and no fast math. The files are extracted from the research revision above. In the paper copy the final two assertions in `r292_all.jl` require the stronger bounds 0.982 and 1/256.

1. [R292 radial and tail inequalities](julia/r292_paired.jl) give upper values below 17.4 and 41.8035 for the two radial comparisons. For old dimensions 31 ≤ A ≤ B the two ranges at B ≥ 1280 cost less than 2.60. The distant center tail at B < 1280 costs less than 0.55.
2. [Grouped dimensions](julia/r292_boxes.jl) use widths obtained by rounding the lower endpoint divided by 24, at least one, with even widths at least two on output dimensions. Check 92 old bins through 1279, 138 center bins through 2559 and 132 output bins through 3840. Include a bin whenever its range meets the relaxed fusion interval. Compare with [direct examples](julia/r292_checkboxes.jl).
3. The box calculation assumes correctly rounded positive operations with normal intermediates and integer products in range. The inner sums use at most 3,840 additions for weights, 132 for the rim, 132² for the spokes and 138 for centers. Even allowing a million unit roundoffs for a path through the powers and sums gives a relative loss below the inflation allowance. Convert the binary result to an exact rational and multiply by 1.000001 before the high power. Require its 25th power times the 27th power of the upper old dimension product to be below 2.61⁷⁵. All 4,278 pairs passed. The largest displayed diagnostic was 2.601253783 at [86,89] × [90,93]. The printed cube root does not decide acceptance.
4. Disjoint center ranges combine in cubes. The 2.62 bound fits the last residual allowance 2.734. The earlier squared budget is 0.312594 + 0.383² + 0.136² + 0.103² = 0.488388. Adding 0.394² and 2.62² stays below 2.75². These budgets come from prior comparisons, with the other entries supplied directly as in Section 14.
5. The [class recurrence](julia/r284_profile.jl) splits the last class at 31 and sets only the last diagonal to 2.75. Expect a maximum near 0.981942848 at class triple (4,4,4). Four [vacuum iterations](julia/r271_basin.jl) from the looser squared start 9/4 give 0.0023904914. Compare this squared value to 1/256 before using the unsquared threshold 1/16.

## Where the boundary checks stop

[R293](julia/r293_validate.jl) tests propagation, the pinned projection, matched and mismatched local maps and aging support. The R258 even-ring identity and its inequality for the physical cell still require an independent phase and normalization audit. [R294](julia/r294_validate.jl) tests the fixed spin list, alternating Gram formulas and complex-source identities on small signed examples. Its coefficient extraction recovers finite occupation variances. No lower bound on experimental signal strength, numerical detector depth or calibrated aging rate follows from those tests. Very small floating tail diagnostics may underflow. Use the symbolic bounds in the proofs.
