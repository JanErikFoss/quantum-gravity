# Lean companion for Lorentzian EPRL spin summability

The end-to-end growing-tube theorem is
`boundaryTensor_allGrowingTubes_summable` in
[GrowingCutBoundaryStates.lean](GrowingCutBoundaryStates.lean). It proves
absolute convergence of the projected Lorentzian EPRL 1-to-5 coefficient
at fixed exterior spins and arbitrary fixed boundary tensor, over all
fifteen growing cut tubes. The [proof map](GROWING_CUT_PROOF.md) records the
physical conventions, width bounds, axiom audit, and scope of reuse.
This is distinct from the full-width and unrestricted ten-spin problems.

## Four-point sector

This companion formalizes the [common-grid calculation in the paper](../../absolute-spin-summability-near-the-cuts-of-a-lorentzian-eprl-subdivision.pdf#page=10). The four-point quotient has one collapsed edge. The exponent budget combines powers for its surrounding daughter integrals, ray volumes, and integer label counts.

`FourPoint.lean` gives the rate constraints and the exact formulas from the [Julia replay](../checks/). The rational grid is the union of the cutoffs in the slow-spin and slack rates. The candidate attaining −89/2000 has slow-spin rate one, three duplicate pairs with both rates 7/20, and extra wall rate one.

`Chambers.lean` proves a general reduction for an objective that satisfies a local interpolation inequality. Vary every coordinate at one nongrid level together. Its two neighboring levels preserve weak coordinate order and cutoff constraints, as well as the duplicate-edge condition. If the objective is bounded by the larger of its two endpoint values, induction removes that nongrid level and reduces the bound to the common grid.

`mixedOrdered_secant` and `fastSorted_secant` check interpolation for the two daughter formulas and account for the weaker decay trace at a cutoff. `budget_map_le_max` combines those checks with the affine lattice and ray terms. `rateScore_grid` applies this bound to every admissible chamber. `rationalGridBound` covers every grid profile by verifying that enumeration up to permutation is sufficient.

`RealTransfer.lean` contains the two final declarations. `realBudgetBound` bounds the exponent by −89/2000 for all admissible real rates. `realMaximizingWitness` checks admissibility and equality at the profile above. `castBudget` checks that the real and rational formulas agree on rational inputs, including the choices at cutoffs.

This is a theorem about the shell exponent. The physical convergence inference assumes the uniform fast and mixed daughter integrals, the shared-ray volume estimates, and the spin-label counts from the [four-point derivation](../sector-notes/SPINFOAM_SATURATED_QUOTIENT_ENDPOINT.md). It also assumes those estimates retain their stated powers through dyadic rounding and all short/long markings. These inputs let the negative exponent absorb logarithmic factors and small power losses. The Lean theorem imposes no new hypotheses on the rate coordinates.

The pinned environment uses Lean 4.26.0 and mathlib at commit `2df2f0150c275ad53cb3c90f7c98ec15a56a1a67`. See the reproduction commands below. A cold build spends most of its time on the exact rational enumerations.

## Local-to-global convergence

`LocalToGlobal.lean` formalizes the absolute-convergence implication in Sections 2 and 3. It proves compactness of the normalized pseudometric space and repairs a finite label direction with triangle defect `δ` by adding `δ` to the off-diagonal entries and renormalizing. The resulting direction is within `δ` in the supremum metric. Compactness gives a finite union of open sets that covers every sufficiently late shell, even if its directions only approach the pseudometric space.

`summable_dyadic_spin_shells` assumes finite shell types, bounded triangle slack before normalization, and eventually summable mass bounds in the selected open regions. Its conclusion is summability over the disjoint union of shells. `quantitative_local_shell_tail` assumes polynomial times geometric local bounds and gives a tail of the same form in the dyadic shell index. To build this module separately, use `lake exe cache get Mathlib.Analysis.SpecificLimits.Normed Mathlib.Topology.Algebra.InfiniteSum.Real Mathlib.Topology.MetricSpace.Thickening Mathlib.Topology.MetricSpace.Pseudo.Pi Mathlib.Topology.Instances.Real.Lemmas Mathlib.Tactic`, then `lake build LocalToGlobal`.

## Full-width cut inputs

`CutRates.lean` verifies the strict overlaps between broad and narrow rate estimates at both cuts. It also proves that the slow triangle slack is at most the sum of the three errors between the slow labels and the absolute fast differences. This is the row-by-row restriction used in the 3+2 broad-region count.

`CutBudgets.lean` defines the exact broad-region shell ledgers in the [3+2 derivation](../sector-notes/SPINFOAM_CUT_FULL_WIDTH_32.md) and [4+1 derivation](../sector-notes/SPINFOAM_CUT_FULL_WIDTH_41.md). `grid32_exact` checks the 233,204 retained rational profiles with worst power −59/200. `grid41_exact` checks the 15,670 retained profiles with worst power −27/200, using all 81 signed slack choices. These are native evaluations of finite audits, so they trust Lean's compiled decision procedure. The explicit 3+2 witness is checked the same way. These declarations do not on their own prove that a profile is in a retained representative orbit or that arbitrary real rates reduce to the audited profiles.

`slowSlackLedger32` separates the large-label width saving `h-L` from the additional ray saving `(v-L)/2`. `spare41_le_pair` and `spare41_le_long_average` justify the common angular spare contribution when the geometric estimate supplies two distinct spare nodes or the all-long average. `CutLattice.lean` checks the product-window count conditional on the chosen observations. A root and signed differences on connected edges determine the fast labels, and a signed basis with nonzero determinant modulo five determines the integer slow labels. Neither argument adds a determinant-volume factor or reuses the angular savings. The observations' finite-spin widths and analytic decay estimates still come from the sector derivations.

The two-stage reduction `FourPoint.bound_from_nested_grids` in `Chambers.lean` removes non-grid levels using a common ordering chamber, then repeats the reduction on a smaller inner grid with the slow coordinates frozen. `CutReal32.lean` and `CutReal41.lean` apply it to the two cut ledgers.

`CutCharts.lean` proves that every closed 4+1 old-label rate vector satisfying the ultrametric triangle rule is one of the star, square or diamond audit profiles up to a vertex permutation. Ranking the six rates preserves both their order and their ties, so `covering_charts41` lifts the native finite order-type check to arbitrary real rates. This does not discretize the rates within a chart.

`CutMoves.lean` checks that moving one occupied rate level toward a neighboring grid level preserves both cut domains. The proof extends this move to a monotone map fixing the knots outside the gap. `CutOrderedCost.lean` checks that rank increments charged at ordered levels give an affine cost through tied endpoints, and that the worst cost over a finite list of rank functions is convex. `CutGraphRank.lean` identifies both executable fast lattice tree costs with these set-rank costs. Its finite prefix checks, run for each edge order of each graph, use native evaluation. The corresponding link for the 4+1 signed-elimination cost is separate.

`CutInterpolation.lean` proves the lower-secant inequalities for the seven triangle-and-spoke marks, the hybrid square rules for 3+2, and the central and outer daughter powers for 4+1. The square theorem treats the weaker trace at the half-rate cutoff. The 4+1 outer theorem also handles the weaker choice of light endpoint when the slow rates tie. These are inequalities between the decay powers in the ledger. They do not prove the analytic integral estimates that supply those powers.

`CutCast.lean` verifies that the whole 3+2 shell budget commutes with casting rational rates to real rates. `CutGridCoverage.lean` verifies −59/200 on every compatible point of the nested rational grid, without appealing to symmetry. Its memoized checker is proved equal to a direct, uncached check of the same points and the same ledger. `broadBudget32_real_bound` in `CutReal32.lean` extends this to all compatible real rates.

`CutLayout41.lean` verifies how the old edges and the four slack faces transform together under relabelling. It fixes an order on each closed chart and keeps the weaker angular bound when a new tie permits another order. `CutLedger41.lean` then assembles the fast and slow lattice costs, the central daughter, and the four outer daughters into a single exponent inequality on an ordering chamber. `CutCast41.lean` verifies rational-to-real agreement for that ledger with the executable signed-rank data.

`CutGridCoverage41.lean` checks the bound −27/200 on every compatible point of the nested rational grid for this ledger, without a symmetry reduction. `CutReal41.lean` uses the outer slow grid and the inner fast/slack grid to prove that the bound holds on each whole real chart. Its theorem `broadAtlas41_real_bound` includes coverage under relabelling of the old vertices and their induced face slots. The concrete signed basis injection into six retained windows is verified separately from this exponent inequality.

`CutSignedRank.lean` proves the greedy selection and cost theorems from explicit axioms for a finite rank *function*. These are hypotheses, not Lean axioms. `CutSignedTable.lean` checks those hypotheses for the 81 concrete signed layouts. For the selected six-row sets, it checks a matrix inverse modulo five by multiplication, so the inverse-producing algorithm does not have to be trusted separately. `card_selectedSignedWindows41` then bounds the label count by the product of the six selected integer window widths. `selectedSignedBasis41_le_worst` bounds the cost of this selection by the worst signed cost used in the ledger.

`CutFullWidth.lean` connects the broad exponent theorems to the strict-overlap lemmas. Its `fullWidth32_exponent_or_narrow` and `fullWidth41_exponent_or_narrow` route every eligible profile either to the verified broad bound or to a narrow regime. The estimates on the narrow regimes, the finite-spin passage to the rate constraints, the numerical widths of the actual windows, and the underlying conditional integral powers still come from the paper and sector notes. The formalization does not independently establish the full spin-foam integral or uniformity in the boundary labels.

## Angular and radial estimate with unbounded boosts

`BoostGeometry.lean` formalizes the opposite-edge estimate used in the [four-point direct all-long bound](../sector-notes/SPINFOAM_SATURATED_QUOTIENT_ENDPOINT.md#keep-the-endpoint-savings-while-bounding-a-straight-angle-at-a-pair-node). It starts with the hyperbolic cosine law and proves that the opposite-edge factor is bounded by $2^a e^{-a(p+q)}z^{-a}$, where $p,q$ are the two root rapidities and $z$ is the square of the half-angle sine. For $0\le a<1$, a restriction of normalized angular area at most $h$ contributes at most a constant times $h^{1-a}$, even at the axis. The final joint integral includes both $\sinh^2$ radial Jacobians and integrates both rapidities to infinity. The rates $b,c$ on the root links must satisfy $b+a>2$ and $c+a>2$.

`joint_boost_on_polar_region_bound` proves absolute integrability of the angularly integrated density on the positive rapidity quadrant and bounds its integral. The proof applies mathlib’s `Integrable.mul_prod` to the exponential envelope. Fubini’s theorem then permits either order of radial integration (`HasRadialBound.swap`). The angular measure is normalized area in the half-angle-sine-squared and azimuth coordinates. The application to the full spin-foam integral still uses the polar change of variables, the wedge majorants, the spectator estimates, and the separation of the other angular constraints for the relevant marking.

## Reproducing the checks

From this directory, use the pinned toolchain and run the following commands.

```console
lake exe cache get Mathlib.Tactic Mathlib.Analysis.SpecificLimits.Normed Mathlib.Topology.Algebra.InfiniteSum.Real Mathlib.Topology.MetricSpace.Thickening Mathlib.Topology.MetricSpace.Pseudo.Pi Mathlib.Topology.Instances.Real.Lemmas Mathlib.Analysis.SpecialFunctions.Arcosh Mathlib.Analysis.SpecialFunctions.Integrals.Basic Mathlib.Analysis.SpecialFunctions.ImproperIntegrals Mathlib.Analysis.SpecialFunctions.Integrability.Basic Mathlib.MeasureTheory.Integral.Prod Mathlib.MeasureTheory.Integral.Pi Mathlib.Analysis.MeanInequalities Mathlib.Analysis.SpecialFunctions.Gamma.Beta Mathlib.Analysis.SpecialFunctions.PolarCoord Mathlib.MeasureTheory.Function.Jacobian Mathlib.Geometry.Euclidean.Inversion.Calculus Mathlib.Analysis.Matrix.PosDef Mathlib.MeasureTheory.Group.Integral Mathlib.MeasureTheory.Measure.Haar.Basic Mathlib.Topology.Instances.Matrix Mathlib.MeasureTheory.Group.Prod Mathlib.RingTheory.Complex Mathlib.LinearAlgebra.UnitaryGroup Mathlib.Topology.Compactification.OnePoint.ProjectiveLine Mathlib.LinearAlgebra.Matrix.Adjugate Mathlib.Data.ZMod.Basic
lake build
lake env lean Audit.lean
```

`Audit.lean` reports transitive dependencies using `#print axioms`. The finite decisions use `Lean.ofReduceBool` and `Lean.trustCompiler`, in addition to the standard Lean axioms `propext`, `Classical.choice`, and `Quot.sound`. The compactness, local-to-global convergence implications, angular and radial estimate, and correctness of the memoization itself do not use the compiled finite decisions. The cut exponent theorems inherit the compiler dependencies of their finite certificates.

## Growing cut tubes

The [proof map](GROWING_CUT_PROOF.md) records the steps toward the daughter-integral bound and the hypotheses still needed for the physical amplitude.
