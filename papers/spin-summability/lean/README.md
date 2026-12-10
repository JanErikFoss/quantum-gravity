# Lean proof for the four-point sector

This companion formalizes the [common-grid calculation in the paper](../spin_summability.pdf#page=10). The four-point quotient has one collapsed edge. The exponent budget combines powers for its surrounding daughter integrals, ray volumes, and integer label counts.

`FourPoint.lean` gives the rate constraints and the exact formulas from the [Julia replay](../checks/). The rational grid is the union of the cutoffs in the slow-spin and slack rates. The candidate attaining −89/2000 has slow-spin rate one, three duplicate pairs with both rates 7/20, and extra wall rate one.

`Chambers.lean` proves a general reduction for an objective that satisfies a local interpolation inequality. Vary every coordinate at one nongrid level together. Its two neighboring levels preserve weak coordinate order and cutoff constraints, as well as the duplicate-edge condition. If the objective is bounded by the larger of its two endpoint values, induction removes that nongrid level and reduces the bound to the common grid.

`mixedOrdered_secant` and `fastSorted_secant` check interpolation for the two daughter formulas and account for the weaker decay trace at a cutoff. `budget_map_le_max` combines those checks with the affine lattice and ray terms. `rateScore_grid` applies this bound to every admissible chamber. `rationalGridBound` covers every grid profile by verifying that enumeration up to permutation is sufficient.

`RealTransfer.lean` contains the two final declarations. `realBudgetBound` bounds the exponent by −89/2000 for all admissible real rates. `realMaximizingWitness` checks admissibility and equality at the profile above. `castBudget` checks that the real and rational formulas agree on rational inputs, including the choices at cutoffs.

This is a theorem about the shell exponent. The physical convergence inference assumes the uniform fast and mixed daughter integrals, the shared-ray volume estimates, and the spin-label counts from the [four-point derivation](../sector-notes/SPINFOAM_SATURATED_QUOTIENT_ENDPOINT.md). It also assumes those estimates retain their stated powers through dyadic rounding and all short/long markings. These inputs let the negative exponent absorb logarithmic factors and small power losses. The Lean theorem imposes no new hypotheses on the rate coordinates.

The pinned environment uses Lean 4.26.0 and mathlib at commit `2df2f0150c275ad53cb3c90f7c98ec15a56a1a67`. From this directory, run `lake exe cache get Mathlib/Tactic.lean` to download matching mathlib artifacts, then `lake build` to check the project. The finite enumeration uses Lean's native decision procedure, which trusts compiled evaluation for that step. A cold build spends most of its time on the exact rational enumeration.
