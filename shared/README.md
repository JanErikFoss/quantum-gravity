# Shared research materials

[Collection](../README.md) · [Publication map](publication-map.md) · [Notebook inventory](inventory.md)

The collection includes [six main papers](../README.md) and [21 technical studies](../studies/README.md). Each paper links to the calculations behind its results. Each supplement distinguishes checks of archived outputs from fresh computations. The geometric Regge tests require only Julia, while the microscopic calculations use a separate project.

## Check the collection

From the repository root use Julia 1.12.3. The [collection verifier](verify.jl) uses the 7-Zip executable distributed with Julia to unpack the source archives in a temporary directory.

~~~sh
julia --startup-file=no shared/verify.jl --sources
julia --startup-file=no shared/verify.jl
~~~

The first command checks the integrity of the [local estimate archive](../papers/refinement-growth-and-spectral-gap/supplement/estimates.md) and the four interaction archives for [fixed means](../papers/einstein-four-wave-interaction/supplement/README.md) and [graviton scattering and binding energy](../papers/graviton-scattering-probe-entanglement-and-binding-energy/supplement/README.md) separately. The latter paper has `controls.zip`, `wave-controls.zip` and `exterior-controls.zip`. All five archives retain their original directories and have separate instructions. For the flat set, the command checks unique filenames, Julia parsing and local includes with literal filenames. It also checks that each dependency is shared or belongs to the same paper. For the Regge paper it follows the documented `--local-only` branches, which omit recursive calls into the research archive. Dynamic fixture paths, external packages and numerical correctness require separate checks.

The second command also runs standalone tests in separate processes. It flags any calculation set that received source checks only. A passing test covers the claims identified in that paper’s supplement. Some tests recompute a geometric quantity from scratch, while others use archived rows or matrices.

## What the checks establish

The 20 December 2026 source check covered 665 Julia files and 735 local includes. All 27 standalone programs passed across 20 calculation sets. The [three convergence programs](../papers/absolute-spin-summability/supplement/README.md) passed 73,108 assertions.

Four papers have separate test suites. The [graviton scattering and binding energy supplement](../papers/graviton-scattering-probe-entanglement-and-binding-energy/supplement/README.md) has 57,846 passing assertions across 106 runs at `f026ae865e1e07f5a133da3a80b0c4f031e20acc`, including repeated tests. The 98 core runs contribute 52,095. The three wave runs contribute 3,214, four inline blocks contribute 452 and `response_checks.jl` contributes 2,085. The [fixed-mean four-wave supplement](../papers/einstein-four-wave-interaction/supplement/README.md) reports 6,156 assertions across 20 programs including repeated setup checks, plus 138 exact checks in the review guide. The [Regge supplement](../papers/curved-regge-response/supplement/README.md) reports 74,844 passing assertions across 23 local runs. The [spectral supplement](../papers/refinement-growth-and-spectral-gap/supplement/README.md) reports 50,028 across 12 suites, including 186 repeated controls. These totals include parameter sweeps. They measure the checks performed and give no confidence level for the mathematical proofs.

The links below lead to each paper’s instructions. A matrix or record check starts from the supplied numerical inputs. A fresh microscopic solve may require the separate environment described below.

| Paper | What the standard run checks |
| --- | --- |
| [Curved Regge response](../papers/curved-regge-response/supplement/README.md) | Source checks. The supplement lists 23 separate checks for the global asymptotics and boundary measurement. |
| [Refinement growth and spectral gap](../papers/refinement-growth-and-spectral-gap/supplement/README.md) | Source checks and archive integrity. Use the supplement for the propagation and return calculations. |
| [Complementary resonances](../studies/complementary-spin-resonances/supplement/README.md) | Rational Gram data, orientation masks, step multipliers and two-probe conditioning |
| [Convergence · subdivision and gluing](../papers/absolute-spin-summability/supplement/README.md) | Edge normalization, magnetic bounds, angular averages, six incidences per face, chain cuts and conditional bridge counts |
| [What four tetrahedra cannot see](../papers/what-four-tetrahedra-cannot-see/supplement/README.md) | Marginal ranks and vanishing partial traces |
| [Overlapping Pachner moves](../studies/overlapping-pachner-moves/supplement/README.md) | Affine identities and high-precision geometry |
| [Moving boundary normals](../studies/moving-boundary-normals/supplement/README.md) | Block comparisons and response reconstruction |
| [Directional curvature](../studies/directional-curvature-response/supplement/README.md) | Recorded sign comparisons, prediction and transfer errors |
| [Gaussian curvature reversal](../studies/gaussian-curvature-reversal/supplement/README.md) | Curvature fits from exported source samples |
| [Coherent recovery](../studies/coherent-recovery/supplement/README.md) | Ranks and recovery on supplied maps |
| [Parity correlations](../studies/parity-correlations/supplement/README.md) | Exact finite enumeration and grouped weights |
| [Higher-shell reconstruction](../studies/higher-shell-reconstruction/supplement/README.md) | Transfer and whitened Gram errors from full matrices |
| [Spectator memory](../studies/spectator-memory/supplement/README.md) | Vacuum propagation and all delayed returns from nine matrices |
| [Complex saddle contacts](../studies/complex-saddle-contacts/supplement/README.md) | Fold splitting and branch exchange from circle records |
| [Saddle interference](../studies/saddle-interference/supplement/README.md) | Twelve constrained optimizations from stationary derivatives |
| [Compact contour deformation](../studies/compact-contour-deformation/supplement/README.md) | Quadrature records, bounds and analytic controls |
| [Tensor propagation](../studies/tensor-propagation/supplement/README.md) | Scaling and residuals of eight recorded complex roots |
| [Cubic interactions](../studies/cubic-interactions/supplement/README.md) | Force swaps and recombination of 48 four-point records |
| [Two-graviton cut](../studies/two-graviton-cut/supplement/README.md) | Precision comparisons and a scalar radial integral |
| [Spin lattice cumulants](../studies/spin-lattice-cumulants/supplement/README.md) | Finite-lattice calculations and recorded comparisons |
| [Gaussian boundary states](../studies/gaussian-boundary-states/supplement/README.md) | Reflection criterion on six supplied planes |
| [Angular measurement noise](../studies/coherent-angle-measurement-noise/supplement/README.md) | Spin-pair bounds and tetrahedron examples |

The standard command excludes long runs with saved checkpoints and calculations requiring the external solver. The [earlier cut proofs in Lean](https://github.com/JanErikFoss/quantum-gravity/tree/ae88cd0529db6968e24af0cf004d825185324802/papers/absolute-spin-summability/supplement/lean) cover the superseded manuscript only.

## Assemble an original calculation

Assembly is for flat calculation sets with `supplement/julia` or `supplement/checks`. For nested archives such as the graviton paper’s wave controls, use the paper’s own replay instructions to preserve relative paths. For a flat set, supply the folder name and a destination that does not exist. For example, from the repository root run

~~~sh
julia --startup-file=no shared/verify.jl --assemble moving-boundary-normals ../normal-sources
~~~

This collects the named calculation’s Julia sources and the shared code. It leaves the checked-in layout unchanged. The assembled folder is for running the original calculations. Run the standalone tests from the repository so their relative data paths resolve.

## Julia source layout

[Shared Julia files](julia/) contain calculations used across papers. The [support archive](support.zip) contains the other Julia files referenced by more than one study. Files used by a single study live in its supplement under papers or studies. The archive format keeps the original source files together without adding hundreds of helper scripts to the reading view.

To inspect a calculation, start with the Julia file named in its supplement. To reconstruct the original include paths, copy the shared Julia files and the paper’s Julia files into the same working directory. Extract the shared archive and any paper-specific support archive directly there. Keep the original filenames. Use that directory as Julia’s working directory. Some files are test drivers or function definitions, and some require command-line arguments.

## Running the calculations

Start with the small verification programs linked by the papers. Use Julia 1.12.3 with startup files disabled. Keep the repository layout intact when running these checks. For a reconstruction, use a fresh scratch directory and a sibling output directory. Several research drivers write checkpoints and assume relative paths. Run each driver in its own Julia process to avoid reusing definitions. Only deserialize files you generated or trust.

The archives use unique filenames across the collection. The directional curvature drivers and moving-normal calculation share the same implementations of the stationary equations and high-precision derivatives. The paper-specific instructions identify additional inputs and any ordering constraints.

## Research environment

The original calculations used [Effective-Spinfoam](https://github.com/qudx54632/Effective-Spinfoam/tree/ddfd832b8c2dc22d7a4df79d31a9d13371e0ede3) under `vendor/Effective-Spinfoam`. The local checkout had modifications in the files listed below. The upstream revision alone cannot reproduce that environment exactly.

<details>
<summary>Modified dependency files</summary>

- packages/LorentzianSimplexSolver/src/pipeline/KappaOrientation.jl
- packages/LorentzianSimplexSolver/src/workflow/InteractiveWorkflow.jl
- src/effective_action/ActionDifference.jl
- src/effective_action/SpinfoamData.jl
- src/workflow/BoundaryTaylor.jl
- src/workflow/EffectiveData.jl
- src/workflow/SolverStage.jl

</details>

This snapshot includes project Julia sources found through explicit file references. It omits the vendor tree, binary solver checkpoints and dynamically supplied fixtures. Commands in source excerpts describe the original workspace. Review their inputs and output paths before running them.

## Evidence

Where present, the evidence file preserves the cited passages and SHA-256 fingerprints. The source line numbers describe the research snapshot of 14 December 2026. The [notebook inventory](inventory.md) lists additional records in the larger workspace.
