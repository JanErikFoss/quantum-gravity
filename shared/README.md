# Shared research materials

[Collection](../README.md) · [Notebook inventory](inventory.md)

The collection covers two published preprints and 17 research manuscripts. Each paper links to the calculations behind its results. Each supplement distinguishes checks of archived outputs from fresh computations. The geometric Regge tests require only Julia, while the microscopic calculations use a separate project.

## Check the collection

From the repository root use Julia 1.12.3. The [collection verifier](verify.jl) uses the 7-Zip executable distributed with Julia to unpack the source archives in a temporary directory.

~~~sh
julia --startup-file=no shared/verify.jl --sources
julia --startup-file=no shared/verify.jl
~~~

The first command checks unique filenames, Julia parsing and local includes with literal filenames. It also checks that each dependency is shared or belongs to the same paper. Dynamic fixture paths, external packages and numerical correctness require separate checks.

The second command also runs standalone tests in separate processes. It lists papers that received source checks only. A passing test covers the claims identified in that paper’s supplement. Some tests recompute a geometric quantity from scratch, while others use archived rows or matrices.

## Assemble an original calculation

To collect the Julia files for a particular paper, supply its folder name and a destination that does not exist. For example, from the repository root run

~~~sh
julia --startup-file=no shared/verify.jl --assemble moving-boundary-normals ../normal-sources
~~~

This collects the named paper’s Julia sources and the shared code. It leaves the checked-in layout unchanged. The assembled folder is for running the original calculations. Run the standalone tests from the repository so their relative data paths resolve.

## Julia source layout

[Shared Julia files](julia/) contain calculations used across papers. The [support archive](support.zip) contains the other Julia files referenced by more than one study. Files used by a single study live in that paper’s supplement. The archive format keeps the original source files together without adding hundreds of helper scripts to the reading view.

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

Each manuscript’s evidence file preserves the cited passages and SHA-256 fingerprints. The source line numbers describe the research snapshot of 14 December 2026. The [notebook inventory](inventory.md) lists additional records in the larger workspace.
