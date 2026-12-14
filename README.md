# Lorentzian spin foams under refinement

What can a boundary observer still measure after a region of spacetime has been retriangulated? These studies follow that question from finite spin sums and boundary geometry to candidate graviton modes in the Lorentzian Engle–Pereira–Rovelli–Livine (EPRL) model.

**Where to start** · [Coherent recovery](papers/coherent-recovery/README.md) gives a concrete example of two preparations with identical coarse outputs. For the geometry behind the comparisons, start with [Overlapping Pachner moves](papers/overlapping-pachner-moves/README.md) and follow the argument through [Moving boundary normals](papers/moving-boundary-normals/README.md) to [Directional curvature](papers/directional-curvature/README.md).

## Published preprints

**[Absolute Spin Summability Near the Cuts of a Lorentzian EPRL Subdivision](papers/absolute-spin-summability/README.md)** · [PDF](papers/absolute-spin-summability/absolute-spin-summability-near-the-cuts-of-a-lorentzian-eprl-subdivision.pdf)

10 December 2026 · Jan Erik Sola Foss

**[What Four Tetrahedra Cannot See: Hidden Coherence in a Quantum Four-Simplex](papers/what-four-tetrahedra-cannot-see/README.md)** · [PDF](papers/what-four-tetrahedra-cannot-see/what-four-tetrahedra-cannot-see-hidden-coherence-in-a-quantum-four-simplex.pdf)

7 December 2026 · Jan Erik Sola Foss

## Research manuscripts

The following short manuscripts are research drafts. Each includes a PDF and a technical supplement.

### Boundary geometry

- **[Overlapping Pachner moves](papers/overlapping-pachner-moves/README.md)** · [PDF](papers/overlapping-pachner-moves/a-rank-one-boundary-correction-from-overlapping-local-moves.pdf) — Why does a second local move change a boundary response that the first move leaves intact?
- **[Moving boundary normals](papers/moving-boundary-normals/README.md)** · [PDF](papers/moving-boundary-normals/moving-boundary-normals-and-the-regge-hessian-difference.pdf) — What must change on the boundary when an edge length changes?
- **[Directional curvature](papers/directional-curvature/README.md)** · [PDF](papers/directional-curvature/directional-curvature-response-from-independent-internal-areas.pdf) — Can a single complex multiplier predict how a curved geometry responds in every direction?
- **[Gaussian curvature reversal](papers/gaussian-curvature-reversal/README.md)** · [PDF](papers/gaussian-curvature-reversal/gaussian-curvature-reversal-in-a-partially-summed-eprl-saddle.pdf) — Can the fluctuation determinant reverse the sign of a local response?

### Information and gluing

- **[Coherent recovery](papers/coherent-recovery/README.md)** · [PDF](papers/coherent-recovery/coherent-recovery-across-two-overlapping-pachner-moves.pdf) — Can the same coarse boundary state come from two preparations that refinement can distinguish?
- **[Parity correlations](papers/parity-correlations/README.md)** · [PDF](papers/parity-correlations/an-exact-three-face-obstruction-in-parity-coarse-graining.pdf) — When does summing over internal parities force a three-face interaction?
- **[Higher-shell reconstruction](papers/higher-shell-reconstruction/README.md)** · [PDF](papers/higher-shell-reconstruction/local-vertex-corrections-for-a-six-cell-higher-shell-pairing.pdf) — How accurately can measured local tensors reconstruct a connected boundary pairing?
- **[Spectator memory](papers/spectator-memory/README.md)** · [PDF](papers/spectator-memory/recursive-compression-of-spectator-return-amplitudes.pdf) — How much information must cross a slab boundary to predict a signal that returns later?

### Complex stationary points

- **[Complex saddle contacts](papers/complex-saddle-contacts/README.md)** · [PDF](papers/complex-saddle-contacts/a-fold-and-two-signed-contacts-in-a-lorentzian-saddle-continuation.pdf) — When two stationary points exchange places, what happens to their intersection with the integration cycle?
- **[Compact contour deformation](papers/compact-contour-deformation/README.md)** · [PDF](papers/compact-contour-deformation/compact-contour-deformation-after-a-finite-spin-sum.pdf) — Can a fixed-boundary deformation reduce cancellation while preserving the integral?
- **[Saddle interference](papers/saddle-interference/README.md)** · [PDF](papers/saddle-interference/what-two-stationary-contributions-can-repair-under-refinement.pdf) — How much discrepancy can a second saddle remove if the mean must also agree?

### Tensor propagation and interactions

- **[Tensor propagation](papers/tensor-propagation/README.md)** · [PDF](papers/tensor-propagation/tensor-poles-on-a-periodic-lorentzian-saddle.pdf) — How closely do the two tensor poles follow the relativistic light cone?
- **[Gaussian boundary states](papers/gaussian-boundary-states/README.md)** · [PDF](papers/gaussian-boundary-states/when-two-boundary-displacement-planes-admit-no-common-gaussian-vacuum.pdf) — Can one Gaussian vacuum work for two propagation times?
- **[Cubic interactions](papers/cubic-interactions/README.md)** · [PDF](papers/cubic-interactions/source-sensitive-cubic-errors-and-a-cutoff-exchange.pdf) — Why can a small lattice mode dominate a cubic response?
- **[Two-graviton cut](papers/two-graviton-cut/README.md)** · [PDF](papers/two-graviton-cut/two-tensor-poles-and-a-local-gravitational-cut.pdf) — How much of a gravitational cut follows directly from two poles of the microscopic inverse?

### Measurement and discreteness

- **[Angular measurement noise](papers/angular-measurement-noise/README.md)** · [PDF](papers/angular-measurement-noise/intrinsic-noise-of-a-product-coherent-angle-measurement.pdf) — Can entanglement remove the noise introduced by independent angle measurements?
- **[Spin lattice cumulants](papers/spin-lattice-cumulants/README.md)** · [PDF](papers/spin-lattice-cumulants/charge-spacing-and-fourth-cumulants-on-translation-closed-spin-rings.pdf) — Can a discrete Gaussian produce a fourth cumulant even when translation symmetry is exact?

## About this collection

These manuscripts report finite calculations, analytical reductions and tests of selected stationary branches. The physical integration cycle, the continuum limit and perturbative unitarity remain open. Each paper ends with links to its research record and supporting calculations.

[Shared research materials](shared/README.md) · [Notebook inventory](shared/inventory.md)

Research snapshot of 14 December 2026. Jan Erik Sola Foss initiated the project. GPT-6.2 was used through OpenAI Codex for research and code development. This manuscript was drafted with AI assistance from the project records. Independent specialist review is pending.

<details>
<summary>Verify the calculations with Julia</summary>

Run `julia --startup-file=no shared/verify.jl` from this directory. The [verification guide](shared/README.md) explains the tests, external dependencies and how to assemble one paper’s sources.

</details>
