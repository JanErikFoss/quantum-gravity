# Absolute convergence under subdivision and gluing

[Paper overview](../README.md) · [Earlier edition with its original supplement](https://github.com/JanErikFoss/quantum-gravity/tree/ae88cd0529db6968e24af0cf004d825185324802/papers/absolute-spin-summability)

The analytical proofs are in the manuscript. The checks below exercise normalization, the use of the same spin in several factors, and the finite counting steps. They do not bound an omitted numerical tail or certify the continuous estimates.

## Reproduce the checks

Use Julia 1.12.3 with the standard library. Run these commands from the **repository root** at the code revision linked in the PDF. A download of that revision also works. No external data, package installation or solver is required.

~~~sh
julia --startup-file=no --check-bounds=yes -t1 -O1 papers/absolute-spin-summability/supplement/julia/verify_convergence.jl
julia --startup-file=no --check-bounds=yes -t1 -O1 papers/spin-uniform-bounds/supplement/julia/verify_vertex_bound.jl
julia --startup-file=no --check-bounds=yes -t1 -O1 papers/spin-uniform-bounds/supplement/julia/verify_spin_chains.jl
~~~

| Program | Expected assertions | What is tested |
| --- | ---: | --- |
| [Convergence](julia/verify_convergence.jl) | 25,253 | Coupling basis against an independent total Casimir, edge metric, magnetic envelope, two-axis identity, partial trace counts, six incidences, shared-label inequality, bridge budgets and valence bounds |
| [Vertex](../../spin-uniform-bounds/supplement/julia/verify_vertex_bound.jl) | 26,902 | Magnetic quadrature, dimension and phase, changing the integration origin, invariant spaces, orthogonality and tensor contraction |
| [Chains](../../spin-uniform-bounds/supplement/julia/verify_spin_chains.jl) | 20,953 | Incidence through eight centers, scale counting, earlier bridge margins, conditional pair counts and an icosahedral example |

The last two programs are retained at their [original location](../../spin-uniform-bounds/supplement/README.md). Their bridge table checks the earlier estimate. The new program checks the stronger table using the larger of the two local savings. Passing the old table alone would miss this step.

## Review the argument

- **Normalization.** Give each internal face one dimension and contract a shared channel once in orthonormal bases. The raw recoupling tensors have squared norm equal to the inverse intermediate dimension. The test rejects an additional dimension in an orthonormal sum.
- **Subdivision.** Check the order of the power inequality and the average over the third leg. The six incidences refer to node factors, coming from three daughter simplices. The product estimate uses independent averaging over rectangular bins after setting forbidden terms to zero.
- **Bridges.** Check both conditional counts in the squared norm. The saving for an isolated connector in a five-triangle fan comes only from fixing the seam labels. The count uses a bounded number of digit blocks on each fixed sphere. The separate estimate for changing triangulations uses explicit powers of individual dimensions.
- **Controls.** Matrix and quadrature checks use floating point. Incidence, integer counts and power checks use integers or rational arithmetic. The general induction and convergence of the infinite series require the proofs in the paper.

## Earlier cut analysis

The [cut calculations](checks/README.md), [Lean files](lean/README.md), [sector notes](sector-notes/README.md) and [original source](latex/spin_summability.tex) accompany the earlier preprint. They remain available for comparison. The new unrestricted proof uses a different estimate. The Lean coverage is confined to the earlier material.
