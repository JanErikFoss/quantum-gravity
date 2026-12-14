# Spin-uniform bounds · Reproduction

[Manuscript](../README.md)

## Reproduce the estimates

Use Julia 1.12.3 with the standard library. Run these commands from this supplement directory. No project, saved arrays or external solver is required.

~~~sh
julia --startup-file=no julia/verify_vertex_bound.jl
julia --startup-file=no julia/verify_spin_chains.jl
~~~

The [vertex test](julia/verify_vertex_bound.jl) builds invariant carriers from total angular momentum, independently of the recoupling implementation. It integrates the positive magnetic envelopes before and after the change of variables. The auxiliary phase in the test is only a modulus-one control. It also contracts all 1,024 magnetic assignments of a spin-half K5 for each choice of endpoint frames. The optional stronger two-leg inequalities in the tests are diagnostics. The paper only invokes the one-leg estimates.

The vertex test also forms magnetic endpoint operators from the Euler series in ordinary and dual representations. A correlated-direction control shows why the four directions must be averaged independently after separating the nodes. The reanchoring test checks the hyperboloid density against a numerical Jacobian and repeats the calculation without that correction as a negative control.

The [chain and bridge test](julia/verify_spin_chains.jl) reconstructs incidences through eight centers and checks all nonempty subsets. A separate enumeration through five groups and four scale levels compares the direct cost of individual and shared tetrahedra to the level-set formula. The bridge check enumerates all 511 nonempty local masks. After excluding degree-one levels, the four minima in twentieths are 18, 10, 10 and 4. A separate count uses parity and the polygon inequality with each connecting label fixed. Equal large connecting labels and zero seams rule out an unconditional saving. The icosahedron check enumerates the 2,047 distinct nonconstant colorings up to reversal. Assigning valence four throughout defeats the local estimate in the fully active case. This does not show divergence. A bipyramid checks only the distinct-neighbor argument for seams and is not used as an example satisfying the global minimum valence.

| Test | Assertions passed |
| --- | ---: |
| Magnetic envelope and physical normalization | 849 |
| Projector and full contraction | 184 |
| Angular means, fixed-leg compression and reanchoring | 90 |
| Admissibility and dimension reduction | 25,779 |
| Incidence and dyadic cuts | 6,701 |
| Bridge masks, conditional counts and icosahedron | 14,252 |

The tests use Julia 1.12.3. The continuous bounds and the arbitrary-length induction are proved in the manuscript. No measured normalization or saved arrays enter the conclusions.

## Source and conventions

The direct physical wedge carries one factor n+1. Compact Haar mass is one. The hyperbolic density is fixed in the text. Use orthonormal intertwiners and identity seams. Internal faces carry one dimension and open seam labels a square root. No virtual projection is inserted.

The initial research snapshot 3320fd94a0cd5013bd9195ae88bd0ede3cc0fc75 supplied R005 and R053–054. The Julia checks adapt experiments/105-norm/check.jl and chain.jl. The angular estimate and bridge argument are from R138 at 2f59c39130d41b6651dd696855af95e78570ddda. R139 at 1e3d43d108b3a2e3ea91404a9228d5bab8b04a65 supplies the fixed-root proof and conditional count leading to 5/2 in the bridge estimate. The reduction by the second largest leg, the resulting chain exponent and the independent tests are developed here. The two endpoint applications use different norms and cannot be interchanged.
