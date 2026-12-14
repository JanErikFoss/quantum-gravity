# Spin-uniform bounds · Reproduction

[Manuscript](../README.md)

## Reproduce the estimates

Use Julia 1.12.3 with the standard library. Run these commands from this supplement directory. No project, saved arrays or external solver is required.

~~~sh
julia --startup-file=no julia/verify_vertex_bound.jl
julia --startup-file=no julia/verify_spin_chains.jl
~~~

The [vertex test](julia/verify_vertex_bound.jl) builds invariant carriers from total angular momentum, independently of the recoupling implementation. It integrates the positive magnetic envelopes before and after the change of variables. The auxiliary phase in the test is only a modulus-one control. It also contracts all 1,024 magnetic assignments of a spin-half K5 for each choice of endpoint frames. The optional stronger two-leg inequalities in the tests are diagnostics. The paper only invokes the one-leg estimates.

The [chain test](julia/verify_spin_chains.jl) reconstructs incidences through eight centers and checks all nonempty subsets. A separate enumeration compares dyadic exponents through five groups and four scale levels. A toy case of nested minimizing cuts shows why the logarithm cannot simply be dropped in the counting argument. A harmonic block at insertion degree three exhibits the limit of the majorant without implying divergence of the amplitude.

The review run passed 456 magnetic envelope checks, 393 independent Euler-series and normalization checks, 138 projection checks, 40 contraction checks, 2,609 chain checks and 2,748 scale checks. The continuous bounds and induction are proved in the manuscript. There is no numerical extrapolation to arbitrary length.

## Source and conventions

The proof uses the direct physical wedge with one factor n+1, real principal-series parameter, compact Haar mass one, the hyperbolic density in the paper, orthonormal intertwiners, identity seams and one dimension weight per internal face. The separate high-spin estimates for cones and the projection of virtual modes at arbitrary roots are outside this statement.

Research snapshot 3320fd94a0cd5013bd9195ae88bd0ede3cc0fc75, R005, R053 and R054. The Julia checks adapt the local tests in experiments/105-norm/check.jl and chain.jl. The scale-set criterion and its logarithmic refinement are derived directly in this edition.
