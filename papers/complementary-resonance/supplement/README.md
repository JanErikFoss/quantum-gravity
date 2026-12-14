# Complementary resonances · Reproduction

[Manuscript](../README.md)

## Reproduce the phase tests

Use Julia 1.12.3 with the standard library from this directory.

~~~sh
julia --startup-file=no julia/verify_complementary_phases.jl
~~~

The [test](julia/verify_complementary_phases.jl) checks both rational Gram matrices, evaluates the axial rapidities in 300 rational geometries, tests both signs of the coupling and all eight orientation masks on both fillings, then forms explicit diagonal lifts for the rational example. The review run passed 26 rational checks, 3,901 family checks 189 lift and interference checks and 1,202 angular checks. The latter adapt the Fourier test from experiments/098-escape/angular.jl and include a mismatched azimuth at zero boost. The grid evaluates the signed multipliers. The inequalities for all couplings are proved in the paper.

Replacing the two probe rows by identical rows loses rank. An alternating sign on the even lattice changes the resonance condition. These controls explain why a phase convention and the second probe are necessary. This is neither a finite-spin amplitude computation nor a numerical determination of cycle coefficients.

## Review boundary

Research snapshot 3320fd94a0cd5013bd9195ae88bd0ede3cc0fc75, R029 and R038–R041. The rational core adapts experiments/102-move/core.jl. The family and the lifted axial tests recalculate the algebra without the original solver. A rank-one magnetic comparison at the saddle and local slice checks from R040 are supporting diagnostics only. No claims here require access to their private inputs.

Reopen the amplitude claim when a derivation fixes all seam phases in the actual three-cell contraction, exhausts real solutions on the common boundary, controls escape and both lattice endpoints, and proves that the slice coefficients survive the lift sum. A failed condition invalidates the corresponding asymptotic inference.
