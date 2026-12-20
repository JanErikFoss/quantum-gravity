# Angular measurement noise · Supporting calculations

[Read the paper](../README.md) · [Original research excerpts](evidence.md)

## Two independent calculations

From this directory run `julia --startup-file=no julia/verify_noise.jl`. The [two-leg check](julia/verify_noise.jl) uses angular momentum matrices to verify the polynomial, Hermiticity and minimum eigenvalue for each of 81 ordered pairs. All 324 checks passed with Julia 1.12.3.

To regenerate the [tetrahedron spectrum](data/spectrum.txt), use these commands from the repository root with a fresh destination.

~~~sh
julia --startup-file=no shared/verify.jl --assemble coherent-angle-measurement-noise ../angle-src
julia --startup-file=no ../angle-src/test_tetra_angular_noise_floor.jl
~~~

The [original quadrature](julia/test_tetra_angular_noise_floor.jl) uses two supporting files in [support.zip](support.zip). It independently integrates the coherent moments, constructs the invariant subspace and diagonalizes the ordered block. The four minima are numerical estimates. The proof in the paper gives the lower bound for every pair. Both calculations use LinearAlgebra and Test.

The historical [scale and closure notes](evidence.md) motivate the conditioning question. Their separate lattice response numbers are outside these two checks.
