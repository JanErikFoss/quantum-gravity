# What two stationary contributions can repair under refinement

[Part of the consolidated paper](../../papers/local-saddles-in-spin-foams/README.md) · Jan Erik Sola Foss · 14 December 2026 · **[Study PDF](what-two-stationary-contributions-can-repair-under-refinement.pdf)**

*Can a second stationary contribution repair both the mean and the edge response?*

For the measured secondary saddle, even allowing an arbitrary complex weight gives little room for improvement. With no worsening of the mean, the possible edge improvement is below 0.0016 percentage points across four geometries. Requiring the reference mean error to fall by half raises the estimated minimum edge error from a baseline of 21.438% to above 22.419%.

## Why the weight is constrained

The mean condition confines the complex weight to a disk. A harmonic projection bounds the response throughout that disk, including the matrix inversion needed for the edge comparison. The [Julia calculation](supplement/README.md) reconstructs all twelve disks from the supplied stationary derivatives.

The calculation leaves additional saddles and the full prefactor Hessian open. It assigns no physical contour coefficient.

## Research and authorship

Jan Erik Sola Foss initiated the project. GPT-6.2 was used through OpenAI Codex for the original research and code development. The revised analysis and manuscript were prepared with AI assistance. Independent specialist review is pending.

## Related papers

[Complex saddle contacts](../../studies/complex-saddle-contacts/README.md) · [Compact contour deformation](../../studies/compact-contour-deformation/README.md)

<details>
<summary>Research notes, data and Julia code</summary>

[LaTeX source](supplement/latex/what-two-stationary-contributions-can-repair-under-refinement.tex) · [Source excerpts](supplement/evidence.md) · [Supporting calculations](supplement/README.md)

</details>
