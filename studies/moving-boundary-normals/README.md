# Moving boundary normals and the Regge Hessian difference

[Part of the consolidated paper](../../papers/directional-curvature-response/README.md) · Jan Erik Sola Foss · 14 December 2026 · **[Study PDF](moving-boundary-normals-and-the-regge-hessian-difference.pdf)**

*What must change on the boundary when an edge length changes?*

Across eight Lorentzian geometries a length-constrained fine-minus-coarse response agrees with its Regge counterpart within 1.3 × 10⁻⁹ in relative Frobenius norm. An enlarged quadratic form explains why freezing the exterior rays gives a large discrepancy.

The [geometric check](supplement/julia/verify_normals.jl) tests the Gram and spinor lifts and reads [all eight sets of errors](../../papers/directional-curvature-response/supplement/data/MOVING_NORMALS.txt). The [full matrix replay](supplement/julia/check_blocks.jl) uses portable text data. The [microscopic reconstruction](supplement/README.md) rebuilds the inputs from two boundary directions and three scalars with the modified solver environment.

## Motivation

A change of edge lengths changes both areas and face normals. Treating the area derivative alone as a metric perturbation compares two different boundary preparations. The distinction can be tested without fitting normals to the desired Hessian.

## Construction

Recover each tetrahedron’s normal Gram matrix from its lengths. Differentiating G=NᵀN gives δG=NᵀδN+δNᵀN. An infinitesimal rotation of N lies in the null space of this equation. Choose a common frame and lift a compatible solution to spinor rays. After internal edge elimination let x contain 19 length changes, y contain 96 ray changes and R map lengths to compatible rays.

## Results

With D the Regge difference, the measured quadratic form is xᵀDx+(y−Rx)ᵀQ(y−Rx) to a matrix residual below 2 × 10⁻⁹ in units of ‖D‖. Taking y=sRx predicts an error proportional to (1−s)². At s=0, 0.5, 0.9 and 0.99 the errors are 670.172, 167.54, 6.70 and 0.0670. At s=1 the reference error falls to 2.67 × 10⁻¹⁰.

## Interpretation and limits

Each individual form retains a large exterior phase term. A common rotation changes the forms by about 2642.57 in norm while the difference retains relative error 2.63 × 10⁻¹⁰. The cancellation depends on using matched frames. Independent bulk areas and integration over boundary packets are separate problems.

## Related literature

[Lorentzian spinfoam propagator](https://arxiv.org/abs/1109.6538) · [Discretization independence implies non-locality in 4D discrete quantum gravity](https://arxiv.org/abs/1404.5288)

## Research and authorship

Jan Erik Sola Foss initiated the project. GPT-6.2 was used through OpenAI Codex for research and code development. This manuscript was drafted with AI assistance from the project records. Independent specialist review is pending.

## Related papers

[Overlapping Pachner moves](../../studies/overlapping-pachner-moves/README.md) · [Directional curvature](../../papers/directional-curvature-response/README.md) · [Gaussian curvature reversal](../../studies/gaussian-curvature-reversal/README.md)

<details>
<summary>Research notes, data and Julia code</summary>

[LaTeX source](supplement/latex/moving-boundary-normals-and-the-regge-hessian-difference.tex) · [Source excerpts](supplement/evidence.md) · [Supporting calculations](supplement/README.md)

</details>
