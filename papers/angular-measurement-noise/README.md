# Intrinsic noise of a product coherent angle measurement

[Research collection](../../README.md) · Jan Erik Sola Foss · Working paper · 14 December 2026 · **[Download PDF](intrinsic-noise-of-a-product-coherent-angle-measurement.pdf)**

*Can entanglement remove the noise introduced by independent angle measurements?*

At fixed finite spins an unbiased angle reconstruction with diverging coefficient norm inherits a diverging variance floor under a specified product measurement. Entangling the measured tetrahedra cannot remove this intrinsic term.

## Motivation

A well-conditioned tensor observable may have a poorly conditioned representation in angular variables. To distinguish measurement noise from state fluctuations, consider the positive operator N(f)=Q(f²)−Q(f)² for the quantization Q of a real outcome function f.

## Construction

For a spin-j coherent measurement, Q(nᵢ)=Jᵢ/(j+1) and Q(nᵢnₖ)=({Jᵢ,Jₖ}+(j+1)δᵢₖI)/[(j+1)(2j+3)]. Evaluate pairwise normal dot products with the product moments and project onto intertwiners. A zero-noise state would make multiplication by f coincide with a finite operator on its coherent amplitude. In a complex chart this makes f a real holomorphic ratio wherever that amplitude is nonzero, hence constant. Independent angular pair functions admit no nonzero constant combination on the product domain.

## Results

Compactness then gives a positive minimum for unit real coefficients and normalized states at fixed labels. Reported lower spectral bounds on the stronger ordered covariance block are 0.12346, 0.05250, 0.03730 and 0.02748 for equal spins 1/2 through 2. Cross-site terms cancel in N for a sum because product measurements factorize. Thus a uniform local minimum m gives variance at least mΣ‖cₜ‖².

## Interpretation and limits

For normalized coefficients growing in aggregate as 1/|ka|, the floor scales at least as 1/|ka|². The argument assumes a uniform positive minimum over the allowed labels. It supplies no large-spin exponent. Collective measurements or an independent scale observable change the problem.

## Related literature

[Polyhedra in loop quantum gravity](https://arxiv.org/abs/1009.3402) · [Lorentzian spinfoam propagator](https://arxiv.org/abs/1109.6538)

## Research and authorship

Jan Erik Sola Foss initiated the project. GPT-6.2 was used through OpenAI Codex for research and code development. This manuscript was drafted with AI assistance from the project records. Independent specialist review is pending.

## Related papers

[Spin lattice cumulants](../../papers/spin-lattice-cumulants/README.md)

<details>
<summary>Research notes, data and Julia code</summary>

[LaTeX source](supplement/latex/intrinsic-noise-of-a-product-coherent-angle-measurement.tex) · [Source excerpts](supplement/evidence.md) · [Supporting calculations](supplement/README.md)

</details>
