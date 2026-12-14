# Intrinsic noise of a product coherent angle measurement

[Research collection](../../README.md) · Jan Erik Sola Foss · 14 December 2026 · **[Download PDF](intrinsic-noise-of-a-product-coherent-angle-measurement.pdf)**

*Can entanglement remove the noise introduced by independent measurements of face normals?*

No, for a linear combination of distinct pairwise dot products measured with a product coherent POVM. The paper proves a positive lower bound for the entire ordered noise matrix, including unequal finite spins and arbitrary restrictions to nonzero state subspaces.

## The bound

For each pair of legs set $u=j_\ell+1$ and $v=j_m+1$. The contribution to the variance floor is the squared coefficient of that pair times

$$
b_{\ell m}=\frac{(u+v-1)(2u+2v-1)}{u^2v^2(2u+1)(2v+1)}.
$$

The proof projects the measured amplitude onto the part outside the coherent ranges of both legs. Distinct pairs produce orthogonal contributions. This gives a bound even when the states of different tetrahedra are entangled.

| Equal spin | Analytic floor | Computed minimum |
| --- | ---: | ---: |
| 1/2 | 0.12345679 | 0.12345679 |
| 1 | 0.05250000 | 0.05250000 |
| 3/2 | 0.02560000 | 0.03729619 |
| 2 | 0.01385739 | 0.02747767 |

The estimates come from [independent sphere quadrature](supplement/data/spectrum.txt). A [second check](supplement/julia/verify_noise.jl) tests the polynomial for 81 ordered spin pairs.

## Scope

A readout whose coefficient norm must grow as the inverse wave number has a divergent variance floor at fixed spins. The proof leaves open the optimal large-spin rate, collective measurements and nonlinear estimation. It complements [Terno’s study of tetrahedral information](https://arxiv.org/abs/0808.2533) and uses [Massar’s POVM variance operator](https://arxiv.org/abs/quant-ph/0703036).

## Research and authorship

Jan Erik Sola Foss initiated the project. GPT-6.2 was used through OpenAI Codex for the original research and code development. The revised analysis and manuscript were prepared with AI assistance. Independent specialist review is pending.

## Related papers

[Spin lattice cumulants](../../studies/spin-lattice-cumulants/README.md)

<details>
<summary>Research notes, data and Julia code</summary>

[LaTeX source](supplement/latex/intrinsic-noise-of-a-product-coherent-angle-measurement.tex) · [Source excerpts](supplement/evidence.md) · [Supporting calculations](supplement/README.md)

</details>
