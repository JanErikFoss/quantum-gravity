# Absolute convergence of Lorentzian EPRL spin foams under subdivision and gluing

[Collection](../../README.md) · Jan Erik Sola Foss · 20 December 2026

**[Read the consolidated draft](absolute-convergence-of-lorentzian-eprl-spin-foams-under-subdivision-and-gluing.pdf)** · [LaTeX source](supplement/latex/absolute-convergence-of-lorentzian-eprl-spin-foams-under-subdivision-and-gluing.tex) · [Reproduction guide](supplement/README.md)

The question is whether all ten internal spins of a Lorentzian EPRL 1 → 5 subdivision can be summed absolutely at fixed boundary spins. The usual weight gives each face one dimension $d=2j+1$. Theorem 1 covers the full admissible lattice, uniformly in real $\gamma$, including weights $d^\mu$ for $\mu<7/6$.

The proof uses the direct projected vertex, one fixed frame per cell and identity gluing in orthonormal intertwiner bases. It bounds a positive array after the magnetic contractions. It does not justify a separate absolute sum over virtual-spin expansions.

## Reading the paper

| Question | Where to look |
| --- | --- |
| Why does a new face enter the estimate six times? | The diagram in Section 1 and the box argument in Section 3.3 |
| Which factors of dimension belong in the vertex and on a shared edge? | Section 2 |
| How does averaging a single spin control all ten? | Lemma 4 and Theorem 1 |
| What happens when several internal edges share tetrahedra? | Sections 4–6 give a general incidence test and a chain with finite fourth moments. |
| Can the spins at both ends vary? | Section 7 gives a Hilbert–Schmidt estimate for a fixed sphere of minimum valence five. Section 8 covers successive simultaneous subdivisions with a constant that can grow exponentially in the number of faces. |

The largest-spin moment below order 1/2 and the product of face weights are separate bounds. The open ends of a bridge are square summed. No continuum limit or nonzero normalization follows.

## Relation to earlier work

The [Regge response paper](../curved-regge-response/README.md), Proposition S2.4, already gives the unrestricted shell estimate. This draft presents its full proof alongside the product-weight extension and the results for coupled complexes. It strengthens the earlier fixed-sphere tail from power 5/2 to 5, up to logarithms. Independent specialist review is pending.

- [Absolute Spin Summability Near the Cuts of a Lorentzian EPRL Subdivision](absolute-spin-summability-near-the-cuts-of-a-lorentzian-eprl-subdivision.pdf) · [Earlier alphaXiv preprint](https://www.alphaxiv.org/abs/2612.lorentzian-eprl-spin-summability) · [Original verification guide](https://github.com/JanErikFoss/quantum-gravity/tree/ae88cd0529db6968e24af0cf004d825185324802/papers/absolute-spin-summability/supplement)
- [Spin-uniform bounds and absolute summability for coupled Lorentzian EPRL complexes](../spin-uniform-bounds/README.md) · [Earlier PDF](../spin-uniform-bounds/spin-uniform-bounds-and-absolute-summability-for-coupled-lorentzian-eprl-complexes.pdf)

Jan Erik Sola Foss initiated the research. GPT-6.3 in OpenAI Codex assisted with the analysis, code, verification and manuscript. Earlier work used GPT-6.2.
