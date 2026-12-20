# Lorentzian EPRL spin foams under refinement

**Jan Erik Sola Foss** · Six main papers · [Technical studies and earlier editions](studies/README.md) · [Verification guide](shared/README.md)

What survives refinement in the Lorentzian Engle–Pereira–Rovelli–Livine model? Three papers study correlations under repeated refinement, curvature after a single subdivision, and convergence of the underlying spin sums. Three further papers examine what the boundary records.

## [A uniform relative spectral gap and persistent spin occupation in Lorentzian EPRL refinement](papers/refinement-growth-and-spectral-gap/README.md)

**[Revised PDF](papers/refinement-growth-and-spectral-gap/a-uniform-relative-spectral-gap-and-persistent-spin-occupation-in-lorentzian-eprl-refinement.pdf)** · 20 December 2026 · [Supplement](papers/refinement-growth-and-spectral-gap/supplement/README.md) · [Earlier version on alphaXiv](https://www.alphaxiv.org/abs/2612.lorentzian-eprl-spin-foam-growth)

**Nonzero spins can persist even as regional correlations vanish.** Under the stated sewing, summability and local vertex assumptions, the leading vector approaches a product across the original faces. With additional reflection and overlap conditions, a positive fraction of final triangles still carry bounded nonzero spins on new and inherited edges.

Under the stated bounds, the transfer operator’s **relative spectral gap exceeds 0.48** at sufficient depth, uniformly over the allowed spin cutoffs and all real values of the Barbero–Immirzi parameter. The local vertex inequalities remain to be verified. Reflection and summability give a regulator-independent growth rate without assuming a gap.

Start with Theorems 1–4 on pages 1–2. The relative gap alone establishes neither a physical mass gap nor a continuum limit.

## [Curved Regge response from degenerate refinement in Lorentzian EPRL spin foams](papers/curved-regge-response/README.md)

**[Revision 5 with proofs](papers/curved-regge-response/curved-regge-response-from-degenerate-refinement-in-lorentzian-eprl-spin-foams.pdf)** · 19 December 2026 · [Supplement](papers/curved-regge-response/supplement/README.md) · [alphaXiv v5](https://www.alphaxiv.org/abs/2612.lorentzian-eprl-regge-responsev5)

**A boundary measurement can detect a curved vacuum Regge solution even when every leading placement of the new vertex has a collapsed triangle.** For a single 1 → 5 move, the paper sums all admissible internal spins and removes the regulator before taking the large-spin limit at fixed $T=\gamma\sqrt{J}>0$. For almost every geometry in an open one-link family, the curved signal survives interference and the limiting probability of detection is positive.

The first seven pages give the argument. Page 9 provides a guide to the ten proof appendices in the same PDF.

## [Absolute convergence of Lorentzian EPRL spin foams under subdivision and gluing](papers/absolute-spin-summability/README.md)

**[Consolidated draft](papers/absolute-spin-summability/absolute-convergence-of-lorentzian-eprl-spin-foams-under-subdivision-and-gluing.pdf)** · 20 December 2026 · [Supplement](papers/absolute-spin-summability/supplement/README.md) · [Earlier cut preprint on alphaXiv](https://www.alphaxiv.org/abs/2612.lorentzian-eprl-spin-summability)

**All ten internal spins of a single 1 → 5 subdivision can be summed absolutely at fixed boundary spins.** The proof uses the direct vertex and orthonormal identity gluing. It covers face weights $(2j+1)^\mu$ for $\mu<7/6$, uniformly in real $\gamma$.

Theorem 1 extends the shell estimate in the Regge paper to product weights. Sections 5–8 treat coupled internal edges and transfers across triangulated spheres. The latter bounds take a square sum over the two open ends.

## Boundary information and response

| Paper | Result and scope |
| --- | --- |
| [Coherent recovery across two overlapping Pachner moves](papers/coherent-recovery/README.md)<br>[PDF](papers/coherent-recovery/coherent-recovery-across-two-overlapping-pachner-moves.pdf) · [alphaXiv](https://www.alphaxiv.org/abs/2612.coherent-recovery-pachner-moves) | In a finite-cutoff calculation at spin ½, two preparations give identical coarse outputs and orthogonal refined states. Retaining two additional complex amplitudes allows recovery on the tested seven-dimensional family. |
| [What Four Tetrahedra Cannot See: Hidden Coherence in a Quantum Four-Simplex](papers/what-four-tetrahedra-cannot-see/README.md)<br>[PDF](papers/what-four-tetrahedra-cannot-see/what-four-tetrahedra-cannot-see-hidden-coherence-in-a-quantum-four-simplex.pdf) · [alphaXiv](https://www.alphaxiv.org/abs/2612.quantum-four-simplex-hidden-coherence) | In the permutation-invariant sector at spin ½, any three-tetrahedron marginal determines the state. At spin 1, all four-tetrahedron marginals together miss two complex coherences. |
| [Directional curvature response from independent internal areas](papers/directional-curvature-response/README.md)<br>[PDF](papers/directional-curvature-response/directional-curvature-response-from-independent-internal-areas.pdf) · [alphaXiv](https://www.alphaxiv.org/abs/2612.directional-curvature-independent-internal-areas) | In a numerical comparison on a selected stationary branch, changing the direction of the boundary perturbation reverses which filling damps more strongly. |

## Research materials

The [study index](studies/README.md) collects the measurement and resonance notes, methods papers, component studies and earlier editions. Each paper title above links to its reading guide. For the code and data used by a particular edition, follow the commit links in its PDF.

<details>
<summary>Reproduce the calculations with Julia</summary>

Run `julia --startup-file=no shared/verify.jl` from the repository root with Julia 1.12.3. The [verification guide](shared/README.md) distinguishes fresh calculations from checks of archived data. The [spectral gap](papers/refinement-growth-and-spectral-gap/supplement/README.md) and [Regge](papers/curved-regge-response/supplement/README.md) supplements list additional checks to run separately.

[Notebook inventory](shared/inventory.md)

</details>

Jan Erik Sola Foss initiated the research and used GPT-6.3 through OpenAI Codex for analysis, code, verification and manuscript preparation. Earlier work used GPT-6.2. Independent specialist review is pending.
