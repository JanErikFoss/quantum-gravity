# Quantum Gravity from Lorentzian Spin Foams

*Investigating the mathematical foundations of the Lorentzian EPRL model and the emergence of continuum gravitational physics.*

**Jan Erik Sola Foss** · Six main papers · [21 technical studies](studies/README.md) · [Verification guide](shared/README.md)

Can a single incoming state reproduce both the fluctuations of the gravitational vacuum and the interaction of gravitational waves? The lead manuscript tests these predictions on a prepared Lorentzian EPRL family. The other papers study four-wave interactions, curvature under subdivision, correlations under refinement, convergence of spin sums and the information in a quantum four-simplex.

## Main results

### [Graviton Vacuum Fluctuations and Nonlinear Einstein Dynamics from Lorentzian EPRL Spin Foams](papers/graviton-vacuum-fluctuations-and-nonlinear-einstein-dynamics/README.md)

**[PDF](papers/graviton-vacuum-fluctuations-and-nonlinear-einstein-dynamics/graviton-vacuum-fluctuations-and-nonlinear-einstein-dynamics-from-lorentzian-eprl-spin-foams.pdf)** · 22 December 2026 · Draft for mathematical review · [Supplement](papers/graviton-vacuum-fluctuations-and-nonlinear-einstein-dynamics/supplement/README.md) · [Proof guide](papers/graviton-vacuum-fluctuations-and-nonlinear-einstein-dynamics/supplement/review.md)

**Under joint hypotheses, one prepared amplitude yields the complex free graviton covariance, the mixed second-order Einstein response and the Einstein four-wave tree.** The incoming state prescribes the vacuum spectrum. The first two readings can be reconstructed in the last layer. The scattering detectors remain in the laboratory.

A separate argument removes the strong interior displacement penalty for scattering. With additional localization estimates, the remaining Gaussian can act on vertex displacements alone. The uniform estimates still require joint verification on one family.

### [Recovering the Einstein Four-Wave Interaction in Lorentzian EPRL Spin Foams](papers/einstein-four-wave-interaction/README.md)

**[PDF](papers/einstein-four-wave-interaction/recovering-the-einstein-four-wave-interaction-in-lorentzian-eprl-spin-foams.pdf)** · 21 December 2026 · [Supplement](papers/einstein-four-wave-interaction/supplement/README.md) · [Proof guide](papers/einstein-four-wave-interaction/supplement/review.md) · [alphaXiv v2](https://www.alphaxiv.org/abs/2612.lorentzian-eprl-einstein-four-wave-interactionv2)

**A fourth derivative at fixed mean of a common spin record recovers the quartic contact and all three exchanges of the Einstein tree.** The result holds for four separated wave packets in a joint refinement and large-spin limit at fixed real $\gamma\ne 0$. A detector calibrated from lower moments gives the same limit. Two displacement terms remain unresolved for the original unconstrained detector.

Page 1 states all three results. Page 11 maps the proofs and explains the limits of the preparation.

### [Curved Regge response from degenerate refinement in Lorentzian EPRL spin foams](papers/curved-regge-response/README.md)

**[Revision 5 with proofs](papers/curved-regge-response/curved-regge-response-from-degenerate-refinement-in-lorentzian-eprl-spin-foams.pdf)** · 19 December 2026 · [Supplement](papers/curved-regge-response/supplement/README.md) · [alphaXiv v5](https://www.alphaxiv.org/abs/2612.lorentzian-eprl-regge-responsev5)

**A boundary measurement can detect a curved vacuum Regge solution even when every leading placement of the new vertex has a collapsed triangle.** For a single 1 → 5 move, the paper sums all admissible internal spins and removes the regulator before taking the large-spin limit at fixed $T=\gamma\sqrt{J}>0$. For almost every geometry in an open one-link family, the curved signal survives interference and the limiting probability of detection is positive.

The first seven pages give the argument. Page 9 provides a guide to the ten proof appendices in the same PDF.

### [A uniform relative spectral gap and persistent spin occupation in Lorentzian EPRL refinement](papers/refinement-growth-and-spectral-gap/README.md)

**[PDF](papers/refinement-growth-and-spectral-gap/a-uniform-relative-spectral-gap-and-persistent-spin-occupation-in-lorentzian-eprl-refinement.pdf)** · 20 December 2026 · [Supplement](papers/refinement-growth-and-spectral-gap/supplement/README.md) · [alphaXiv v2](https://www.alphaxiv.org/abs/2612.lorentzian-eprl-spin-foam-growthv2)

**Nonzero spins can persist even as regional correlations vanish.** Under the stated sewing, summability and local vertex assumptions, the leading vector approaches a product across the original faces. With additional reflection and overlap conditions, a positive fraction of final triangles still carry bounded nonzero spins on new and inherited edges.

Under the stated bounds, the transfer operator’s **relative spectral gap exceeds 0.48** at sufficient depth, uniformly over the allowed spin cutoffs and all real values of the Barbero–Immirzi parameter. The local vertex inequalities remain to be verified. Reflection and summability give a regulator-independent growth rate without assuming a gap.

Start with Theorems 1–4 on pages 1–2. The relative gap alone establishes neither a physical mass gap nor a continuum limit.

### [Absolute convergence of Lorentzian EPRL spin foams under subdivision and gluing](papers/absolute-spin-summability/README.md)

**[PDF](papers/absolute-spin-summability/absolute-convergence-of-lorentzian-eprl-spin-foams-under-subdivision-and-gluing.pdf)** · 20 December 2026 · [Supplement](papers/absolute-spin-summability/supplement/README.md) · [alphaXiv v5](https://www.alphaxiv.org/abs/2612.lorentzian-eprl-spin-summabilityv5)

**All ten internal spins of a single 1 → 5 subdivision can be summed absolutely at fixed boundary spins.** The proof uses the direct vertex and orthonormal identity gluing. It covers face weights $(2j+1)^\mu$ for $\mu<7/6$, uniformly in real $\gamma$.

Theorem 1 extends the shell estimate in the Regge paper to product weights. Sections 5–8 treat coupled internal edges and transfers across triangulated spheres. The latter bounds take a square sum over the two open ends.

## Quantum information and geometry

### [What Four Tetrahedra Cannot See: Hidden Coherence in a Quantum Four-Simplex](papers/what-four-tetrahedra-cannot-see/README.md)

**[PDF](papers/what-four-tetrahedra-cannot-see/what-four-tetrahedra-cannot-see-hidden-coherence-in-a-quantum-four-simplex.pdf)** · 7 December 2026 · [Supplement](papers/what-four-tetrahedra-cannot-see/supplement/README.md) · [alphaXiv v3](https://www.alphaxiv.org/abs/2612.quantum-four-simplex-hidden-coherencev3)

**At spin 1, knowing every four-tetrahedron marginal still leaves two complex coherences undetermined.** For states invariant under relabeling the five tetrahedra, the paper gives the full set of states compatible with those marginals. At spin ½, any three-tetrahedron marginal determines the state in the same symmetry sector.

## Technical studies

The [study index](studies/README.md) groups 21 studies by topic. The [publication map](shared/publication-map.md) links to earlier editions and their original supplements. Each PDF links to the Git revision containing its supporting material.

<details>
<summary>Reproduce the calculations with Julia</summary>

Run `julia --startup-file=no shared/verify.jl` from the repository root with Julia 1.12.3. The [verification guide](shared/README.md) distinguishes fresh calculations from checks of archived data. The [vacuum and dynamics](papers/graviton-vacuum-fluctuations-and-nonlinear-einstein-dynamics/supplement/README.md), [fixed-mean four-wave](papers/einstein-four-wave-interaction/supplement/README.md), [spectral gap](papers/refinement-growth-and-spectral-gap/supplement/README.md) and [Regge](papers/curved-regge-response/supplement/README.md) supplements list additional checks to run separately.

[Notebook inventory](shared/inventory.md)

</details>

Jan Erik Sola Foss initiated the research and used GPT-6.3 through OpenAI Codex for analysis, code, verification and manuscript preparation. Earlier work used GPT-6.2. Independent specialist review is pending.
