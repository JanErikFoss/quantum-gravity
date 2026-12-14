# A fold and two signed contacts in a Lorentzian saddle continuation

[Research collection](../../README.md) · Jan Erik Sola Foss · Working paper · 14 December 2026 · **[Download PDF](a-fold-and-two-signed-contacts-in-a-lorentzian-saddle-continuation.pdf)**

*When two stationary points exchange places, what happens to their intersection with the integration cycle?*

A numerical continuation resolves the exchange of a stationary pair and oppositely oriented contacts with a real integration slice. The pair of observed contacts has zero signed subtotal. Neither a complete intersection number nor a global Stokes jump follows.

## Motivation

A fold concerns critical points of the action. A Stokes connection concerns trajectories between them. Contact with the integration slice asks a third question. Separating these tests prevents phase alignment alone from being counted as a change of cycle.

## Construction

Augment the hard stationarity equations by a normalized Hessian null vector. In a local soft coordinate w with displacement δ the leading action is bwδ+cw³/6. Its critical branches satisfy w²=−2bδ/c. Their action separation has magnitude (4/3)|b|√(2|b|/|c|)|δ|^(3/2). Following a small circle also tests the permutation of the branches.

## Results

The two smallest singular values at the candidate fold are approximately 3.27 × 10⁻¹⁰ and 0.31191. The discrepancy in the splitting law decreases from 2.23% to 0.43%. Near the phase crossing, a graded trajectory solve gives an incoming midpoint residual of 2.87 × 10⁻¹² and join mismatch 1.43 × 10⁻¹⁴. A failed initial scan and changes of seed limit the interpretation of convergence.

## Interpretation and limits

After boundary displacement the direct and returning contacts have signs +1 and −1 at both 96 and 128 steps per interval. The projected floors at 128 are 0.14373 and 0.69320. Earlier transport near the launch point gave a direction cosine as low as 0.688. Stable endpoint signs alone cannot certify the intervening transport or exclude other contacts.

## Related literature

[Spinfoam on Lefschetz Thimble](https://arxiv.org/abs/2012.11515) · [Complex critical points and curved geometries in four-dimensional Lorentzian spinfoam quantum gravity](https://arxiv.org/abs/2110.10670)

## Research and authorship

Jan Erik Sola Foss initiated the project. GPT-6.2 was used through OpenAI Codex for research and code development. This manuscript was drafted with AI assistance from the project records. Independent specialist review is pending.

## Related papers

[Compact contour deformation](../../papers/compact-contour-deformation/README.md) · [Saddle interference](../../papers/saddle-interference/README.md)

<details>
<summary>Research notes, data and Julia code</summary>

[LaTeX source](supplement/latex/a-fold-and-two-signed-contacts-in-a-lorentzian-saddle-continuation.tex) · [Source excerpts](supplement/evidence.md) · [Supporting calculations](supplement/README.md)

</details>
