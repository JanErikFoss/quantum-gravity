# Growing-cut-tube proof map

The target is the paper’s Growing cut tubes theorem, at fixed boundary
and linear face weight. The exponents are `1 - 24η` at a 4+1 cut and
`2 - 19η` at a 3+2 cut. Here η is the width exponent from the paper.
The full-width results in `CutFullWidth.lean` concern a different budget.

| Step in the paper | Lean status |
| --- | --- |
| Active graph in a daughter is empty, a triangle or a square, and crossing faces have three incidences | `GrowingCutGraph.lean` models the complement-pair indexing and checks edge counts and degrees, as well as the five 4+1 and ten 3+2 cut representatives. |
| Normalized wedge coefficient in a long boost, magnetic estimate, and coherent-state binomial averaging | `GrowingCutLong.lean` defines the diagonal magnetic pairing, derives the binomial endpoint factors from a bound on the boost diagonal, and proves their uniform pole average. The representation formulas for the boost diagonal and the coherent-state weights, and the Haar-to-pole-coordinate change, remain to be proved. `GrowingCutWedge.lean` isolates the projective radial density and its beta majorant for the off-middle magnetic modes and verifies the full normalized scalar-envelope bound for the middle mode, given the unit-modulus phase. `GrowingCutOffMiddle.lean` uses mathlib’s beta integral and combines both cases into the long magnetic bound for the supplied scalar formula. The representation must still yield that formula, including the pole exchange. `GrowingCutBeta.lean` verifies the finite-product beta-normalization ratio and its uniform bound for the off-middle modes. |
| Short-edge estimates at fixed rays | Requires uniform transport estimates and the bounded-chart orbit tube bound. |
| One complete daughter integral | `GrowingCutRadial.lean` proves integrability of the complete ten-link radial envelope from a center-independent one-link integral. `GrowingCutDaughter.lean` combines this with separate rotation factors. Still needed: derive those hypotheses from the physical amplitude, verify the short forest and justify its thickening chart. `GrowingCutThickening.lean` verifies the collapsed integral comparison for product-ball fibers, given their uniform finite positive volume and the displacement inequalities. |
| Shared tetrahedron ray volume and discarded-ray error | Formalize the coherent-state projector and the magnetic concentration bounds. |
| Admissible label count and tail | Connect the tube count to the amplitude majorant. `LocalToGlobal.lean` already proves summability of polynomial times geometric shell envelopes. |

The active graph alone supplies no bounds on wedge kernels or integrals.

The first checkpoint is a uniform bound for a complete daughter integral. Reassess the rest of the end-to-end scope after that bound is verified.


## Existing arguments to reuse

- [Normalized cut-ray tails](../sector-notes/SPINFOAM_NORMALIZED_CUT_RAY_SUMMABILITY.md)
  supplies the mixed short/long routing, the collapsed radial comparison
  by thickening relative coordinates, and an all-short argument through
  the rank of the alignment constraints. The manuscript’s growing-tube
  proof uses the short-edge moment and orbit-volume argument, which is
  the route to compare against when formalizing that case.
- [Fixed-boundary proof and local cover](../sector-notes/SPINFOAM_SPIN_SUMMABILITY.md)
  records the later, wider sector argument. Its [3+2](../sector-notes/SPINFOAM_CUT_FULL_WIDTH_32.md)
  and [4+1](../sector-notes/SPINFOAM_CUT_FULL_WIDTH_41.md) proofs already
  supply finer daughter bounds in natural language. Use those as source
  material for future width extensions. The current checkpoint is the
  Lean verification of the growing-tube daughter bound. It needs the
  analytic estimates in a form Lean can apply to the defined amplitude.


## Trust and reuse

The graph enumeration uses compiled finite decisions, as reported in
`Audit.lean`. The magnetic pairing, pole average, projective envelope,
radial integrability and conditional daughter estimate use the standard
Lean axioms reported by the same audit. In the conditional daughter
estimate, the radial hypotheses are the measurable distance and
center-independent one-link integral. The rotation hypotheses are
the pointwise factorization and the averaged one-factor bounds.
These are assumptions at the physical interface, not Lean axioms.
The radial result can also be used as the full-space majorant in a
collapsed-coordinate argument, once the bounded displacements and
positive volumes of the thickening fibers are established.
