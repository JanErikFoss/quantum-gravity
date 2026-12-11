# Growing-cut-tube proof map

The target is the paper’s Growing cut tubes theorem, at fixed boundary
and linear face weight. The exponents are `1 - 24η` at a 4+1 cut and
`2 - 19η` at a 3+2 cut. Here η is the width exponent from the paper.
The full-width results in `CutFullWidth.lean` concern a different budget.

| Step in the paper | Lean status |
| --- | --- |
| Active graph in a daughter is empty, a triangle or a square, and crossing faces have three incidences | `GrowingCutGraph.lean` models the complement-pair indexing and checks edge counts and degrees, as well as the five 4+1 and ten 3+2 cut representatives. |
| Normalized wedge coefficient in a long boost, magnetic estimate, and coherent-state binomial averaging | `GrowingCutLong.lean` defines the diagonal magnetic pairing, derives the binomial endpoint factors from a bound on the boost diagonal, and proves their uniform pole average. The projective Haar-to-pole law is now verified in GrowingCutSU2Orbit.lean. `GrowingCutWedge.lean` isolates the projective radial density and its beta majorant for the off-middle magnetic modes and verifies the full normalized scalar-envelope bound for the middle mode, given the unit-modulus phase. `GrowingCutOffMiddle.lean` uses mathlib’s beta integral and combines both cases into the long magnetic bound for the supplied scalar formula. `GrowingCutSpinor.lean` derives the formula for the axis boost from the homogeneous monomial on the normalized spinor chart. It proves the diagonal normalization at zero rapidity and cancellation between distinct magnetic modes. `GrowingCutProjectiveMeasure.lean` and `GrowingCutProjectiveJoint.lean` identify the normalized affine projective area with the product of uniform pole and azimuth coordinates. GrowingCutCartan.lean proves the decomposition in the actual SL(2,C) group with both axis frames in SU(2). GrowingCutCovariance.lean proves covariance of the normalized coherent projective integral. GrowingCutWedgeTransfer.lean identifies its finite magnetic expansion with the diagonal pairing and obtains the pointwise physical long-wedge bound. `GrowingCutCoherent.lean` derives the binomial weights of unit coherent spinors, proves the pole-exchange identity, and checks the long coherent wedge bound in the axis chart. `GrowingCutMobius.lean` proves the projective change of variables and the inverse-boost identity for the positive gamma-zero envelope, so the long-wedge bound uses both poles without assuming a symmetry of the absolute diagonal coefficients. `GrowingCutBeta.lean` verifies the finite-product beta-normalization ratio and its uniform bound for the off-middle modes. |
| Short-edge estimates at fixed rays | Verified for the physical wedge in the short-jet, short-tube and short-integral modules. The integrated power is uniform in both unit coherent endpoints and in the fixed parent group element. |
| One complete daughter integral | Verified for a complete physical all-long triangle or square in GrowingCutLongSelection.lean, and for the complete all-short square and triangle in GrowingCutShortSquare.lean and GrowingCutShortTriangle.lean, on the four-copy Lorentz Haar measure. GrowingCutTriangleFull.lean and GrowingCutSquareFull.lean cover all markings and prove the complete Haar bounds for the triangle and square respectively. GrowingCutPhysicalThickening.lean establishes the radial comparison in physical Lorentz Haar coordinates, including integrability after collapsing a single short leaf. |
| Shared tetrahedron ray volume and discarded-ray error | GrowingCutCoherentResolution.lean verifies the weighted coherent identity on the shared legs before and after any orthogonal projection. GrowingCutHaarProjector.lean verifies the Haar projector and incidence bound for continuous unitary leg actions. GrowingCutPhysicalSpinAction.lean identifies the action on the physical magnetic ket, gives the physical projector and extends the wedge radial bound to arbitrary magnetic vectors. GrowingCutPhysicalIncidence.lean inserts that projector into one actual daughter rotation with the full radial envelope. GrowingCutRayCap.lean gives the retained local ray volume and its product bound in the two-large-spin regime. GrowingCutMagneticWindow.lean and GrowingCutMagneticConcentration.lean prove magnetic rejection for the physical projector. GrowingCutDaughterRejection.lean integrates this rejection over all four physical Lorentz Haar variables of one daughter. GrowingCutGluing.lean transfers one offending-incidence bound to the five-daughter coherent product and proves the retained/rejected partition bound. |
| Admissible label count and tail | GrowingCutOldLabels.lean and GrowingCutDyadic.lean derive the admissible old-edge count and dyadic majorant. GrowingCutTubeConvergence.lean sums the actual coefficient over all fifteen tubes. |

The active graph alone supplies no bounds on wedge kernels or integrals.

The geometric daughter checkpoint is met across all boost markings
of both active cycles. These bounds are local to one daughter. To turn them into the paper's convergence theorem, verify the
shared-tetrahedron projection and ray-volume estimates and connect the
resulting spin envelope to the tube count. The short-square estimate
does not supply the near-degenerate or non-cut estimates that the
unrestricted ten-spin sum needs. The current cut-graph counts use
native computation. An end-to-end standard-axiom audit must also
replace those native checks or bypass them with kernel-checked proofs.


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

The spinor convention follows [Barrett et al., Eq. (4) and Sec. 2.4](https://arxiv.org/abs/0907.2440). The radial coordinate is the squared first-component norm and the azimuth is divided by $2\pi$. The real part of the homogeneity arises from the action on the squared spinor norm, and the remaining factor is a unit-modulus phase.

The affine density is $1/(\pi(1+|z|^2)^2)$ relative to plane Lebesgue measure. `affineNormalizedPolar_map` proves the exact product-chart law for it, and `affinePole_overlap_integral` gives the mass $2/(n+2)$ of a single overlap raised to spin power $n/2$. The same law for the projective image of a normalized Haar rotation is established below.

The rotationAffine_map theorem proves invariance of that affine chart
measure under all unit spinor rotations. It removes the null pole on
each side, verifies the inverse chart map, and proves the Jacobian
cancels the change in density. The orbitMeasure_eq_of_transitive theorem
separately proves the normalized right-Haar orbit law for a measurable
transitive group action with an invariant probability. GrowingCutSU2Orbit.lean applies this principle to mathlib's actual
special unitary 2-by-2 matrices acting on OnePoint ℂ, including the
projective point at infinity. It verifies the rotation normal form,
measurability, invariance and transitivity. The resulting
spinRotation_haar_ray theorem identifies the entire orbit probability
for any fixed ray and any normalized right-invariant rotation measure.
The spinRotation_haar_pole theorem obtains its uniform pole marginal.
The spinRotation_haar_long_endpoint theorem gives integrability
and the uniform 8/(n+2) endpoint bound for 0 ≤ q ≤ 1/2. The physical
daughter integral still needs the covariant wedge factorization and
the radial and short-edge hypotheses in the proof map above.

GrowingCutSpinorOrbit.lean identifies the projective action with the
actual rotation of a two-component spinor, and the projective pole
coordinate with the squared first-component norm of a unit spinor.
It verifies that the endpoint estimate survives an arbitrary fixed
axis-frame rotation. The coherentAxisWedge_framed_haar_bound theorem
integrates the modulus of an actual long axis-chart coherent wedge over
two independent Haar rotations, yielding (4/(1-a)) exp(-a r)
times (8/(n+2))^2. It does not average each wedge independently in a
daughter: wedges incident to the same tetrahedron share its rotation,
so the daughter must select one endpoint per active node and retain a
bounded envelope for unused endpoints.

GrowingCutCartan.lean obtains the nonnegative axis boost from Hermitian
diagonalization of the Gram matrix and corrects the compact frames to
determinant one. The rapidity is intrinsic, given by the inverse
hyperbolic cosine of half the Gram trace, and the actual group action
on a spinor agrees with the two rotated axis frames. The relative
rapidity is measurable, symmetric and left invariant. For any
sigma-finite left-invariant measure on SL(2,C), the ten-link radial
envelope is integrable if the single one-link integral at the identity
is finite. Identifying the radial Haar density in the required chart
and proving that one-link hypothesis remain separate steps.

GrowingCutCovariance.lean defines the normalized coherent wedge as the
projective integral of two lowest-type homogeneous sections. It checks
independence of the unit representative of a ray, uses the invariant
projective probability to move the right rotation into the outgoing
spinor, and moves the left rotation into the incoming spinor. The
azimuth shift in the product chart gives the projective rotation
z ↦ -z; its invariance identifies the wedge integral with evaluation
on the exact existing pole/azimuth chart. The binomial expansion is
proved pointwise using mathlib's add_pow. GrowingCutWedgeTransfer.lean passes the finite sums through the
integral, verifies the normalization of the surviving diagonal, and
uses the earlier off-diagonal cancellation. Thus the long pointwise
estimate now applies to the actual Lorentzian wedge, with the two
endpoint axis factors from its Cartan frames.

GrowingCutWedgeBounded.lean bounds the normalized magnetic diagonal
by one at every rapidity. The squared positive integrand is the
product of the unboosted beta density and its Jacobian-weighted
pullback. An arithmetic mean bound and the verified substitution
give the result without invoking representation-theoretic unitarity.
Summing with the binomial coherent weights yields the uniform norm-one
bound for the actual wedge, and combining the two rapidity regimes
gives a spin-independent radial majorant. This does not supply
spin decay for short active edges. Their angular/orbit estimates and
the physical Haar chart are still needed in the daughter integral.

GrowingCutPhysicalDaughter.lean defines the actual gauge-fixed coherent
daughter as the product of the ten physical wedge integrals at relative
matrices g_i⁻¹ g_j and integrates the four free Lorentz matrices.
The wedge is jointly measurable in its matrix and both spinors without
making a measurable choice of Cartan frames. For any unit endpoint
spinors, the whole daughter is absolutely integrable, conditional
only on finiteness of the one-link origin Haar integral M with
exponential rate 5a/2. The five-star comparison yields the explicit
uniform bound C_a^10 M^4 for the modulus of the daughter integral.
This is a spin-independent bound, not yet the sector power bound:
it neither establishes the physical Haar radial density nor retains
the spin gains of the necessary long and short markings.

GrowingCutUpperHalf.lean gives a measurable bijection from the actual
Lorentz matrix to a point (z,t) of complex upper half-space, t>0, and
an SU(2) fiber. The Hermitian Gram matrix determines z and t. In these
coordinates the rapidity is arcosh((t^2+|z|^2+1)/(2t)).
Left multiplication by an upper frame is a translation and joint
horizontal/height scaling. The Weyl rotation is Euclidean inversion
followed by a reflection of the horizontal real coordinate. This
provides explicit maps for the Haar-density check; the product-measure
identification has not been assumed or proved here.

GrowingCutUpperIntegral.lean defines the upper-half-space candidate
measure as horizontal Lebesgue area times dt/t^3, with a finite
compact-fiber measure, transported to the actual Lorentz group by
upperDecomp. It proves sigma-finiteness and integrability of the
one-link exp(-c r) whenever c > 2. It bounds the rapidity factor by
a product of real power tails in the two horizontal coordinates and
in the positive height. The daughter bound therefore applies to this
candidate for a > 4/5 once left invariance is established. The
one-link tail computation no longer needs a separate assumption,
but calling the candidate Haar still requires the invariance proof.

GrowingCutUpperJacobian.lean proves invariance of Euclidean
half-space volume with height weight t^-3 under horizontal
translations, positive dilations, horizontal reflection and
unit inversion. It uses mathlib's derivative of inversion:
a norm-dependent scale times a reflection with determinant
of modulus one. It also verifies the skew-product formula for
left multiplication in the Lorentz decomposition. Any
left-invariant compact-fiber probability then lifts each
base-preserving action to an invariant action on the candidate
group measure. Identifying the Euclidean weighted volume with
the complex-coordinate candidate volume and covering the full
group action remain necessary to apply this lift to Haar measure.

GrowingCutUpperTransport.lean identifies the real weighted volume
exactly with the base measure of the complex Lorentz chart and
transfers the frame and Weyl invariances. GrowingCutLorentzGenerators.lean
uses the two Bruhat cells of determinant-one matrices to prove that
translations and the Weyl element generate the whole group.
GrowingCutUpperLeftInvariant.lean then proves full left invariance of
the candidate on the actual Lorentz group whenever the compact
fiber measure is finite and left invariant. The candidate is
nonzero for nonzero fiber. The radial bound for the entire daughter
now needs no further origin-integrability or Lorentz-invariance
hypothesis for this explicit measure. A compact Haar normalization
and comparison with an arbitrary topological Haar normalization
are separate from this measurable construction. The spin gains and
short-edge geometry needed for cut summability are still missing.

GrowingCutHaar.lean closes the measure assumptions for the radial
daughter bound. It builds normalized two-sided Haar probability on the
actual compact SU(2) fiber and proves that the Lorentz chart measure
is topological Haar, by comparison with mathlib's Haar measure using a
finite, nonzero normalization constant. The one-link integral and
the whole spin-independent daughter bound then hold for any Lorentz
Haar normalization. The module also proves that the inverse-transpose
action on the physical endpoint spinors preserves compact Haar, that
the rapidity is independent of the two compact factors, and that the
actual long endpoint still gains 8/(n+2) under the dual rotation.
The next analytic obligation is to select and integrate one endpoint
per active node in the shared-rotation daughter and to prove the
complementary short-edge gain.

GrowingCutDaughterSplit.lean verifies the exact product-measure
change of variables from the four original Haar matrices to four
base positions and four independent compact rotations. The radial
envelope depends only on the base positions. GrowingCutLongSelection.lean
then treats each selected-long marking in the actual daughter.
At fixed base positions it picks the Cartan frames, retains one
endpoint factor per marked free tetrahedron, and integrates the
four shared rotations without counting any rotation twice.
The original matrix integral over this sector is bounded by
C_a^10 M^4 times the product of 8/(n_e+2) over those selected
endpoints. Concrete cyclic selections give three such factors for
a triangle and four for a square. This establishes a complete
long-sector bound, but not the mixed or all-short sector bounds
required to sum all configurations in either cut tube.

### Short edges: moment-to-overlap step

GrowingCutShortMoments.lean uses mathlib's symmetric linear maps, inner
products, and Cauchy–Schwarz to prove the overlap estimate without
spectral projections. For centers μ and ν of the same symmetric
operator on a common invariant test space, it moves one centered
operator across the inner product and iterates. If the centered norm
moments through order N are bounded by A R^m and B R^m, the overlap
is bounded by A B (2R / |μ−ν|)^N. With R = C√s and a gap at least
c s D, this is A B (2C / (c√s D))^N. The operator need not be bounded,
and the test space need not be complete.

This proves the abstract decay step in the paper's short-edge lemma.
The representation-specific moment and center-gap bounds, the geometric
orbit-volume gain, and the incorporation of those gains in the mixed and
all-short daughter integrals are not established by this module.

GrowingCutShortCoefficients.lean verifies the coefficient estimates in
the minimal highest-weight window for the paper's canonical formulas at
ρ = γ j. The adjacent boost coefficient times a ladder of size at most
3l, and both same-type magnetic ladders, are bounded by explicit constants
times √j. The same-type boost factor is bounded by |γ|. Centered
rotation and boost diagonals are uniformly bounded in the window, and
the finite-spin longitudinal boost mean differs from γj by at most |γ|.
These are bounds on the formulas, not a proof that they are the action of
the differentiated homogeneous representation. The next analytic link is
to identify the generator on the common test domain and iterate its
finite-band action on the physical coherent vectors.

GrowingCutShortLadder.lean proves the finite-band iteration. After t
generator factors the offsets satisfy 0 ≤ l−j ≤ t and 0 ≤ l−m ≤ 2t,
provided nonzero transitions stay admissible and each factor moves l and
m by at most one. One step costs at most its absolute row-sum bound
R, so all centered powers through order N cost at most R^k at order k.
The proof also translates the discrete window to the scalar estimates
and connects centered powers directly to the symmetric-generator
overlap lemma. This closes the iteration argument once the physical
action is identified. It does not supply the basis, generator action,
or bounded-transport hypotheses for the homogeneous model.

GrowingCutShortBoost.lean starts the identification of the generator
in the homogeneous realization of the actual wedge. It differentiates
the axis boost pointwise on unit spinors for every minimal-type magnetic
monomial. The result splits into the longitudinal scalar and a multiple
of x−(t+1)/(n+2), where x is the squared first spinor coordinate. The
same derivative is verified on the projective chart pairing. At the
t=0 pole, the centered polynomial has zero mean and exact normalized
variance (n+1)/((n+2)^2(n+3)). No differentiation under the integral
or passage to a Hilbert-space operator is asserted yet. The higher-type
and transverse actions, common domain, and bounded group transport
remain to be connected to the finite-band calculation.

GrowingCutShortBoostPolynomial.lean extends the identification to all
polynomial multiples at fixed magnetic label t. The differential
operator on the polynomial is V(x) p(x) + 2x(x−1) p′(x), with V the
affine minimal multiplier. Its powers are proved to be the actual
pointwise rapidity derivatives at arbitrary rapidity and on nonzero
spinors, and the polynomial degree grows by at most one per step.
This supplies an invariant polynomial family for axial boosts. It
does not yet prove the required norms of those iterates, the transverse
generator formulas, or the transported common-domain overlap bounds.

GrowingCutShortBoostNorm.lean proves the physical longitudinal norm
bound at the highest-weight pole. With y = (n+2)x, the normalized beta
weight (n+1)(1−x)^n has y^m moment bounded by m!. The centered generator
has a two-term coefficient recurrence, which bounds every fixed power
in the y scale uniformly in n for ρ = γ n/2. This yields a uniform
bound for the integrated squared norm of every fixed-order phase-centered
pointwise derivative, on the actual homogeneous coherent state. This
is stronger than the required spin power for this longitudinal component.
It gives neither the transverse or mixed-generator norm bounds nor the
common-domain symmetry and transport steps for a general short edge.

GrowingCutShortTransverse.lean differentiates the same homogeneous
coherent function along a general spinor path through a unit spinor.
An explicit determinant-one matrix path realizes arbitrary complex
off-diagonal tangents, including the transverse rotation and boost
directions. At the highest-weight pole the normalized squared norm of
the first transverse derivative is bounded by
9 n ((1+|γ|)(|u|+|v|)+|v|)^2 for n ≥ 1, using the exact beta integral.
The first transverse derivative therefore has the required √n scaling.
This does not yet iterate transverse or mixed generators, transport
the estimate, or establish short-edge decay for general relative
matrices.

GrowingCutShortJet.lean proves exact closure for mixed spinor and
conjugate monomials with a homogeneous radial factor. It identifies
the initial monomial with the actual coherent pole. A determinant-one
path realizes the general traceless complex tangent, and the derivative
is verified at any nonzero spinor. The transverse terms consist of two
terms with lowered radial exponent and four magnetic shifts. The
diagonal terms consist of two lowered-radial terms and a scalar term.
This is a direct alternative to constructing the canonical compact-type
basis. The next steps for this route are to track centered coefficients
and weighted pole norms uniformly across the resulting finite jet
expansions, then establish the transport and symmetry needed for
off-diagonal overlaps.

GrowingCutShortJetNorm.lean rescales a spinor jet by (√(n+2))^(a+c),
where a+c counts the first-coordinate factors, and proves uniform
normalized chart norms at fixed jet order. The theorem uses the
physical beta weight and tracks the exponent window under every
nonzero magnetic move and every radial child. It proves the
longitudinal phase rate is purely imaginary. After phase removal the
two large diagonal terms cancel in the original jet, and the new
first-coordinate-pair child acquires the exact factor 1/(n+2) in the
rescaled basis. This verifies the cancellation and all basis norms;
the full centered row bounds and iteration into a mixed physical
moment estimate are not yet wired together.

GrowingCutShortJetRow.lean assembles all eight centered transitions
(two diagonal, two transverse radial, and four magnetic shifts) in
the rescaled basis. Every nonzero coefficient lands in the next jet
window, and the row equals the derivative along the actual
determinant-one path with pole phase removed. For ρ = γ n/2 the
absolute row sum is at most
128(1+|γ|+k)(1+|a|+|u|+|v|)√(n+2) at depth at most k.
The next link is to realize the iterated derivatives and their chart
norms on the same function space, and then handle bounded group
transport and symmetry.

GrowingCutShortJetMixed.lean closes the repeated-derivative estimate
at the physical coherent pole. It verifies that the finite row
evolution equals actual successive phase-centered derivatives along
the determinant-one paths, and uses Cauchy–Schwarz and the basis norms
to bound the normalized squared chart norm by C_N (n+2)^N for
every bounded word of length N. The bound holds uniformly in the
azimuth and choices of Lorentz directions. The next links are
constructing the common projective inner-product domain, verifying
symmetry and covariance under finite group transport, and converting
the moment bounds to physical wedge suppression off the orbit tube.

GrowingCutShortUnitary.lean proves the full Lorentz change of
variables for the physical projective pairing. A measurable
degree −4 product on spinors has the same projective integral as
its flat affine integral divided by π. Translations preserve that
flat integral and Weyl inversion contributes exactly |w|⁻⁴.
These generate every determinant-one Lorentz matrix, proving
simultaneous transport invariance. The coherent wedge integrand
is proved to satisfy the degree condition and the resulting
transport identity is stated for the actual wedge. This supplies
the change of variables for the common inner-product argument;
it does not yet identify the completed domain of the differentiated
waves or justify differentiating the transported pairing.

GrowingCutShortPairDiff.lean proves differentiation under the
physical projective integral using a uniform derivative bound on the
compact normalized spinor shell. The pointwise product rule applies to
jets along the actual Lorentz path. The physical jet exponent ledger
implies the same complex homogeneity for every depth, so pairs have
degree −4 and the Lorentz transport identity applies to them.
Differentiating that identity verifies the integrated skew-symmetry
of the infinitesimal generator on every pair of physical jets.
The common domain including transported jets, and the geometric
gap and orbit-volume estimates, still need to be used to obtain
decay of a general short wedge.

GrowingCutShortJetTransport.lean identifies the direction of the
differentiated transported jet with the traceless matrix g X g⁻¹.
The differentiated pairing identity now holds for two physical jets
independently transported by arbitrary Lorentz matrices. On a
rapidity-R region the adjoint direction size remains at most
(1+24 cosh R) times its original size. The coefficient bound is
spin-independent and is obtained directly from the two-by-two
Cartan Gram trace. The repeated transported centered estimates,
the comparison of the two phase means with bivector mismatch, and
the orbit-tube bound still need to be assembled.

GrowingCutShortJetProjective.lean lifts the radial estimates to
the actual full projective norm. On the open pole chart the
chosen chart spinor and the affine unit representative agree
exactly. Fubini now integrates the uniform azimuth-wise bounds,
and the homogeneity of each mixed profile proves that Lorentz
transport preserves its full projective norm. The module bounds
the transported physical mixed derivatives in the adjoint
directions on every bounded-rapidity region. It does not yet
iterate the integration-by-parts identity to bound the actual
wedge by that norm and the gap of the two pole phase rates.

GrowingCutShortOverlap.lean iterates the phase-gap identity on
the physical projective pairing, using the full mixed norms on
both independently transported states. For bounded rapidity and
each fixed order N, the coherent wedge with arbitrary unit
endpoints is bounded by a fixed constant times
(√(n+2)/|phase gap|)^N for any generator with nonzero gap
(the constant also records the generator-coordinate bound).
This is an estimate on the actual wedge. It does not yet
identify the size of the gap with bivector mismatch, bound
the measure of its complementary matching tube, or finish
the mixed and all-short daughter integrals.

GrowingCutShortBivectorGap.lean identifies the diagonal entry of
the transported generator with one half of the trace pairing
against the transported traceless pole involution. The dual
generator i Aᴴ/‖A‖, where A is the difference of the pole
involutions, gives an exact phase gap n‖A‖/2 with direction
size at most four. Hence the actual wedge outside the tube of
radius L/√(n+2) is bounded by a fixed-order constant times L⁻ᴺ.
The module also proves that the pole centralizer is diagonal
and that a small mismatch controls both complex off-diagonal
matrix entries at bounded rapidity. This is the geometric
reduction for the four-dimensional volume bound, not yet that
Haar-volume bound itself.

GrowingCutShortTube.lean proves the uniform fourth-power Haar
volume bound for the matching tube at bounded rapidity. In the
upper-half-space chart, the mismatch controls a horizontal disk
and a compact off-diagonal disk, while the height and t⁻³ density
are uniformly bounded. The squared compact entry is uniform on
(0,1). Left Haar invariance and right compact invariance move
the actual two endpoint frames to the standard pole without
changing rapidity or the Frobenius mismatch. The resulting tube
bound applies to every pair of unit coherent endpoints.

GrowingCutShortIntegral.lean combines the tube volume with the
off-tube decay for the actual Lorentzian coherent wedge. With a
cutoff L the two terms are proportional to (L/sqrt(n+2))^4
and L^(-N) times the finite mass of the relative-rapidity ball.
Taking L=(n+2)^η and Nη≥2 proves a bound C(n+2)^(-2+4η),
uniform in both endpoints and in the fixed parent Lorentz
variable. The radius and the Barbero–Immirzi parameter are fixed,
n is the positive doubled spin, and η can be any positive number
(for a decay gain take η<1/2). The proof uses mathlib's restricted
lower integrals, Haar translation, and real powers. This is a
single physical edge estimate, not yet a bound on a complete
daughter. Combining the selected short edges with the long and
radial bounds in a common daughter integral remains to be done.

GrowingCutShortPath.lean applies Tonelli and left Haar invariance to
the path left after removing the closing edge of an active cycle.
The selected physical short-edge integrals multiply, with the root
held fixed. A second identity retains an arbitrary nonnegative
measurable root weight and integrates over the original product
Haar coordinates. For an active square, the three-edge path uses
all three nonroot variables in the four-group integral.

GrowingCutShortDisplacement.lean proves a bounded-displacement cost
for physical radial links by comparing the exact Cartan Gram trace
with the submultiplicative Frobenius norm from mathlib. It also proves
the all-short square radial estimate. The four gauge-to-active
links give a bound proportional to exp(-4a r(root)), using just the
bounded rapidities of the three adjacent selected path edges.

GrowingCutShortSquare.lean uses this estimate to dominate the full
ten-wedge integrand by the radial weight times the three physical
short-edge factors. The four gauge links carry the radial weight and
the three other links are bounded by one. The root-weighted Tonelli
identity then bounds the absolute integral over all four group
variables. For fixed gamma and threshold log(24), at eta = 1/12 the
bound is C K^(-5) when the three selected doubled spins are positive
and each doubled spin plus two is at least K > 0. The same C works
for all unit coherent endpoints, and no cutoff on the root rapidity
is imposed. The proof actually works without imposing shortness on
the fourth, closing edge of the square.

GrowingCutShortTriangle.lean proves the complete all-short triangle
bound with all four original Lorentz group variables. The two
selected path edges supply spin decay. Three gauge links and three
links to the spectator supply radial decay. Moving the two path
nodes to the anchor in those six radial factors gives a two-link
chain of rate 3a with 2/3 < a < 1. First integrating the spectator
by Haar translation and then integrating the weighted short path
keeps both radial variables unbounded. At eta = 1/12 the full
sector is bounded by C K^(-10/3), under the same positivity,
unit-endpoint, phase-label and lower spin-scale conditions as
in the square, now for the two selected triangle edges. The
closing edge need not be short for this estimate.

GrowingCutPhysicalThickening.lean proves positivity, finiteness
and center-independence of bounded relative-rapidity ball masses
in the actual Lorentz Haar measure. The complete radial kernel
changes by at most a finite multiplier under bounded displacements
of its five endpoints, even when their absolute rapidities are
unbounded. This verifies the analytic part of the thickening
argument for any measure-preserving coordinate rearrangement whose
thickened points satisfy the displacement bounds. For a single short
leaf, the file proves the rearrangement, the pointwise replacement
bound and the integrability of the collapsed radial kernel over
the three retained groups. This applies to the one-leaf mixed
triangle and square. The pointwise replacement is for the radial
kernel only. The physical short wedge must still be integrated at
its original child position and combined with the long endpoint
averages.

GrowingCutMixedTriangle.lean verifies the complete mixed daughter
for the marking with the (1,2) wedge long and the (2,3) wedge short.
No condition is imposed on the closing (1,3) edge. The proof uses
the actual four-group product Haar measure, with the short wedge
evaluated at the uncollapsed child. The collapsed radial kernel is
integrated over the three retained groups. The weighted compact
averages at the two long endpoints each give 8/(n_long+2), at fixed
boost positions, and the short child gives (n_short+2)^(-2+4η).
The resulting constant is uniform over the unit spinors. In
particular at η = 1/12 the power is K^(-11/3) when both doubled
spin scales plus two are at least K and the short doubled spin is
positive. This proof is written for one indexed representative. The transfer
and complete triangle bound are described below.

GrowingCutDaughterRelabel.lean proves that reversing a relative
Lorentz group element and swapping the two coherent spinors
conjugates the physical wedge at the same phase label. It uses
the exact weight-four transport of the projective integral.
Sorting the relabeled slots may conjugate some factors, so it
is the norm of the ten-wedge integrand that is invariant. Haar
measure is unchanged by the permutation of four coordinates.

GrowingCutTriangleFull.lean transfers the mixed bound to all six
consecutive long/short choices, verifies the sector cover, and
proves a C K^(-3) bound on the absolute physical triangle daughter
over the full four-group Lorentz Haar space. The three triangle
labels have positive doubled spins, each doubled spin plus two
is at least K >= 1, and the phases on those labels are gamma n/2.
The constant is uniform in all unit coherent spinors, without
a restriction on the spectator or radial coordinates. This
closes the triangle daughter estimate for the growing-cut proof.
The shared-tetrahedron inputs are separate.

GrowingCutMixedSquare.lean verifies a complete mixed square
daughter when (1,2) is long and (2,3), (3,4) are short. The
short path is integrated at its original positions over two
Haar variables, and its two relative-rapidity gains multiply.
The two retained groups are unbounded. The collapsed radial
kernel is integrable by thickening both discarded coordinates
in independent bounded balls. The long link retains its two
compact averages, each with factor 8/(n_long+2). The fourth
edge is not constrained. At eta = 1/12 the resulting
common-scale power is K^(-16/3). The binary marking
classification proves there are only three types to cover:
all short, a rotation of this mixed sector, or two opposite
long edges. In particular adjacent long edges do not require
a separate analytic estimate. The same file identifies
the opposite-long marking as a valid selection of four
long endpoints with a gain from both ends of each selected
edge. The full square assembly is described below.

GrowingCutSquareFull.lean uses cycle rotation and exact physical
wedge reversal to transfer the one-long/two-short estimate and the
opposite-long selection. It proves that these sectors, together
with the all-short path, cover the full four-group Lorentz Haar
space. Summing their bounds yields C K^(-4) provided the four
cycle labels have positive doubled spin, each doubled spin plus
two is at least K >= 1, and each phase label is gamma n/2. The
constant is uniform in all unit coherent spinors. No Lorentz
rapidity constraint remains. Both active daughter types now have
the required geometric estimate before the shared-tetrahedron
integrations. The projector, retained ray volume, discarded-ray
error, and the resulting assembled spin-sum bound are not proved
by these daughter modules.

GrowingCutCoherentResolution.lean proves the one-leg resolution of
identity with exactly the dimension weight n+1 in the physical
magnetic components and normalized projective ray measure. The
diagonal uses the existing zero-boost beta integral and the
off-diagonal entries vanish by azimuthal orthogonality. Mathlib
Fubini tensors the identity on any finite number of legs,
including the four shared at a tetrahedron. The file proves the
weighted rank-one resolution after applying any self-adjoint
idempotent matrix P to the tensor ket: the integral is exactly P.
It does not yet construct P from compact SU(2) Haar averaging
for the physical four-leg representation or quantify the gain
from the retained ray window.

GrowingCutHaarProjector.lean constructs the entrywise average on
the actual normalized compact SU(2) Haar measure. For continuous
matrix actions it proves invariance, idempotence and the fixed
vector characterization. The inverse-adjoint law gives
self-adjointness by Haar inversion. It tensors any finite family
of such actions, proves the exact averaging identity for the
product of incidence functionals, and derives the product of
their Euclidean norms times the projected ket norm. This supplies
the compact averaging argument for four leg actions and proves
that the Haar average can be used in the projected coherent
resolution. The input leg actions are still abstract: their
agreement with the spin-n/2 action on coherentComponents and with
the physical wedge functionals is not asserted by this module.

GrowingCutPhysicalSpinAction.lean identifies the spin-n/2 action
by its action on the physical coherent magnetic components. The
binomial inner product is the n-th power of the spinor inner
product, and the coherent identity lets those kets both reconstruct
and separate arbitrary magnetic vectors. The resulting matrix
action is continuous, preserves the Euclidean magnetic norms, and
sends inversion to adjoint. Its tensor Haar average gives the
physical invariant projector used in the weighted coherent resolution.
The file also extends each physical Lorentzian wedge, in Cartan
frames, to arbitrary magnetic vectors with the same radial
operator bound as in the paper. This includes noncoherent
projected states. The oriented incidence application is described below. The
ray-window and complementary error estimates remain open in Lean.

GrowingCutPhysicalIncidence.lean verifies the invariant antilinear
dual on spinors and its isometric realization in the magnetic
basis. Each oriented wedge becomes a linear functional of the
outward moving coherent ket, bounded by its original radial
factor. The dual compact rotation is Haar distributed. At any
one of the four unfixed nodes of the actual daughter, the module
identifies all four incident wedges, holds the other six fixed,
and gives the corresponding compact average bounded by the full
ten-link radial envelope times the physical projected tensor
norm. This is the unconditioned single-incidence average. The
formalization still needs the ray-based choice of incidence,
the matching of that incidence to the shared resolution data
in the glued coefficient, and the insertion of the retained and discarded ray bounds
below into the glued coefficient.

GrowingCutRayCap.lean derives the Bloch-space dot-product formula
from the physical projective spinor section. SU(2) rotation and
the exact pole law give a uniform cap bound for any fixed first
ray. For two labels a,b >= K and a subordinate label c, closure
residual at most tau implies the two-ray overlap is at most
(tau+c)^2/(4ab). This follows by dropping the third vector with
the triangle inequality and using the exact squared norm of the
weighted sum of the two unit Bloch vectors. For tau=sqrt(K L)
and c<=tau the retained volume is at most L/K (in particular,
with L proportional to log(2+K), the required logarithmic
inverse power). The window gains multiply for independent
shared-ray tuples. This bound is tailored to the growing-cut
tubes. It does not verify the sharper comparable-three-spin
window estimate needed away from the cut tubes and does not
show that the discarded-ray projector norm is small.

GrowingCutMagneticWindow.lean identifies the physical spin action
of axial rotations on each magnetic component, with charge 2m-n
for component m of doubled spin n. On tensor states in the
invariant projector image the total charge vanishes exactly.
For any selected set of legs the partial charge is therefore
confined to the band of width given by the sum of the omitted
doubled spins. In particular, the three internal legs at a shared
tetrahedron leave only the fixed boundary spin as band width.
The squared norm of the physical projected coherent tensor is
bounded by the exact finite product-binomial weight inside that
band, in any compactly rotated axis.

GrowingCutMagneticConcentration.lean uses mathlib's Hoeffding
lemma on a two-point probability measure. An exact binomial
generating function and finite product factorization give the
Chernoff bound for the selected magnetic legs. The unit Bloch
direction opposite the closure residual is realized by a
physical spinor and a compact rotation. The mean selected
charge in that frame is the norm R of the weighted Bloch
residual. With omitted doubled-spin bandwidth B and total
selected doubled spin N > 0, for R > B the **squared** norm of
the physical projected coherent tensor is at most
exp(-(R - B)^2 / (2N)). This estimate is independent of the
number and sizes of the omitted labels except through B.
In a growing cut tube, the three internal legs can be selected
together, leaving just the fixed old spin in B. The estimate
is for the projector at fixed coherent rays.

GrowingCutDaughterRejection.lean verifies the corresponding
bound for the actual coherent daughter amplitude at fixed
rays. The four doubled labels and outward spinors at the
offending incidence do not depend on the Haar variables. The
proof splits Haar measure into the physical boost coordinates
and compact rotations, singles out the offending compact
coordinate with mathlib's finite product equivalence, and
uses Fubini to average that complex factor before taking its
norm. The other rotations integrate against probability Haar
and the full radial envelope is integrable over the boosts.
For any chosen unfixed incidence with R > B and N > 0, the
modulus of the daughter amplitude is at most the
spin-independent radial constant times
sqrt(exp(-(R - B)^2 / (2N))). This is at fixed coherent rays.
GrowingCutGluing.lean gives a finite indexing of the five
physical daughters, their shared tetrahedra and all the
independent ray arguments. The old tetrahedron is the fixed
node in every daughter. An apex triangle has one global
label, indexed by its three omitted vertices. The two
daughters incident to a shared tetrahedron access the same
ray address, using dual orientations. The outward spinor
seen by the compact projector agrees with the wired
moving-node spinor for either wedge orientation.

The product of the five physical daughter amplitudes is
measurable and integrable on the shared-ray probability
space. A rejection bound at any one incidence bounds this
product, with a fixed radial bound on the other daughters.
The partition theorem gives the two contributions to the
coherent-integral coefficient with one resolution dimension
per shared leg and one face weight per apex triangle.
GrowingCutFaceWeights.lean groups these factors by the actual
physical labels. There is one shared ray per old triangle
and three per apex triangle. The latter count follows from
a bijection with the vertices in the omitted triple, so it
does not use native computation. The net explicit dimension
factor is the fixed old-triangle product times the fourth
power of each internal dimension. Taking the complement of
the omitted triple gives exactly the old-edge indexing used
in the cut and shell counts. Still to verify are equality
with the original invariant-space contraction and the
application of the cut-specific bounds to this partition. The simple two-large-spin cap does not by itself recover the
paper's refined spectator-dependent volume at all ten shared
tetrahedra.

GrowingCutRayBandVolume.lean verifies the geometric step of
the refined bound for positive smaller spin. The exact
uniform pole law controls every overlap interval. The
squared norm of the two smaller weighted Bloch vectors is
affine in this overlap. Clipping the norm interval at zero
and at the sum of those two spins gives a deficit interval
bound of width divided by the smaller spin. At fixed smaller
rays, the largest ray satisfies a conditional antipodal cap
bound, using surjectivity of the projective Bloch map. Fubini
multiplies the two estimates. In particular, if a is the
largest spin, c ≥ 1 the smallest, τ ≤ a/2, τ² ≤ a L, and the
deficit band has width at most L sqrt(1+c), the retained
volume is at most 2 L² / ((1+a) sqrt(1+c)).

GrowingCutRareMagnetic.lean verifies second-axis rejection
for the actual four-leg invariant projector. Mathlib's
exponential Taylor bound gives a centered coin moment bound
in the smaller of the two outcome probabilities. Finite
binomial and tensor-product factorization and a signed
Chernoff tilt give a squared projector norm of at most
exp(-L) once the magnetic gap is at least
4(sqrt(M L) + L), where M bounds the total rare-excitation
mean. For the axis of the sum of the two smaller weighted
rays, the reverse triangle inequality gives their total
rare-excitation mean at most c. The first closure ball adds
at most τ²/(2a) from the largest spin. The actual deficit
rejection threshold is therefore
B + τ²/a + 4(sqrt((c + τ²/(2a)) L) + L) for the absolute
difference |a-r|. This is the spectator-dependent width
needed for the growing tubes, not the stronger slack-dependent
localization used elsewhere. GrowingCutRetainedWindow.lean combines both magnetic
rejection estimates with the geometric bound. It defines a
measurable retained set for largest, middle, and smallest
doubled spins a ≥ b ≥ c. Its rejected complement has
squared projector norm at most exp(-L), uniformly in the
old ray. For L ≥ 1 and old doubled spin bounded by B, its
volume is at most
800 (2 B² + 12)² L² / ((1+a) sqrt(1+c)).
This includes c = 0 (closure cap only) and small a
(probability bound), even when all internal labels vanish.
GrowingCutSharedWindows.lean pulls those windows back to the
actual glued ray space. It chooses the smaller daughter index
as the canonical incidence of each shared tetrahedron and
verifies that the physical compact projector sees that ray
address. It sorts the three internal labels and keeps the old
label last. GrowingCutProjectorReindex.lean proves the
projector norm is unchanged by that spin-dependent leg
permutation. The shared ray addresses are in bijection with
tetrahedron and leg pairs, and reshaping their product
probability measure proves exact multiplication of all ten
retained volumes. The complement can fail at any incidence;
the projector estimate then survives all four Lorentz
integrations of that daughter and bounds the whole product.

GrowingCutCycleAssembly.lean applies the full triangle and
square Haar bounds to the retained term. The local partition
of the four apex nodes is sorted, and its complementary
cycles are routed to the physical daughter bounds using the
actual node permutations. It verifies the crossing spins
match the global old-edge labels and the EPRL phases. The
cycle powers add to three times the crossing-face count s,
using kernel-checked finite decisions rather than compiled
decisions. The resulting coherent coefficient bound has
the K^(-3s) Haar factor times the product of ten local volume
weights, plus a separately suppressed discarded term. GrowingCutFaceVolume.lean converts the ten ray-volume factors
into an inverse square root per internal leg, using the
ordering of the largest and middle spins. Each internal face
has three occurrences, so the exact fourth-power dimension
weight is reduced to the five-halves power in the retained
term. The theorem also verifies the twentieth power of the
local window scale and keeps the full fourth-power weight
only in the exponentially suppressed error.

GrowingCutAdmissibility.lean verifies exact vanishing of the
wired coherent coefficient if one spin on any shared
tetrahedron exceeds the sum of its other three spins.
Rotate the oversized coherent leg to the pole. In the exact
product-binomial law it then has deterministic magnetic charge
of magnitude equal to its doubled spin, so the permitted
invariant band has zero mass. The compact cancellation and
full daughter integrations carry that zero to the coefficient.
The count needs only these inequalities, not the additional
parity constraints.

GrowingCutOldLabels.lean transports the physical support
inequalities to triangle inequalities with the additive
old-spin allowance B in the old-edge labels. When
within-cluster spins are at most w, any two crossing labels
differ by at most 2(w+B). If the shell maximum is at least K
and 4(w+B) ≤ K, all crossing labels are at least K/2.
The finite admissible shell injects into one reference label
and nine offsets or within-class labels. Its count is at
most (2K)(4(w+B)+1)^9. The module verifies the finite shell
sum bound from this count, the physical daughter estimate,
and the separated crossing and within-class dimension
powers. It also checks that the fifteen cut representatives
consist of five 4+1 and ten 3+2 cuts, using kernel decisions.

GrowingCutDyadic.lean takes K = 2^m and widens the shell to
the integer floor of C(1+2K)^η. Eventually 4(w+B) ≤ K.
With the ray-rejection parameter L = 120(1+m), the rejected
shell mass has a summable K^(-10) majorant. The retained mass
is bounded by a constant times (1+m)^20 K^e, where
e = -1+24η for a 4+1 cut and e = -2+19η for a 3+2 cut.
Mathlib's polynomial-geometric summability gives convergence
at the strict thresholds.

GrowingCutTubeConvergence.lean embeds each positive,
admissible assignment in the physical max-dependent tube
into its widened dyadic shell. Inadmissible assignments have
zero coefficient and the all-zero assignment adds only one
term. It proves absolute summability for the coherent
coefficient over the exact tube and over the union of all
fifteen cut representatives, with separate width constants
and exponents if desired.

GrowingCutMagneticWedge.lean reconstructs the measurable
physical wedge matrix from the one-leg coherent identities,
proves its compact-frame covariance, and transfers the same
radial bound to its individual magnetic entries. Both
outward slots have an explicit bilinear coefficient with
the magnetic index reversal and duality sign on the
upper endpoint.

GrowingCutMagneticDaughter.lean proves absolute
integrability of every magnetic daughter coefficient and
expands the five-daughter coherent integral as a finite
sum of products of these coefficients. It also verifies
that one shared ray in opposite orientations integrates
to exactly the signed magnetic pairing, with one dimension
factor.

GrowingCutMagneticGluing.lean verifies the bijection from
the one hundred physical wedge endpoints to twenty fixed
boundary endpoints and the two incidences of each of forty
shared ray addresses. It verifies the spin label and
orientation on this bijection, including the dependent
magnetic-index transports. Fubini then resolves all
independent ray integrals. The resulting finite contraction
contains the signed magnetic pairing at each shared leg
and exactly one linear dimension weight per internal face.
The coherent-to-magnetic equality transports the fifteen-tube
convergence theorem to these explicitly contracted tables.

GrowingCutOutwardCovariance.lean proves compact-frame covariance in the
two-outward-leg magnetic convention and right-compact invariance of the
fourfold Lorentz measure. It proves that the daughter table is unchanged
by averaging the tensor action of the four independent compact node
rotations. This uses mathlib's Haar invariance, product measures, compact
integrability, and finite-product sum and integral identities.

GrowingCutIncidenceProjectors.lean groups the outward magnetic indices
by tetrahedron and factors the joint average into the four actual
physical Haar projectors and the identity action on the fixed boundary
tetrahedron. Projector insertion leaves the coefficient unchanged, so
absolute convergence also holds for the projected contraction. This
version still computes the signed pairing in full magnetic coordinates
with the projectors inserted. A change to explicit invariant-subspace
coordinates is a separate formulation of the same contraction. Neither fixed-relative-width cut
neighborhoods nor the unrestricted ten-spin domain is
covered by the growing-tube theorem.

## End-to-end theorem scope and reuse

The pinned Lean build checks the theorem
`boundaryTensor_allGrowingTubes_summable`. Its transitive axiom audit
reports only `propext`, `Classical.choice` and `Quot.sound`. In particular, the
tube theorem does not use the native decisions in the full-width audit.

The theorem uses the normalized projective wedge with the minimal
spin label and phase parameter rho = gamma n/2, for fixed real gamma.
It fixes the exterior spins and an arbitrary boundary tensor in the
resulting finite tensor product. It uses the Lorentz Haar measure
after fixing one node per daughter,
and assigns one linear dimension factor per summed internal face.
The signed magnetic pairing and compact invariant projectors are
part of its coefficient. No regional majorant is a theorem input.
GrowingCutBoundaryStates.lean proves that the physical Haar
projectors are orthogonal and their fixed vectors are exactly the
rotation-invariant tensors. It proves that the coherent tensors
span the boundary space by the tensor resolution of identity and
uses linearity to extend the summability result. The contraction
projects the boundary node in each daughter as well. Rotating that
node is absorbed by simultaneous left translation of the four
Haar variables, which leaves the gauge-fixed daughter unchanged.
Thus the theorem includes any fixed collection of boundary
intertwiners, and any fixed linear combination of their products.

The physical wedge, Haar measure, exact contraction, radial
integrability, and shared-ray projector and rejection estimates
do not depend on choosing a width exponent. Those constructions can
be reused in the unrestricted problem. The complete triangle and
square estimates and the closing shell argument use the comparable
crossing-label hierarchy. Outside that hierarchy, these results do
not supply a uniform summable majorant. Full-width and non-cut
regions require their own estimates and coverage argument.
