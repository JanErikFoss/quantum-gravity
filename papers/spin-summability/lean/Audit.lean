import BoostGeometry
import CutFullWidth
import CutSignedTable
import RealTransfer
import GrowingCutGraph
import GrowingCutLong
import GrowingCutWedge
import GrowingCutBeta
import GrowingCutDaughter

/-! Run `lake env lean Audit.lean` after a build to see the transitive
axioms of the principal declarations, including the compiled checks. -/

#print axioms SpinSummability.repair_direction
#print axioms SpinSummability.isCompact_normalizedDirections
#print axioms SpinSummability.finite_cover_of_approaching_shells
#print axioms SpinSummability.summable_dyadic_spin_shells
#print axioms SpinSummability.quantitative_local_shell_tail
#print axioms SpinSummability.HasRadialBound.swap
#print axioms SpinSummability.joint_boost_on_polar_region_bound
#print axioms SpinSummability.joint_boost_on_polar_region

#print axioms SpinSummability.cut32_overlap
#print axioms SpinSummability.cut41_overlap
#print axioms SpinSummability.CutBudget.grid32_exact
#print axioms SpinSummability.CutBudget.grid41_exact
#print axioms SpinSummability.CutBudget.checkEveryGridPoint32Fast_eq
#print axioms SpinSummability.CutBudget.broadBudget32_real_bound
#print axioms SpinSummability.CutBudget.broadAtlas41_real_bound
#print axioms SpinSummability.CutBudget.card_selectedSignedWindows41
#print axioms SpinSummability.CutBudget.fullWidth32_exponent_or_narrow
#print axioms SpinSummability.CutBudget.fullWidth41_exponent_or_narrow
#print axioms FourPoint.realBudgetBound

#print axioms SpinSummability.GrowingCut.active_daughter_counts
#print axioms SpinSummability.GrowingCut.total_active_wedges
#print axioms SpinSummability.GrowingCut.cut_representative_card
#print axioms SpinSummability.GrowingCut.magneticPairing_le
#print axioms SpinSummability.GrowingCut.long_endpoint_average
#print axioms SpinSummability.GrowingCut.projective_diagonal_norm_le
#print axioms SpinSummability.GrowingCut.projectiveDensity_le_beta
#print axioms SpinSummability.GrowingCut.gaugeFixed_complete_integrable
#print axioms SpinSummability.GrowingCut.gaugeFixed_daughter_bound_of_rotation_factors
#print axioms SpinSummability.GrowingCut.middle_projective_integral_le
#print axioms SpinSummability.GrowingCut.middleProjectiveDiagonal_le

#print axioms SpinSummability.GrowingCut.betaFactor_le
#print axioms SpinSummability.GrowingCut.betaFactor_as_ratio
