import BoostGeometry
import CutFullWidth
import CutSignedTable
import RealTransfer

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
