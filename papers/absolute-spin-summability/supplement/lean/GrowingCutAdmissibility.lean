import GrowingCutSharedWindows

/-! Exact support of the physical coefficient in the local spin
inequalities needed for the tube count. No asymptotic localization
is needed to remove the inadmissible labels. -/
namespace SpinSummability.GrowingCut
open MeasureTheory
open scoped Matrix

theorem physicalProjectedKet_norm_eq_zero_of_oversized
    {ι : Type*} [Fintype ι] [DecidableEq ι] (n : ι → ℕ) (z : ι → Spinor)
    (hz : ∀ i, spinorSize (z i) = 1) (j : ι)
    (h : (∑ i ∈ Finset.univ.erase j, n i) < n j) :
    magneticTensorNorm n (physicalProjectedKet n z) = 0 := by
  let k := spinRotationTranspose (coherentPoleFrame (z j) (hz j))
  have hk : spinRotate k ((0,1) : Spinor) = z j := coherentPoleFrame_transpose _ _
  have hg : spinRotate k⁻¹ (z j) = ((0,1) : Spinor) := by
    rw [← hk]
    simpa only [inv_inv] using magneticSpinRotate_inv k⁻¹ ((0,1) : Spinor)
  have hp : ‖(spinRotate k⁻¹ (z j)).1‖^2 = 0 := by simp [hg]
  have hs := physicalInvariantProjector_coherent_binomial_band n z hz k⁻¹ {j}
  let W := Finset.univ.filter (fun a : CoherentMagneticTuple n =>
    |∑ i ∈ ({j} : Finset ι), magneticCharge (n i) (a i)| ≤
      ∑ i ∈ Finset.univ \ ({j} : Finset ι), (n i : ℝ))
  have hzero :
      (∑ a ∈ W, ∏ i, poleMass (n i) (a i) (‖(spinRotate k⁻¹ (z i)).1‖^2)) = 0 := by
    apply Finset.sum_eq_zero
    intro a ha
    have hb := (Finset.mem_filter.mp ha).2
    rw [Finset.sum_singleton, Finset.sdiff_singleton_eq_erase] at hb
    have hj : (a j).val ≠ 0 := by
      intro he
      have hc : magneticCharge (n j) (a j) = -(n j : ℝ) := by
        unfold magneticCharge
        simp [he]
      rw [hc, abs_neg, abs_of_nonneg (Nat.cast_nonneg _)] at hb
      have hh : (∑ i ∈ Finset.univ.erase j, (n i : ℝ)) < (n j : ℝ) := by exact_mod_cast h
      exact (not_lt_of_ge hb) hh
    refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
    rw [hp]
    simp [poleMass, zero_pow hj]
  change (magneticTensorNorm n (physicalProjectedKet n z))^2 ≤
    (∑ a ∈ W, ∏ i, poleMass (n i) (a i) (‖(spinRotate k⁻¹ (z i)).1‖^2)) at hs
  rw [hzero] at hs
  have hn : 0 ≤ magneticTensorNorm n (physicalProjectedKet n z) := Real.sqrt_nonneg _
  nlinarith

/-- These local inequalities are necessary for a nonzero coefficient.
Parity is not needed for this upper-count restriction. -/
def refinementSpinAdmissible (b : RefinementData) : Prop :=
  ∀ (t : SharedTetrahedron) (j : Fin 4),
    refinementRaySpin b (canonicalAddress t j) ≤
      ∑ i ∈ Finset.univ.erase j, refinementRaySpin b (canonicalAddress t i)

theorem coherentRefinementCoefficient_eq_zero_of_not_admissible (b : RefinementData)
    (h : ¬ refinementSpinAdmissible b) : coherentRefinementCoefficient b = 0 := by
  classical
  obtain ⟨t,j,hj⟩ : ∃ t : SharedTetrahedron, ∃ j : Fin 4,
      (∑ i ∈ Finset.univ.erase j, refinementRaySpin b (canonicalAddress t i)) <
        refinementRaySpin b (canonicalAddress t j) := by
    simpa only [refinementSpinAdmissible, not_forall, not_le] using h
  have hzero (z : SharedRays) : refinementRayIntegrand b z = 0 := by
    let d := t.val.1
    let p := canonicalIncidence t
    let data := refinementDaughter b d z
    have hn : daughterIncidenceSpin data p = fun i => refinementRaySpin b (canonicalAddress t i) :=
      funext (canonicalAddress_spin b t z)
    have hp : daughterIncidenceProjectedNorm data p = 0 := by
      change magneticTensorNorm _ (physicalProjectedKet (daughterIncidenceSpin data p)
        (daughterIncidenceRay data p)) = _
      exact physicalProjectedKet_norm_eq_zero_of_oversized _ _ (daughterIncidenceRay_unit data p) j
        (by rwa [hn])
    have ha := coherentDaughterAmplitude_projected_le data p (a := (9/10 : ℝ))
      (by norm_num) (by norm_num) hp.le
    have hA : coherentDaughterAmplitude lorentzChartHaar data = 0 := by
      apply norm_le_zero_iff.mp
      simpa using ha
    unfold refinementRayIntegrand
    exact Finset.prod_eq_zero (Finset.mem_univ d) hA
  unfold coherentRefinementCoefficient
  simp [hzero]

end SpinSummability.GrowingCut
