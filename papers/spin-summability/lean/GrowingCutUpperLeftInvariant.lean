import GrowingCutUpperTransport
import GrowingCutLorentzGenerators

/-! Invariance of the explicit Lorentz measure under the full matrix group. -/
namespace SpinSummability.GrowingCut

open MeasureTheory
open scoped ENNReal

private theorem upperBaseAction_one :
    upperBaseAction (1 : LorentzSpin) = id := by
  funext p
  unfold upperBaseAction
  rw [one_mul]
  have h := upperPoint_frame_mul_rotation p.1 p.2 1
  simpa using h

private theorem upperBaseAction_comp (g h : LorentzSpin) :
    upperBaseAction (g*h) = upperBaseAction g ∘ upperBaseAction h :=
  funext (upperBaseAction_mul g h)

private def upperBaseInvariantSubgroup : Subgroup LorentzSpin where
  carrier := {g | Measure.map (upperBaseAction g) upperCandidateVolume = upperCandidateVolume}
  one_mem' := by
    change Measure.map (upperBaseAction 1) upperCandidateVolume = _
    rw [upperBaseAction_one,Measure.map_id]
  mul_mem' := by
    intro g h hg hh
    change Measure.map (upperBaseAction g) upperCandidateVolume = upperCandidateVolume at hg
    change Measure.map (upperBaseAction h) upperCandidateVolume = upperCandidateVolume at hh
    change Measure.map (upperBaseAction (g*h)) upperCandidateVolume = _
    rw [upperBaseAction_comp,← Measure.map_map (upperBaseAction_measurable g)
      (upperBaseAction_measurable h),hh,hg]
  inv_mem' := by
    intro g hg
    change Measure.map (upperBaseAction g) upperCandidateVolume = upperCandidateVolume at hg
    change Measure.map (upperBaseAction g⁻¹) upperCandidateVolume = _
    have h := congrArg (Measure.map (upperBaseAction g⁻¹)) hg
    rw [Measure.map_map (upperBaseAction_measurable _) (upperBaseAction_measurable _),
      ← upperBaseAction_comp,inv_mul_cancel,upperBaseAction_one,Measure.map_id] at h
    exact h.symm

theorem upperCandidate_base_invariant (g : LorentzSpin) :
    Measure.map (upperBaseAction g) upperCandidateVolume = upperCandidateVolume := by
  change g ∈ upperBaseInvariantSubgroup
  exact lorentz_mem_of_translations_weyl upperBaseInvariantSubgroup
    (fun z => upperCandidate_base_frame_invariant z ⟨1,zero_lt_one⟩)
    upperCandidate_base_weyl_invariant g

/-- The candidate measure is invariant under every left translation on
the actual determinant-one complex matrix group. -/
instance upperCandidateGroup_isMulLeftInvariant (κ : Measure SpinRotation)
    [IsFiniteMeasure κ] [Measure.IsMulLeftInvariant κ] :
    Measure.IsMulLeftInvariant (upperCandidateGroup κ) where
  map_mul_left_eq_self g := upperCandidateGroup_left_of_base κ g (upperCandidate_base_invariant g)

theorem coherentDaughter_upper_leftInvariant_uniform (κ : Measure SpinRotation)
    [IsFiniteMeasure κ] [Measure.IsMulLeftInvariant κ] (data : DaughterData)
    {a : ℝ} (ha : 4/5 < a) (ha' : a < 1) :
    Integrable (coherentDaughterIntegrand data)
      (Measure.pi fun _ : Fin 4 => upperCandidateGroup κ) ∧
      ‖coherentDaughterAmplitude (upperCandidateGroup κ) data‖ ≤ physicalWedgeRadialConstant a^10 *
        (∫ g, Real.exp (-(5*a/2) * lorentzRapidity g) ∂upperCandidateGroup κ)^4 :=
  coherentDaughter_upperCandidate_uniform κ data ha ha'

private theorem upperCoordinateVolume_nonzero : upperCoordinateVolume ≠ 0 := by
  have ht : Measure.map (fun t : UpperHeight => t.val) upperHeightVolume =
      (volume : Measure ℝ).restrict (Set.Ioi 0) :=
    map_comap_subtype_coe (measurableSet_Ioi (a := (0 : ℝ))) volume
  have hheight : upperHeightVolume ≠ 0 := by
    intro h
    rw [h,Measure.map_zero] at ht
    have hg := congrArg (fun μ : Measure ℝ => μ Set.univ) ht
    simp [Real.volume_Ioi] at hg
  rw [← Measure.measure_univ_ne_zero]
  unfold upperCoordinateVolume
  rw [← Set.univ_prod_univ, Measure.prod_prod]
  exact mul_ne_zero (Measure.measure_univ_ne_zero.mpr (NeZero.ne volume))
    (Measure.measure_univ_ne_zero.mpr hheight)

theorem upperCandidateVolume_nonzero : upperCandidateVolume ≠ 0 := by
  have hval : Measurable (fun p : UpperPoint => p.2.val) :=
    measurable_subtype_coe.comp measurable_snd
  have hm : Measurable upperVolumeDensity := (hval.inv.pow_const 3).ennreal_ofReal
  intro h
  have he := (withDensity_eq_zero_iff hm.aemeasurable).mp h
  have hf : ∀ᵐ p : UpperPoint ∂upperCoordinateVolume, False := he.mono fun p hp => by
    have hp' : 0 < upperVolumeDensity p := by
      unfold upperVolumeDensity
      exact ENNReal.ofReal_pos.mpr (pow_pos (inv_pos.mpr p.2.prop) _)
    exact hp'.ne' hp
  exact upperCoordinateVolume_nonzero (by simpa using hf)

theorem upperCandidateGroup_nonzero (κ : Measure SpinRotation) [IsFiniteMeasure κ]
    (hκ : κ ≠ 0) : upperCandidateGroup κ ≠ 0 := by
  unfold upperCandidateGroup
  apply (Measure.map_ne_zero_iff upperDecomp.symm.measurable.aemeasurable).mpr
  rw [← Measure.measure_univ_ne_zero,← Set.univ_prod_univ,Measure.prod_prod]
  exact mul_ne_zero (Measure.measure_univ_ne_zero.mpr upperCandidateVolume_nonzero)
    (Measure.measure_univ_ne_zero.mpr hκ)

end SpinSummability.GrowingCut
