import GrowingCutOutwardCovariance
import GrowingCutMagneticGluing

/-! Resolve the joint rotation average into the four physical incidence projectors. -/
namespace SpinSummability.GrowingCut
open MeasureTheory
open scoped Matrix BigOperators

abbrev IncidenceEnd (i : Fin 5) := {j : Fin 5 // i ≠ j}

def incidenceEndEquiv : OrientedDaughterEnd ≃ Sigma IncidenceEnd where
  toFun e := ⟨e.val.1, ⟨e.val.2, e.property⟩⟩
  invFun e := ⟨(e.1, e.2.val), e.2.property⟩
  left_inv := by rintro ⟨⟨i,j⟩,h⟩; rfl
  right_inv := by rintro ⟨i,j⟩; rfl

noncomputable def incidenceWedge (i : Fin 5) (j : IncidenceEnd i) :
    DaughterWedge × Bool :=
  wedgeEndEquiv.symm (incidenceEndEquiv.symm ⟨i,j⟩)

noncomputable def incidenceMagneticSpins (n : DaughterSlot → ℕ) (i : Fin 5)
    (j : IncidenceEnd i) : ℕ := n (incidenceWedge i j).1.val

noncomputable def incidenceMagneticTuple (n : DaughterSlot → ℕ) (i : Fin 5)
    (r : DaughterMagneticIndex n) : CoherentMagneticTuple (incidenceMagneticSpins n i) :=
  fun j => let e := incidenceWedge i j
           if e.2 then (r e.1).1 else (r e.1).2

noncomputable def incidenceRotationEntry (n : DaughterSlot → ℕ) (i : Fin 5)
    (r v : DaughterMagneticIndex n) (g : SpinRotation) : ℂ :=
  compactTensorAction (incidenceMagneticSpins n i) (fun _ => physicalSpinAction _) g
    (incidenceMagneticTuple n i r) (incidenceMagneticTuple n i v)

theorem compactAllDaughterChange_incidence (n : DaughterSlot → ℕ) (k : Fin 5 → SpinRotation)
    (r v : DaughterMagneticIndex n) :
    compactAllDaughterChange n k r v = ∏ i : Fin 5, incidenceRotationEntry n i r v (spinRotationDual (k i)) := by
  classical
  let E := wedgeEndEquiv.trans incidenceEndEquiv
  let G (e : Sigma IncidenceEnd) :=
    physicalSpinAction (incidenceMagneticSpins n e.1 e.2)
      (spinRotationDual (k e.1))
      (incidenceMagneticTuple n e.1 r e.2) (incidenceMagneticTuple n e.1 v e.2)
  have hprod : compactAllDaughterChange n k r v = ∏ e, G (E e) := by
    unfold compactAllDaughterChange
    rw [Fintype.prod_prod_type]
    apply Finset.prod_congr rfl
    intro e _
    let B (i : Fin 5) (a : DaughterWedge × Bool) : ℂ :=
      physicalSpinAction (n a.1.val) (spinRotationDual (k i))
        (if a.2 then (r a.1).1 else (r a.1).2) (if a.2 then (v a.1).1 else (v a.1).2)
    have h (b : Bool) : G (E (e,b)) = B (E (e,b)).1 (e,b) := by
      change B (E (e,b)).1 (E.symm (E (e,b))) = _
      rw [E.symm_apply_apply]
    have hx : (E (e,true)).1 = e.val.1 := rfl
    have hy : (E (e,false)).1 = e.val.2 := rfl
    rw [Fintype.prod_bool, h true, h false, hx, hy]
    simp [B]
  rw [hprod, Equiv.prod_comp, Fintype.prod_sigma]
  rfl

theorem compactDaughterChange_incidence (n : DaughterSlot → ℕ) (k : DaughterRotation)
    (r v : DaughterMagneticIndex n) :
    compactDaughterChange n k r v = incidenceRotationEntry n 0 r v 1 *
      ∏ i : Fin 4, incidenceRotationEntry n i.succ r v (spinRotationDual (k i)) := by
  unfold compactDaughterChange
  rw [compactAllDaughterChange_incidence, Fin.prod_univ_succ]
  have h1 : spinRotationDual 1 = 1 := map_one spinRotationDualHom
  simp only [daughterCompactPosition, Fin.cases_zero, Fin.cases_succ, h1]

theorem averagedDaughterProjector_incidence (n : DaughterSlot → ℕ)
    (r v : DaughterMagneticIndex n) :
    averagedDaughterProjector n r v = incidenceRotationEntry n 0 r v 1 *
      ∏ i : Fin 4, physicalInvariantProjector (incidenceMagneticSpins n i.succ)
        (incidenceMagneticTuple n i.succ r) (incidenceMagneticTuple n i.succ v) := by
  unfold averagedDaughterProjector
  simp_rw [compactDaughterChange_incidence, integral_const_mul]
  unfold daughterRotationVolume
  rw [integral_fintype_prod_eq_prod (fun i : Fin 4 =>
    fun g => incidenceRotationEntry n i.succ r v (spinRotationDual g))]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  let F := incidenceRotationEntry n i.succ r v
  have hcont : Continuous F :=
    compactTensorAction_continuous _ _ (fun j => physicalSpinAction_continuous _) _ _
  change (∫ k, F (spinRotationDual k) ∂spinRotationHaar) = ∫ k, F k ∂spinRotationHaar
  rw [← integral_map spinRotationDual_measurable.aemeasurable
    hcont.measurable.aestronglyMeasurable, spinRotationDual_haar]

noncomputable def projectedMagneticDaughter (n : DaughterSlot → ℕ) (ρ : DaughterSlot → ℝ)
    (v : DaughterMagneticIndex n) : ℂ :=
  ∑ r : DaughterMagneticIndex n, magneticDaughterAmplitude n ρ r *
    (incidenceRotationEntry n 0 r v 1 *
      ∏ i : Fin 4, physicalInvariantProjector (incidenceMagneticSpins n i.succ)
        (incidenceMagneticTuple n i.succ r) (incidenceMagneticTuple n i.succ v))

theorem magneticDaughterAmplitude_eq_projected (n : DaughterSlot → ℕ) (ρ : DaughterSlot → ℝ)
    (v : DaughterMagneticIndex n) :
    magneticDaughterAmplitude n ρ v = projectedMagneticDaughter n ρ v := by
  unfold projectedMagneticDaughter
  simpa only [averagedDaughterProjector_incidence] using magneticDaughterAmplitude_average n ρ v

/-- Contract the physical tables after inserting the compact invariant
projectors at both daughter incidences of each shared tetrahedron. -/
noncomputable def projectedRefinementContraction (b : RefinementData) : ℂ :=
  apexLinearDimension b * ∑ v : RefinementMagneticIndex b,
    (∏ d : OldVertex, projectedMagneticDaughter (refinementSlotSpin b d)
      (fun e => b.gamma * (refinementSlotSpin b d e : ℝ) / 2) (v d)) *
        (magneticBoundaryProduct b v * ∏ t, signedSharedPair b v t)

theorem magneticRefinementContraction_eq_projected (b : RefinementData) :
    magneticRefinementContraction b = projectedRefinementContraction b := by
  simp only [magneticRefinementContraction, projectedRefinementContraction,
    magneticRefinementDaughterProduct, magneticDaughterAmplitude_eq_projected]

theorem projectedRefinement_allGrowingTubes_summable (b : RefinementData) (U η : Cut → ℝ)
    (hU : ∀ c ∈ cutRepresentatives, 0 ≤ U c)
    (hη : ∀ c ∈ cutRepresentatives, 0 ≤ η c)
    (hwidth : ∀ c ∈ cutRepresentatives,
      ((crossingEdges c).card = 4 → η c < 1/24) ∧
      ((crossingEdges c).card = 6 → η c < 2/19)) :
    Summable (({v | ∃ c ∈ cutRepresentatives, v ∈ growingCutTube c (U c) (η c)} :
      Set (SharedTetrahedron → ℕ)).indicator
        (fun v => ‖projectedRefinementContraction (refinementWithOldLabels b v)‖)) := by
  simpa only [magneticRefinementContraction_eq_projected] using
    magneticRefinement_allGrowingTubes_summable b U η hU hη hwidth

noncomputable def incidenceProjectorEntry (n : DaughterSlot → ℕ) (i : Fin 5)
    (r v : DaughterMagneticIndex n) : ℂ :=
  physicalInvariantProjector (incidenceMagneticSpins n i)
    (incidenceMagneticTuple n i r) (incidenceMagneticTuple n i v)

theorem incidenceRotationEntry_continuous (n : DaughterSlot → ℕ) (i : Fin 5)
    (r v : DaughterMagneticIndex n) :
    Continuous (incidenceRotationEntry n i r v) :=
  compactTensorAction_continuous _ _ (fun _ => physicalSpinAction_continuous _) _ _

theorem incidenceRotationEntry_dual_integral (n : DaughterSlot → ℕ) (i : Fin 5)
    (r v : DaughterMagneticIndex n) :
    (∫ k, incidenceRotationEntry n i r v (spinRotationDual k) ∂spinRotationHaar) =
      incidenceProjectorEntry n i r v := by
  rw [← integral_map spinRotationDual_measurable.aemeasurable
    (incidenceRotationEntry_continuous n i r v).measurable.aestronglyMeasurable,
    spinRotationDual_haar]
  rfl

noncomputable def allProjectedMagneticDaughter (n : DaughterSlot → ℕ) (ρ : DaughterSlot → ℝ)
    (v : DaughterMagneticIndex n) : ℂ :=
  ∑ r : DaughterMagneticIndex n, magneticDaughterAmplitude n ρ r *
    ∏ i : Fin 5, incidenceProjectorEntry n i r v

set_option maxHeartbeats 1000000 in
/-- The fixed gauge node is projected as well. Its right rotation
is absorbed by simultaneous left translation in the four Haar variables. -/
theorem magneticDaughterAmplitude_eq_allProjected (n : DaughterSlot → ℕ) (ρ : DaughterSlot → ℝ)
    (v : DaughterMagneticIndex n) :
    magneticDaughterAmplitude n ρ v = allProjectedMagneticDaughter n ρ v := by
  let μ : Measure (Fin 5 → SpinRotation) := Measure.pi fun _ => spinRotationHaar
  haveI : IsProbabilityMeasure μ := by unfold μ; infer_instance
  have hM : MeasurePreserving spinRotationDual spinRotationHaar spinRotationHaar :=
    ⟨spinRotationDual_measurable, spinRotationDual_haar⟩
  let F (r : DaughterMagneticIndex n) (i : Fin 5) (g : SpinRotation) :=
    incidenceRotationEntry n i r v (spinRotationDual g)
  have hi (r : DaughterMagneticIndex n) (i : Fin 5) : Integrable (F r i) spinRotationHaar := by
    have he : Integrable (incidenceRotationEntry n i r v) spinRotationHaar :=
      (incidenceRotationEntry_continuous n i r v).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have he' : Integrable (incidenceRotationEntry n i r v)
        (Measure.map spinRotationDual spinRotationHaar) := hM.map_eq.symm ▸ he
    exact (integrable_map_measure he'.aestronglyMeasurable
      spinRotationDual_measurable.aemeasurable).mp he'
  calc
    _ = ∫ _ : Fin 5 → SpinRotation, magneticDaughterAmplitude n ρ v ∂μ := by simp
    _ = ∫ k, ∑ r : DaughterMagneticIndex n, magneticDaughterAmplitude n ρ r *
          (∏ i, F r i (k i)) ∂μ := by
      apply integral_congr_ae
      exact ae_of_all _ (fun k => by
        simpa only [compactAllDaughterChange_incidence] using
          magneticDaughterAmplitude_allCompact n ρ k v)
    _ = _ := by
      unfold allProjectedMagneticDaughter
      rw [integral_finset_sum _ (fun r _ => (Integrable.fintype_prod (hi r)).const_mul _)]
      simp_rw [integral_const_mul]
      apply Finset.sum_congr rfl
      intro r _
      rw [integral_fintype_prod_eq_prod (F r)]
      simp_rw [F, incidenceRotationEntry_dual_integral]

end SpinSummability.GrowingCut
