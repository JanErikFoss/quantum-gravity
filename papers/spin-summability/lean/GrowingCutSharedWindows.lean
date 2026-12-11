import GrowingCutGluing
import GrowingCutRetainedWindow
import GrowingCutProjectorReindex
import Mathlib.Data.Fin.Tuple.Sort

/-! Each shared tetrahedron is read at the smaller of its two
daughter indices, so its canonical outgoing-orientation rays
can be used directly in the local projector bound. -/
namespace SpinSummability.GrowingCut
open MeasureTheory Set
open scoped Matrix ENNReal

noncomputable def canonicalIncidence (t : SharedTetrahedron) : Fin 4 :=
  (Fin.exists_succAbove_eq (ne_of_lt t.property).symm).choose

theorem canonicalIncidence_apex (t : SharedTetrahedron) :
    refinementApex t.val.1 (canonicalIncidence t) = t.val.2 :=
  (Fin.exists_succAbove_eq (ne_of_lt t.property).symm).choose_spec

theorem canonicalIncidence_tetrahedron (t : SharedTetrahedron) :
    sharedTetrahedron t.val.1 (refinementApex t.val.1 (canonicalIncidence t))
      (refinementApex_ne _ _).symm = t := by
  have he := canonicalIncidence_apex t
  apply Subtype.ext
  simp only [sharedTetrahedron, he, dif_pos t.property]

def incidenceOutwardAddress (d : OldVertex) (p : Fin 4) (q : Fin 5) : SharedRayAddress :=
  Fin.cases (refinementOldRay d p) (refinementLocalRay d p) q

noncomputable def canonicalAddress (t : SharedTetrahedron) (j : Fin 4) : SharedRayAddress :=
  incidenceOutwardAddress t.val.1 (canonicalIncidence t) (daughterIncidenceNeighbor (canonicalIncidence t) j)

private theorem refinementLocalRay_tetrahedron (d : OldVertex) (p q : Fin 4) :
    (refinementLocalRay d p q).val.1 =
      sharedTetrahedron d (refinementApex d p) (refinementApex_ne _ _).symm := by
  unfold refinementLocalRay
  dsimp only
  split <;> rfl

theorem canonicalAddress_tetrahedron (t : SharedTetrahedron) (j : Fin 4) :
    (canonicalAddress t j).val.1 = t := by
  unfold canonicalAddress incidenceOutwardAddress
  generalize daughterIncidenceNeighbor (canonicalIncidence t) j = q
  refine Fin.cases ?_ (fun k => ?_) q
  · exact canonicalIncidence_tetrahedron t
  · exact (refinementLocalRay_tetrahedron _ _ _).trans (canonicalIncidence_tetrahedron t)

theorem canonicalAddress_outward (b : RefinementData) (t : SharedTetrahedron) (z : SharedRays)
    (j : Fin 4) :
    daughterIncidenceRay (refinementDaughter b t.val.1 z) (canonicalIncidence t) j =
      spinRayUnitSection (z (canonicalAddress t j)) := by
  rw [refinementDaughter_incidence_ray]
  have he : refinementOutward b t.val.1 z
      ((canonicalIncidence t).succ, daughterIncidenceNeighbor (canonicalIncidence t) j) =
      orientedRefinementRay t.val.1 z (canonicalAddress t j) := by
    unfold canonicalAddress incidenceOutwardAddress
    generalize daughterIncidenceNeighbor (canonicalIncidence t) j = q
    refine Fin.cases ?_ (fun k => ?_) q <;> rfl
  rw [he]
  unfold orientedRefinementRay
  simp only [canonicalAddress_tetrahedron, if_true]

theorem canonicalAddress_spin (b : RefinementData) (t : SharedTetrahedron) (z : SharedRays)
    (j : Fin 4) :
    daughterIncidenceSpin (refinementDaughter b t.val.1 z) (canonicalIncidence t) j =
      refinementRaySpin b (canonicalAddress t j) := by
  let d := t.val.1
  let p := canonicalIncidence t
  let q := daughterIncidenceNeighbor p j
  change refinementSlotSpin b d (daughterIncidenceSlot p j) =
    refinementRaySpin b (incidenceOutwardAddress d p q)
  by_cases h : p.succ < q
  · rw [show daughterIncidenceSlot p j = (p.succ,q) from if_pos h]
    refine Fin.cases ?_ (fun k => ?_) q <;> rfl
  · rw [show daughterIncidenceSlot p j = (q,p.succ) from if_neg h]
    refine Fin.cases ?_ (fun k => ?_) q
    · rfl
    · exact refinementLocalRay_spin_symm b d k p

private theorem canonicalAddress_option (t : SharedTetrahedron) (j : Fin 4) :
    (canonicalAddress t j).val.2 =
      Fin.cases none (fun i => some (refinementApex t.val.1 i))
        (daughterIncidenceNeighbor (canonicalIncidence t) j) := by
  let p := canonicalIncidence t
  have hn := Fin.succAbove_ne p.succ j
  unfold daughterIncidenceNeighbor at hn ⊢
  change (incidenceOutwardAddress t.val.1 p (p.succ.succAbove j)).val.2 = _
  generalize p.succ.succAbove j = q at hn ⊢
  refine Fin.cases ?_ (fun i hi => ?_) q hn
  · intro _
    rfl
  · have h : i ≠ p := fun he => hi (congrArg Fin.succ he)
    change (refinementLocalRay t.val.1 p i).val.2 = some (refinementApex t.val.1 i)
    simp only [refinementLocalRay, dif_neg h, sharedApexRay]

theorem canonicalAddress_bijective :
    Function.Bijective (fun p : SharedTetrahedron × Fin 4 => canonicalAddress p.1 p.2) := by
  constructor
  · rintro ⟨t,j⟩ ⟨s,k⟩ h
    change canonicalAddress t j = canonicalAddress s k at h
    have ht : t = s := by
      simpa only [canonicalAddress_tetrahedron] using congrArg (fun a : SharedRayAddress => a.val.1) h
    subst s
    have ho := congrArg (fun a : SharedRayAddress => a.val.2) h
    change (canonicalAddress t j).val.2 = (canonicalAddress t k).val.2 at ho
    rw [canonicalAddress_option, canonicalAddress_option] at ho
    let f : Fin 5 → Option OldVertex := Fin.cases none (fun i => some (refinementApex t.val.1 i))
    have hi : Function.Injective f := by
      intro u v
      refine Fin.cases ?_ (fun u' => ?_) u <;> refine Fin.cases ?_ (fun v' => ?_) v
      · intro _
        rfl
      · intro hh
        exact False.elim (Option.noConfusion hh)
      · intro hh
        exact False.elim (Option.noConfusion hh)
      · intro hh
        exact congrArg Fin.succ (refinementApex_injective _ (Option.some.inj hh))
    exact Prod.ext rfl (Fin.succAbove_right_injective (hi ho))
  · rintro ⟨⟨t, o⟩, h⟩
    let p := canonicalIncidence t
    have hchoose (q : Fin 5) (hq : q ≠ p.succ) :
        ∃ j, daughterIncidenceNeighbor p j = q := Fin.exists_succAbove_eq hq
    cases o with
    | none =>
      obtain ⟨j,hj⟩ := hchoose 0 (Ne.symm (Fin.succ_ne_zero _))
      refine ⟨(t,j), Subtype.ext (Prod.ext (canonicalAddress_tetrahedron t j) ?_)⟩
      change (canonicalAddress t j).val.2 = none
      rw [canonicalAddress_option, hj]
      rfl
    | some r =>
      have hh : r ≠ t.val.1 ∧ r ≠ t.val.2 := h r (by simp)
      obtain ⟨i,hi⟩ := Fin.exists_succAbove_eq hh.1
      have hi' : i.succ ≠ p.succ := by
        intro he
        have he' : i = p := Fin.succ_injective _ he
        exact hh.2 (hi.symm.trans (he' ▸ canonicalIncidence_apex t))
      obtain ⟨j,hj⟩ := hchoose i.succ hi'
      refine ⟨(t,j), Subtype.ext (Prod.ext (canonicalAddress_tetrahedron t j) ?_)⟩
      change (canonicalAddress t j).val.2 = some r
      rw [canonicalAddress_option, hj]
      exact congrArg some hi

/-- The ordered index lists the three internal labels first and
the old boundary label last. -/
noncomputable def canonicalOrderedSpins (b : RefinementData) (t : SharedTetrahedron) (e : Equiv.Perm (Fin 4)) :
    Fin 4 → ℕ := fun j => refinementRaySpin b (canonicalAddress t (e j))

noncomputable def canonicalOrderedTriple (t : SharedTetrahedron) (e : Equiv.Perm (Fin 4)) (z : SharedRays) :
    ThreeCoherentRays :=
  (z (canonicalAddress t (e 0)),z (canonicalAddress t (e 1)),z (canonicalAddress t (e 2)))

theorem canonicalOrderedTriple_measurable (t : SharedTetrahedron) (e : Equiv.Perm (Fin 4)) :
    Measurable (canonicalOrderedTriple t e) :=
  (measurable_pi_apply _).prodMk ((measurable_pi_apply _).prodMk (measurable_pi_apply _))

noncomputable def refinementRetainedWindow (b : RefinementData)
    (e : SharedTetrahedron → Equiv.Perm (Fin 4)) (L : ℝ) : Set SharedRays :=
  ⋂ t, canonicalOrderedTriple t (e t) ⁻¹' tetraRetainedWindow (canonicalOrderedSpins b t (e t)) L

theorem refinementRetainedWindow_measurable (b : RefinementData)
    (e : SharedTetrahedron → Equiv.Perm (Fin 4)) (L : ℝ) :
    MeasurableSet (refinementRetainedWindow b e L) :=
  MeasurableSet.iInter fun t => canonicalOrderedTriple_measurable t (e t)
    (tetraRetainedWindow_measurable _ _)

theorem canonicalIncidence_projected_rejection (b : RefinementData) (z : SharedRays)
    (t : SharedTetrahedron) (e : Equiv.Perm (Fin 4)) {L : ℝ} (hL : 0 < L)
    (hout : canonicalOrderedTriple t e z ∉ tetraRetainedWindow (canonicalOrderedSpins b t e) L) :
    (daughterIncidenceProjectedNorm (refinementDaughter b t.val.1 z) (canonicalIncidence t))^2 ≤
      Real.exp (-L) := by
  let data := refinementDaughter b t.val.1 z
  let p := canonicalIncidence t
  let n := daughterIncidenceSpin data p
  let v := daughterIncidenceRay data p
  let J := canonicalOrderedSpins b t e
  have hn : n ∘ e = J := funext fun j => canonicalAddress_spin b t z (e j)
  have hz (j : Fin 4) : (v ∘ e) j = spinRayUnitSection (z (canonicalAddress t (e j))) :=
    canonicalAddress_outward b t z (e j)
  have htuple : tetraInternalRays (v ∘ e) = canonicalOrderedTriple t e z := by
    unfold tetraInternalRays canonicalOrderedTriple
    simp only [hz, spinRayUnitSection_ray]
  have H := tetraRetainedWindow_projector_rejection (n ∘ e) (v ∘ e)
    (fun j => daughterIncidenceRay_unit data p (e j)) hL (by rwa [hn, htuple])
  change (magneticTensorNorm (n ∘ e) (physicalProjectedKet (n ∘ e) (v ∘ e)))^2 ≤ _ at H
  rw [physicalProjectedKet_norm_reindex] at H
  exact H

/-- If any of the ten windows fails, its canonical daughter
suppresses the full integrand after all five Haar integrations. -/
theorem refinementRayIntegrand_window_compl_le (b : RefinementData) (z : SharedRays)
    (e : SharedTetrahedron → Equiv.Perm (Fin 4)) {L a : ℝ}
    (hL : 0 < L) (ha : 4/5 < a) (ha' : a < 1)
    (hout : z ∉ refinementRetainedWindow b e L) :
    ‖refinementRayIntegrand b z‖ ≤ refinementRadialConstant a^5 * Real.sqrt (Real.exp (-L)) := by
  have ht : ∃ t, canonicalOrderedTriple t (e t) z ∉
      tetraRetainedWindow (canonicalOrderedSpins b t (e t)) L := by
    simpa only [refinementRetainedWindow, mem_iInter, mem_preimage, not_forall] using hout
  obtain ⟨t,ht⟩ := ht
  let d := t.val.1
  let p := canonicalIncidence t
  let data := refinementDaughter b d z
  let D := Real.sqrt (Real.exp (-L))
  let C := refinementRadialConstant a
  let F (i : OldVertex) := ‖coherentDaughterAmplitude lorentzChartHaar (refinementDaughter b i z)‖
  have hP : daughterIncidenceProjectedNorm data p ≤ D := by
    have h := Real.sqrt_le_sqrt (canonicalIncidence_projected_rejection b z t (e t) hL ht)
    change Real.sqrt ((daughterIncidenceProjectedNorm data p)^2) ≤ D at h
    simpa only [Real.sqrt_sq (daughterIncidenceProjectedNorm_nonneg data p)] using h
  have hbad : F d ≤ C*D := by
    have h := coherentDaughterAmplitude_projected_le data p ha ha' hP
    rw [daughterBaseRadial_integral_eq ha] at h
    unfold C refinementRadialConstant
    convert h using 1; ring
  unfold refinementRayIntegrand
  rw [norm_prod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ d)]
  change F d * (∏ i ∈ Finset.univ.erase d, F i) ≤ C^5 * D
  calc
    _ ≤ (C*D) * ∏ _ ∈ Finset.univ.erase d, C :=
      mul_le_mul hbad (Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun i _ =>
        refinementDaughter_uniform b i z ha ha') (Finset.prod_nonneg fun _ _ => norm_nonneg _)
        ((norm_nonneg _).trans hbad)
    _ = _ := by
      rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ d)]
      simp
      ring

/-- Sort the three internal incidence labels in decreasing order,
keeping the old ray (local index zero) in the fourth slot. -/
noncomputable def canonicalOrdering (b : RefinementData) (t : SharedTetrahedron) :
    Equiv.Perm (Fin 4) :=
  (finSuccEquivLast.trans (Equiv.optionCongr (Tuple.sort (fun j : Fin 3 =>
    OrderDual.toDual (refinementRaySpin b (canonicalAddress t j.succ)))))).trans (finSuccEquiv 3).symm

theorem canonicalOrdering_last (b : RefinementData) (t : SharedTetrahedron) :
    canonicalOrdering b t 3 = 0 := by
  change canonicalOrdering b t (Fin.last 3) = _
  simp [canonicalOrdering, finSuccEquivLast]

theorem canonicalOrdering_sorted (b : RefinementData) (t : SharedTetrahedron) :
    let n := canonicalOrderedSpins b t (canonicalOrdering b t)
    n 1 ≤ n 0 ∧ n 2 ≤ n 1 := by
  let f (j : Fin 3) := OrderDual.toDual (refinementRaySpin b (canonicalAddress t j.succ))
  have hs := Tuple.monotone_sort f
  have he (i : Fin 3) : canonicalOrdering b t i.castSucc = (Tuple.sort f i).succ := by
    simp [canonicalOrdering, f]
  exact ⟨by simpa only [canonicalOrderedSpins, ← show (0 : Fin 3).castSucc = 0 from rfl,
      ← show (1 : Fin 3).castSucc = 1 from rfl, he] using hs (show (0 : Fin 3) ≤ 1 by decide),
    by simpa only [canonicalOrderedSpins, ← show (1 : Fin 3).castSucc = 1 from rfl,
      ← show (2 : Fin 3).castSucc = 2 from rfl, he] using hs (show (1 : Fin 3) ≤ 2 by decide)⟩

theorem canonicalOrderedSpins_old (b : RefinementData) (t : SharedTetrahedron) :
    canonicalOrderedSpins b t (canonicalOrdering b t) 3 = b.oldSpin t := by
  unfold canonicalOrderedSpins
  rw [canonicalOrdering_last]
  have ho : (canonicalAddress t 0).val.2 = none := by
    rw [canonicalAddress_option, daughterIncidenceNeighbor, Fin.succAbove_ne_zero_zero
      (Fin.succ_ne_zero _)]
    rfl
  have hh : canonicalAddress t 0 = sharedOldRay t :=
    Subtype.ext (Prod.ext (canonicalAddress_tetrahedron t 0) ho)
  rw [hh]
  rfl

abbrev SharedRows := SharedTetrahedron → Fin 4 → SpinRay

noncomputable def spinRayRowProb (n : ℕ) : Measure (Fin n → SpinRay) :=
  Measure.pi fun _ : Fin n => spinRayProb

instance (n : ℕ) : IsProbabilityMeasure (spinRayRowProb n) := by
  unfold spinRayRowProb
  infer_instance

private theorem sharedRows_measurePreserving_uncurry :
    MeasurePreserving (MeasurableEquiv.piCurry (fun (_ : SharedTetrahedron) (_ : Fin 4) => SpinRay)).symm
      (Measure.pi fun _ : SharedTetrahedron => spinRayRowProb 4)
      (Measure.pi fun _ : Σ _ : SharedTetrahedron, Fin 4 => spinRayProb) := by
  let E := (MeasurableEquiv.piCurry (fun (_ : SharedTetrahedron) (_ : Fin 4) => SpinRay)).symm
  refine ⟨E.measurable, (Measure.pi_eq (fun s hs => ?_)).symm⟩
  rw [E.map_apply]
  have hpre : E ⁻¹' univ.pi s = univ.pi (fun t => univ.pi (fun j => s ⟨t,j⟩)) := by
    ext z
    simp only [mem_preimage, mem_pi, mem_univ, forall_true_left]
    exact ⟨fun h t j => h ⟨t,j⟩, fun h q => h q.1 q.2⟩
  rw [hpre, Measure.pi_pi]
  simp_rw [spinRayRowProb, Measure.pi_pi]
  exact (Fintype.prod_sigma (fun a : Σ _ : SharedTetrahedron, Fin 4 => spinRayProb (s a))).symm

/-- Reordering the four coordinates at each tetrahedron preserves
the independent shared-ray law. -/
theorem sharedRows_measurePreserving (e : SharedTetrahedron → Equiv.Perm (Fin 4)) :
    MeasurePreserving (fun z : SharedRays => fun t j => z (canonicalAddress t (e t j)))
      refinementRayMeasure (Measure.pi fun _ : SharedTetrahedron => spinRayRowProb 4) := by
  let f (a : Σ _ : SharedTetrahedron, Fin 4) := canonicalAddress a.1 (e a.1 a.2)
  have hf : Function.Bijective f := by
    constructor
    · intro a b h
      have hh : (a.1, e a.1 a.2) = (b.1, e b.1 b.2) :=
        canonicalAddress_bijective.injective h
      have ht : a.1 = b.1 := congrArg Prod.fst hh
      obtain ⟨t,i⟩ := a
      obtain ⟨u,j⟩ := b
      change t = u at ht
      subst u
      have hi : e t i = e t j := congrArg Prod.snd hh
      rw [(e t).injective hi]
    · intro a
      obtain ⟨⟨t,j⟩,hj⟩ := canonicalAddress_bijective.surjective a
      refine ⟨⟨t,(e t).symm j⟩,?_⟩
      change canonicalAddress t (e t ((e t).symm j)) = a
      simpa only [Equiv.apply_symm_apply] using hj
  let F := Equiv.ofBijective f hf
  let E := MeasurableEquiv.piCongrLeft (fun _ : SharedRayAddress => SpinRay) F
  have hE : MeasurePreserving E (Measure.pi fun _ => spinRayProb) refinementRayMeasure :=
    measurePreserving_piCongrLeft (fun _ => spinRayProb) F
  exact (sharedRows_measurePreserving_uncurry.symm _).comp (hE.symm E)

private theorem sharedRow_triple_measurePreserving :
    MeasurePreserving (fun z : Fin 4 → SpinRay => (z 0,z 1,z 2))
      (spinRayRowProb 4) threeCoherentRayMeasure := by
  let E := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 4 => SpinRay) (Fin.last 3)
  let F := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => SpinRay) 0
  have he : MeasurePreserving E (spinRayRowProb 4) (spinRayProb.prod (spinRayRowProb 3)) :=
    measurePreserving_piFinSuccAbove (fun _ : Fin 4 => spinRayProb) (Fin.last 3)
  have hf : MeasurePreserving F (spinRayRowProb 3) (spinRayProb.prod (spinRayRowProb 2)) :=
    measurePreserving_piFinSuccAbove (fun _ : Fin 3 => spinRayProb) 0
  have ht := (MeasurePreserving.id spinRayProb).prod (measurePreserving_finTwoArrow spinRayProb)
  have H := ht.comp (hf.comp (measurePreserving_snd.comp he))
  exact H

theorem refinementRetainedWindow_measure (b : RefinementData)
    (e : SharedTetrahedron → Equiv.Perm (Fin 4)) (L : ℝ) :
    refinementRayMeasure (refinementRetainedWindow b e L) =
      ∏ t : SharedTetrahedron,
        threeCoherentRayMeasure (tetraRetainedWindow (canonicalOrderedSpins b t (e t)) L) := by
  let μ := Measure.pi fun _ : SharedTetrahedron => threeCoherentRayMeasure
  let W (t : SharedTetrahedron) := tetraRetainedWindow (canonicalOrderedSpins b t (e t)) L
  have hf : MeasurePreserving (fun z : SharedRows => fun t => ((z t) 0,(z t) 1,(z t) 2))
      (Measure.pi fun _ : SharedTetrahedron => spinRayRowProb 4) μ := by
    exact measurePreserving_pi _ _ (fun _ => sharedRow_triple_measurePreserving)
  let F (z : SharedRays) (t : SharedTetrahedron) := canonicalOrderedTriple t (e t) z
  have hF : MeasurePreserving F refinementRayMeasure μ := hf.comp (sharedRows_measurePreserving e)
  have h := hF.measure_preimage
    (MeasurableSet.univ_pi (fun t => tetraRetainedWindow_measurable (canonicalOrderedSpins b t (e t)) L)).nullMeasurableSet
  have he : F ⁻¹' univ.pi W = refinementRetainedWindow b e L := by
    ext z
    simp only [mem_preimage, Set.mem_pi, mem_univ, forall_true_left, refinementRetainedWindow, mem_iInter]
    rfl
  change refinementRayMeasure (F ⁻¹' univ.pi W) = μ (univ.pi W) at h
  rw [he] at h
  rw [h, Measure.pi_pi]

/-- The fixed-boundary volume factor at one shared tetrahedron,
in the canonically sorted internal labels. -/
noncomputable def tetraVolumeWeight (b : RefinementData) (t : SharedTetrahedron) (L B : ℝ) : ℝ :=
  let n := canonicalOrderedSpins b t (canonicalOrdering b t)
  (800*(2*B^2+12)^2)*L^2 / ((1+(n 0 : ℝ))*Real.sqrt (1+(n 2 : ℝ)))

theorem refinementRetainedWindow_real_le (b : RefinementData) {L B : ℝ} (hL : 1 ≤ L)
    (hB : ∀ t, (b.oldSpin t : ℝ) ≤ B) :
    refinementRayMeasure.real (refinementRetainedWindow b (canonicalOrdering b) L) ≤
      ∏ t, tetraVolumeWeight b t L B := by
  rw [Measure.real, refinementRetainedWindow_measure, ENNReal.toReal_prod]
  apply Finset.prod_le_prod (fun _ _ => ENNReal.toReal_nonneg)
  intro t _
  have hs := canonicalOrdering_sorted b t
  have hb : (canonicalOrderedSpins b t (canonicalOrdering b t) 3 : ℝ) ≤ B := by
    rw [canonicalOrderedSpins_old]
    exact hB t
  exact ENNReal.toReal_le_of_le_ofReal (by unfold tetraVolumeWeight; positivity)
    (tetraRetainedWindow_fixed_boundary _ hL hs.1 hs.2 hb)

/-- The full coherent coefficient has the ten independent volume
gains and a suppressed discarded contribution. The retained
daughter bound U is supplied by the long/short cycle estimates. -/
theorem coherentRefinementCoefficient_retained_le (b : RefinementData) {a L B U : ℝ}
    (ha : 4/5 < a) (ha' : a < 1) (hL : 1 ≤ L) (hB : ∀ t, (b.oldSpin t : ℝ) ≤ B)
    (hU : 0 ≤ U)
    (hkeep : ∀ z ∈ refinementRetainedWindow b (canonicalOrdering b) L,
      ‖refinementRayIntegrand b z‖ ≤ U) :
    ‖coherentRefinementCoefficient b‖ ≤ refinementDimension b *
      (U * (∏ t, tetraVolumeWeight b t L B) +
        refinementRadialConstant a^5 * Real.sqrt (Real.exp (-L))) := by
  let S := refinementRetainedWindow b (canonicalOrdering b) L
  let E := refinementRadialConstant a^5 * Real.sqrt (Real.exp (-L))
  letI : IsProbabilityMeasure refinementRayMeasure :=
    inferInstanceAs (IsProbabilityMeasure (Measure.pi (fun _ : SharedRayAddress => spinRayProb)))
  have hd : 0 ≤ refinementDimension b := by unfold refinementDimension; positivity
  have hE : 0 ≤ E := mul_nonneg (pow_nonneg (refinementRadialConstant_nonneg a) _) (Real.sqrt_nonneg _)
  refine (coherentRefinementCoefficient_partition_le b S (refinementRetainedWindow_measurable _ _ _)
    U E hkeep (fun z hz => refinementRayIntegrand_window_compl_le b z _ (by linarith) ha ha' hz)).trans ?_
  apply mul_le_mul_of_nonneg_left _ hd
  exact add_le_add (mul_le_mul_of_nonneg_left (refinementRetainedWindow_real_le b hL hB) hU)
    (mul_le_of_le_one_right hE measureReal_le_one)

end SpinSummability.GrowingCut
