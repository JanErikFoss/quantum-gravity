import GrowingCutDaughterSplit

/-! One selected long endpoint per marked tetrahedron. Both orientations
of a wedge are allowed, but no compact variable is averaged twice. -/
namespace SpinSummability.GrowingCut

open MeasureTheory
open scoped Matrix

structure LongSelection where
  slot : Fin 4 → Option DaughterSlot
  incident : ∀ i e, slot i = some e →
    e ∈ daughterSlots ∧ (i.succ = e.1 ∨ i.succ = e.2)

def LongSelection.atNode (s : LongSelection) : Fin 5 → Option DaughterSlot :=
  Fin.cases none s.slot

def extendNode (H : Fin 4 → ℝ) : Fin 5 → ℝ := Fin.cases 1 H

noncomputable def LongSelection.weight (s : LongSelection) (data : DaughterData)
    (i : Fin 4) : ℝ :=
  (s.slot i).elim 1 (fun e => 8 / ((data.doubledSpin e : ℝ)+2))

def LongSelection.piece (s : LongSelection) (H : Fin 4 → ℝ)
    (e : DaughterSlot) (i : Fin 5) : ℝ :=
  if s.atNode i = some e then extendNode H i else 1

theorem LongSelection.incident_atNode (s : LongSelection) {i : Fin 5} {e : DaughterSlot}
    (h : s.atNode i = some e) :
    e ∈ daughterSlots ∧ (i = e.1 ∨ i = e.2) := by
  cases i using Fin.cases with
  | zero => simp [LongSelection.atNode] at h
  | succ i => exact s.incident i e h

theorem LongSelection.prod_pieces (s : LongSelection) (H : Fin 4 → ℝ)
    (hunmarked : ∀ i, s.slot i = none → H i = 1) :
    (∏ e ∈ daughterSlots, s.piece H e e.1 * s.piece H e e.2) = ∏ i : Fin 4, H i := by
  have hrow (e : DaughterSlot) (he : e ∈ daughterSlots) :
      (∏ i : Fin 5, s.piece H e i) = s.piece H e e.1 * s.piece H e e.2 := by
    have hlt : e.1 < e.2 := (Finset.mem_filter.mp he).2
    calc
      _ = ∏ i ∈ ({e.1,e.2} : Finset (Fin 5)), s.piece H e i := by
        symm
        refine Finset.prod_subset (Finset.subset_univ _) fun i _ hi => ?_
        unfold LongSelection.piece
        apply if_neg
        intro h
        rcases (s.incident_atNode h).2 with h | h
        · exact hi (by simp [h])
        · exact hi (by simp [h])
      _ = _ := Finset.prod_pair hlt.ne
  rw [← Finset.prod_congr rfl hrow, Finset.prod_comm]
  have hcol (i : Fin 5) :
      (∏ e ∈ daughterSlots, s.piece H e i) = extendNode H i := by
    refine Fin.cases ?_ (fun i => ?_) i
    · simp [LongSelection.piece,LongSelection.atNode,extendNode]
    · cases h : s.slot i with
      | none =>
          simp [LongSelection.piece,LongSelection.atNode,h,extendNode,hunmarked i h]
      | some e =>
          rw [Finset.prod_eq_single_of_mem e (s.incident i e h).1]
          · simp [LongSelection.piece,LongSelection.atNode,h,extendNode]
          · intro b _ hb
            simp [LongSelection.piece,LongSelection.atNode,h,Ne.symm hb]
  rw [Finset.prod_congr rfl (fun i _ => hcol i), Fin.prod_univ_succ]
  simp [extendNode]

noncomputable def daughterBaseEdgeRapidity (x : DaughterBase) (e : DaughterSlot) : ℝ :=
  relativeRapidity (daughterBasePosition x e.1) (daughterBasePosition x e.2)

def LongSelection.longAt (s : LongSelection) (x : DaughterBase) : Prop :=
  ∀ i e, s.slot i = some e → Real.log 24 ≤ daughterBaseEdgeRapidity x e

private theorem daughterBaseRadial_eq (a : ℝ) (x : DaughterBase) :
    daughterBaseRadial a x = Real.exp (∑ e ∈ daughterSlots, -a*daughterBaseEdgeRapidity x e) := by
  unfold daughterBaseRadial completeRadialKernel daughterBaseEdgeRapidity
  congr 1
  rw [← daughterSlots_twice_sum _ (fun _ _ => relativeRapidity_symm _ _)
    (fun _ => relativeRapidity_self _),← Finset.mul_sum]
  ring

private theorem endpointBound_nonneg (n : ℕ) (p q : ℝ) : 0 ≤ endpointBound n p q :=
  Real.sqrt_nonneg _

set_option maxHeartbeats 1400000 in
/-- On an all-long marking at fixed base positions, integrate the actual
daughter over all four shared compact rotations. A marked tetrahedron
contributes the spin gain of exactly one incident long wedge. -/
theorem coherentDaughter_long_angular (data : DaughterData) (s : LongSelection)
    (x : DaughterBase) (hlong : s.longAt x) {a : ℝ} (ha : 0 ≤ a) (ha' : a < 1) :
    (∫ k : DaughterRotation, ‖coherentDaughterIntegrand data (daughterCoordinates (x,k))‖
      ∂daughterRotationVolume) ≤
      (physicalWedgeRadialConstant a^10 * daughterBaseRadial a x) *
        ∏ i : Fin 4, s.weight data i := by
  classical
  let r := daughterBaseEdgeRapidity x
  let q (e : DaughterSlot) := 12*Real.exp (-r e)
  let G (e : DaughterSlot) := (daughterBasePosition x e.1)⁻¹ * daughterBasePosition x e.2
  have hframes (e : DaughterSlot) : ∃ α β : SpinRotation,
      Real.log 24 ≤ r e → ∀ u v : Spinor, spinorSize u = 1 → spinorSize v = 1 →
        ‖coherentLorentzWedge (data.doubledSpin e) (data.phaseLabel e) (G e) u v‖ ≤
          ((4/(1-a))*Real.exp (-a*r e)) *
            endpointBound (data.doubledSpin e) (‖(spinRotate β u).1‖^2) (q e) *
            endpointBound (data.doubledSpin e) (‖(spinRotate α v).1‖^2) (q e) := by
    by_cases h : Real.log 24 ≤ r e
    · obtain ⟨k,l,hl⟩ := coherentLorentzWedge_long_le (data.doubledSpin e) (data.phaseLabel e)
        (G e) ha ha' h
      exact ⟨spinRotationTranspose k,spinRotationTranspose l⁻¹,fun _ => hl⟩
    · exact ⟨1,1,fun h' => (h h').elim⟩
  choose α β hbound using hframes
  let L (e : DaughterSlot) (k : SpinRotation) := endpointBound (data.doubledSpin e)
    (‖(spinRotate (α e) (spinRotate (spinRotationDual k) (data.incoming e))).1‖^2) (q e)
  let R (e : DaughterSlot) (k : SpinRotation) := endpointBound (data.doubledSpin e)
    (‖(spinRotate (β e) (spinRotate (spinRotationDual k) (data.outgoing e))).1‖^2) (q e)
  let H (i : Fin 4) (k : SpinRotation) : ℝ := (s.slot i).elim 1 fun e =>
    if i.succ = e.1 then L e k else R e k
  have hH0 (i : Fin 4) (k : SpinRotation) : 0 ≤ H i k := by
    cases h : s.slot i with
    | none => simp [H,h]
    | some e => simp only [H,h,Option.elim_some]; split <;> exact Real.sqrt_nonneg _
  have hH (i : Fin 4) : Integrable (H i) spinRotationHaar ∧
      (∫ k, H i k ∂spinRotationHaar) ≤ s.weight data i := by
    cases h : s.slot i with
    | none => simp [H,h,LongSelection.weight,Measure.real]
    | some e =>
      have hq := longDamping_mem (r e) (hlong i e h)
      by_cases h' : i.succ = e.1
      · simpa only [H,h,h',Option.elim_some,if_true,LongSelection.weight,L] using
          spinRotate_haar_dual_long_endpoint (α e) (data.incoming_unit e) (data.doubledSpin e)
            hq.1 hq.2
      · simpa only [H,h,h',Option.elim_some,if_false,LongSelection.weight,R] using
          spinRotate_haar_dual_long_endpoint (β e) (data.outgoing_unit e) (data.doubledSpin e)
            hq.1 hq.2
  let C := physicalWedgeRadialConstant a
  have hC₀ : 0 ≤ C := (Real.exp_nonneg _).trans (le_max_left _ _)
  have hK₀ : 0 ≤ 4/(1-a) := div_nonneg (by norm_num) (sub_nonneg.mpr ha'.le)
  have hS (k : DaughterRotation) (e : DaughterSlot) (he : e ∈ daughterSlots) :
      ‖coherentLorentzWedge (data.doubledSpin e) (data.phaseLabel e)
        ((daughterPosition (daughterCoordinates (x,k)) e.1)⁻¹ *
          daughterPosition (daughterCoordinates (x,k)) e.2)
        (data.outgoing e) (data.incoming e)‖ ≤
      (C*Real.exp (-a*r e)) *
        (s.piece (fun i => H i (k i)) e e.1 * s.piece (fun i => H i (k i)) e e.2) := by
    let K := daughterCompactPosition k
    let P := s.piece (fun i => H i (k i)) e
    have hlt : e.1 < e.2 := (Finset.mem_filter.mp he).2
    have hP0 (i : Fin 5) : 0 ≤ P i := by
      unfold P LongSelection.piece
      split
      · cases i using Fin.cases with
        | zero => exact zero_le_one
        | succ j => exact hH0 j _
      · exact zero_le_one
    have hL (h : s.atNode e.1 = some e) : P e.1 = L e (K e.1) := by
      unfold P LongSelection.piece
      rw [if_pos h]
      cases eqn : e.1 using Fin.cases with
      | zero => simp [eqn,LongSelection.atNode] at h
      | succ i =>
        have h' : s.slot i = some e := by simpa only [eqn,LongSelection.atNode,Fin.cases_succ] using h
        simp [eqn,extendNode,H,h',daughterCompactPosition,K]
    have hR (h : s.atNode e.2 = some e) : P e.2 = R e (K e.2) := by
      unfold P LongSelection.piece
      rw [if_pos h]
      cases eqn : e.2 using Fin.cases with
      | zero => simp [eqn,LongSelection.atNode] at h
      | succ i =>
        have h' : s.slot i = some e := by simpa only [eqn,LongSelection.atNode,Fin.cases_succ] using h
        have hn : i.succ ≠ e.1 := by rw [← eqn]; exact hlt.ne'
        simp [extendNode,H,h',hn,daughterCompactPosition,K]
    by_cases hlongE : Real.log 24 ≤ r e
    · have hq₀ := longDamping_mem (r e) hlongE
      have hq : q e ∈ Set.Icc 0 1 := ⟨hq₀.1,hq₀.2.trans (by norm_num)⟩
      have hl0 : 0 ≤ L e (K e.1) := Real.sqrt_nonneg _
      have hr0 : 0 ≤ R e (K e.2) := Real.sqrt_nonneg _
      have hL₂ : L e (K e.1) ≤ 2*P e.1 := by
        by_cases h : s.atNode e.1 = some e
        · rw [hL h]; linarith
        · change L e (K e.1) ≤ 2 * (if s.atNode e.1 = some e then _ else 1)
          rw [if_neg h,mul_one]
          exact endpointBound_le_two _ (spinor_pole_mem _
            ((spinRotate_size _ _).trans ((spinRotate_size _ _).trans (data.incoming_unit e)))) hq
      have hR₂ : R e (K e.2) ≤ 2*P e.2 := by
        by_cases h : s.atNode e.2 = some e
        · rw [hR h]; linarith
        · change R e (K e.2) ≤ 2 * (if s.atNode e.2 = some e then _ else 1)
          rw [if_neg h,mul_one]
          exact endpointBound_le_two _ (spinor_pole_mem _
            ((spinRotate_size _ _).trans ((spinRotate_size _ _).trans (data.outgoing_unit e)))) hq
      rw [daughterPosition_split,daughterPosition_split,coherentLorentzWedge_relative_split]
      calc
        _ ≤ ((4/(1-a))*Real.exp (-a*r e)) * R e (K e.2) * L e (K e.1) :=
          hbound e hlongE _ _ ((spinRotate_size _ _).trans (data.outgoing_unit e))
            ((spinRotate_size _ _).trans (data.incoming_unit e))
        _ ≤ ((4/(1-a))*Real.exp (-a*r e)) * (2*P e.2) * (2*P e.1) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hR₂ (mul_nonneg hK₀ (Real.exp_nonneg _)))
            hL₂ hl0 (mul_nonneg (mul_nonneg hK₀ (Real.exp_nonneg _)) (mul_nonneg (by norm_num) (hP0 _)))
        _ = ((16/(1-a))*Real.exp (-a*r e)) * (P e.1 * P e.2) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_nonneg _))
          (mul_nonneg (hP0 _) (hP0 _))
    · have hn (i : Fin 5) : s.atNode i ≠ some e := by
        intro h
        cases i using Fin.cases with
        | zero => simp [LongSelection.atNode] at h
        | succ j => exact hlongE (hlong j e h)
      change _ ≤ (C * Real.exp (-a*r e)) * (P e.1 * P e.2)
      simp only [P,LongSelection.piece,if_neg (hn _),mul_one]
      let y : Fin 4 → LorentzSpin := daughterCoordinates (x,k)
      let J : LorentzSpin := (daughterPosition y e.1)⁻¹ * daughterPosition y e.2
      have hJ : lorentzRapidity J = r e := by
        change relativeRapidity (daughterPosition (daughterCoordinates (x,k)) e.1)
          (daughterPosition (daughterCoordinates (x,k)) e.2) = r e
        rw [daughterPosition_split,daughterPosition_split,relativeRapidity_right_compact]
        rfl
      have hh := coherentLorentzWedge_radial_le (data.doubledSpin e) (data.phaseLabel e)
        J (data.outgoing e) (data.incoming e)
        (data.outgoing_unit e) (data.incoming_unit e) ha ha'
      rw [hJ] at hh
      exact hh

  let D := C^10 * daughterBaseRadial a x
  have hd (k : DaughterRotation) :
      ‖coherentDaughterIntegrand data (daughterCoordinates (x,k))‖ ≤
        D * ∏ i, H i (k i) := by
    unfold coherentDaughterIntegrand
    rw [norm_prod]
    calc
      _ ≤ ∏ e ∈ daughterSlots, (C * Real.exp (-a*r e)) *
          (s.piece (fun i => H i (k i)) e e.1 * s.piece (fun i => H i (k i)) e e.2) :=
        Finset.prod_le_prod (fun _ _ => norm_nonneg _) (fun e he => hS k e he)
      _ = _ := by
        rw [Finset.prod_mul_distrib,Finset.prod_mul_distrib,Finset.prod_const,daughterSlots_card,
          ← Real.exp_sum, s.prod_pieces]
        · simp [D, daughterBaseRadial_eq, r]
        · intro i hi
          simp [H,hi]
  let A := fun k : DaughterRotation => coherentDaughterIntegrand data (daughterCoordinates (x,k))
  have hA : Measurable A := (coherentDaughterIntegrand_measurable data).comp
    (daughterCoordinates.measurable.comp (measurable_const.prodMk measurable_id))
  have he : Integrable (fun k : DaughterRotation => D * ∏ i, H i (k i)) daughterRotationVolume :=
    (Integrable.fintype_prod (fun i => (hH i).1)).const_mul D
  have hi : Integrable A daughterRotationVolume :=
    he.mono' hA.aestronglyMeasurable (ae_of_all _ hd)
  have hD : 0 ≤ D := mul_nonneg (pow_nonneg hC₀ _) (Real.exp_nonneg _)
  calc
    _ ≤ ∫ k : DaughterRotation, D * ∏ i, H i (k i) ∂daughterRotationVolume :=
      integral_mono hi.norm he hd
    _ = D * ∏ i, ∫ k, H i k ∂spinRotationHaar := by
      rw [integral_const_mul]
      exact congrArg (D * ·) (integral_fintype_prod_eq_prod _)
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Finset.prod_le_prod (fun i _ => integral_nonneg (hH0 i)) (fun i _ => (hH i).2)) hD

theorem daughterBaseEdgeRapidity_measurable (e : DaughterSlot) :
    Measurable (fun x : DaughterBase => daughterBaseEdgeRapidity x e) := by
  have hpos (i : Fin 5) : Measurable (fun x : DaughterBase => daughterBasePosition x i) := by
    refine Fin.cases ?_ (fun j => ?_) i
    · exact measurable_const
    · exact upperFrame_measurable.comp (measurable_pi_apply j)
  let P : DaughterBase → LorentzSpin × LorentzSpin :=
    fun x => (daughterBasePosition x e.1,daughterBasePosition x e.2)
  have hP : Measurable P := (hpos e.1).prodMk (hpos e.2)
  change Measurable (Function.uncurry relativeRapidity ∘ P)
  exact relativeRapidity_measurable.comp hP

theorem LongSelection.longAt_measurable (s : LongSelection) :
    MeasurableSet {x : DaughterBase | s.longAt x} := by
  classical
  have he : {x : DaughterBase | s.longAt x} =
      ⋂ i : Fin 4, ⋂ e : DaughterSlot,
        if s.slot i = some e then
          {x | Real.log 24 ≤ daughterBaseEdgeRapidity x e} else Set.univ := by
    ext x
    simp only [Set.mem_setOf_eq,Set.mem_iInter,LongSelection.longAt]
    constructor
    · intro h i e
      by_cases h' : s.slot i = some e
      · simpa [h'] using h i e h'
      · simp [h']
    · intro h i e h'
      simpa [h',Set.mem_setOf_eq] using h i e
  rw [he]
  apply MeasurableSet.iInter
  intro i
  apply MeasurableSet.iInter
  intro e
  by_cases h : s.slot i = some e
  · rw [if_pos h]
    exact measurableSet_le measurable_const (daughterBaseEdgeRapidity_measurable e)
  · simp [h]

/-- The absolute daughter integral restricted to the selected-long
sector gains one inverse spin for each marked free tetrahedron. The
radial and compact integrals are taken against the exact Haar chart. -/
theorem coherentDaughter_long_sector (data : DaughterData) (s : LongSelection)
    {a : ℝ} (ha : 4/5 < a) (ha' : a < 1) :
    (∫ z : DaughterBase × DaughterRotation,
      ‖coherentDaughterIntegrand data (daughterCoordinates z)‖
        ∂((daughterBaseVolume.restrict {x | s.longAt x}).prod daughterRotationVolume)) ≤
      (physicalWedgeRadialConstant a^10 * ∏ i : Fin 4, s.weight data i) *
        ∫ x in {x | s.longAt x}, daughterBaseRadial a x ∂daughterBaseVolume := by
  let S := {x : DaughterBase | s.longAt x}
  let A := fun z : DaughterBase × DaughterRotation =>
    ‖coherentDaughterIntegrand data (daughterCoordinates z)‖
  let C := physicalWedgeRadialConstant a^10
  let B := ∏ i : Fin 4, s.weight data i
  have hμ : MeasurableSet S := s.longAt_measurable
  have hi := (daughterCoordinates_measurePreserving.integrable_comp_emb
    daughterCoordinates.measurableEmbedding).mpr
    (coherentDaughter_anyHaar_uniform lorentzChartHaar data ha ha').1.norm
  have hi' : Integrable A ((daughterBaseVolume.restrict S).prod daughterRotationVolume) := by
    rw [← Measure.restrict_univ (μ := daughterRotationVolume),Measure.prod_restrict]
    exact hi.integrableOn
  change (∫ z, A z ∂((daughterBaseVolume.restrict S).prod daughterRotationVolume)) ≤ _
  rw [integral_prod _ hi', ← integral_const_mul]
  apply integral_mono_ae hi'.integral_prod_left
    ((daughterBaseRadial_integrable ha).integrableOn.const_mul (C*B))
  filter_upwards [ae_restrict_mem hμ] with x hx
  have hh := coherentDaughter_long_angular data s x hx (by linarith : 0 ≤ a) ha'
  change (∫ k : DaughterRotation, A (x,k) ∂daughterRotationVolume) ≤
    (C*B) * daughterBaseRadial a x
  calc
    _ ≤ (C*daughterBaseRadial a x)*B := hh
    _ = _ := by ring

def LongSelection.groupSector (s : LongSelection) : Set (Fin 4 → LorentzSpin) :=
  {g | s.longAt (daughterCoordinates.symm g).1}

theorem LongSelection.groupSector_measurable (s : LongSelection) :
    MeasurableSet s.groupSector :=
  s.longAt_measurable.preimage (measurable_fst.comp daughterCoordinates.symm.measurable)

/-- The selected-long bound for the original four-matrix integral,
with the sector pulled back from the common boost positions. -/
theorem coherentDaughter_long_groupSector (data : DaughterData) (s : LongSelection)
    {a : ℝ} (ha : 4/5 < a) (ha' : a < 1) :
    (∫ g in s.groupSector, ‖coherentDaughterIntegrand data g‖ ∂daughterGroupVolume) ≤
      (physicalWedgeRadialConstant a^10 * ∏ i : Fin 4, s.weight data i) *
        ∫ x in {x | s.longAt x}, daughterBaseRadial a x ∂daughterBaseVolume := by
  have hp : daughterCoordinates ⁻¹' s.groupSector = {x | s.longAt x} ×ˢ Set.univ := by
    ext z
    simp [LongSelection.groupSector]
  rw [← daughterCoordinates_measurePreserving.setIntegral_preimage_emb
    daughterCoordinates.measurableEmbedding (fun g => ‖coherentDaughterIntegrand data g‖),hp,
    ← Measure.prod_restrict,Measure.restrict_univ]
  exact coherentDaughter_long_sector data s ha ha'

theorem daughterBaseRadial_integral_eq {a : ℝ} (ha : 4/5 < a) :
    (∫ x, daughterBaseRadial a x ∂daughterBaseVolume) =
      ∫ g, physicalDaughterRadial a g ∂daughterGroupVolume := by
  have hi : Integrable (physicalDaughterRadial a) daughterGroupVolume :=
    lorentz_gaugeFixed_radial_integrable lorentzChartHaar a
      (upperCandidate_origin_integrable spinRotationHaar (5*a/2) (by linarith))
  rw [← daughterCoordinates_measurePreserving.integral_comp daughterCoordinates.measurableEmbedding]
  change _ = ∫ z : DaughterBase × DaughterRotation,
    physicalDaughterRadial a (daughterCoordinates z) ∂(daughterBaseVolume.prod daughterRotationVolume)
  have hsplit (z : DaughterBase × DaughterRotation) :
      physicalDaughterRadial a (daughterCoordinates z) = daughterBaseRadial a z.1 :=
    physicalDaughterRadial_split a z.1 z.2
  simp_rw [hsplit]
  rw [integral_prod _ ((daughterBaseRadial_integrable ha).comp_fst daughterRotationVolume)]
  simp only [integral_const,Measure.real,measure_univ,ENNReal.toReal_one,one_smul]

theorem coherentDaughter_long_groupSector_le_explicit (data : DaughterData) (s : LongSelection)
    {a : ℝ} (ha : 4/5 < a) (ha' : a < 1) :
    (∫ g in s.groupSector, ‖coherentDaughterIntegrand data g‖ ∂daughterGroupVolume) ≤
      (physicalWedgeRadialConstant a^10 * ∏ i : Fin 4, s.weight data i) *
        (∫ g, Real.exp (-(5*a/2) * lorentzRapidity g) ∂lorentzChartHaar)^4 := by
  have hC : 0 ≤ physicalWedgeRadialConstant a := (Real.exp_nonneg _).trans (le_max_left _ _)
  have hB : 0 ≤ ∏ i : Fin 4, s.weight data i := by
    apply Finset.prod_nonneg
    intro i _
    cases h : s.slot i with
    | none => simp [LongSelection.weight,h]
    | some e => simp only [LongSelection.weight,h,Option.elim_some]; positivity
  refine (coherentDaughter_long_groupSector data s ha ha').trans
    (mul_le_mul_of_nonneg_left ?_ (mul_nonneg (pow_nonneg hC _) hB))
  calc
    _ ≤ ∫ x, daughterBaseRadial a x ∂daughterBaseVolume :=
      setIntegral_le_integral (daughterBaseRadial_integrable ha)
        (ae_of_all _ fun _ => Real.exp_nonneg _)
    _ = _ := daughterBaseRadial_integral_eq ha
    _ ≤ _ := physicalDaughterRadial_integral_le lorentzChartHaar a
      (upperCandidate_origin_integrable spinRotationHaar (5*a/2) (by linarith))

-- The two possible active cycles, after indexing the inactive anchor by zero.
def triangleLongSelection : LongSelection where
  slot := ![some (1,2),some (2,3),some (1,3),none]
  incident := by decide

def squareLongSelection : LongSelection where
  slot := ![some (1,2),some (2,3),some (3,4),some (1,4)]
  incident := by decide

theorem triangleLongSelection_weight (data : DaughterData) :
    (∏ i, triangleLongSelection.weight data i) =
      (8/((data.doubledSpin (1,2) : ℝ)+2)) *
        (8/((data.doubledSpin (2,3) : ℝ)+2)) *
        (8/((data.doubledSpin (1,3) : ℝ)+2)) := by
  simp [Fin.prod_univ_succ, LongSelection.weight, triangleLongSelection,_root_.mul_assoc]

theorem squareLongSelection_weight (data : DaughterData) :
    (∏ i, squareLongSelection.weight data i) =
      (8/((data.doubledSpin (1,2) : ℝ)+2)) *
        (8/((data.doubledSpin (2,3) : ℝ)+2)) *
        (8/((data.doubledSpin (3,4) : ℝ)+2)) *
        (8/((data.doubledSpin (1,4) : ℝ)+2)) := by
  simp [Fin.prod_univ_succ, LongSelection.weight, squareLongSelection,_root_.mul_assoc]

end SpinSummability.GrowingCut
