import GrowingCutTriangleFull

/-! A mixed square with one selected long edge and a path of two
short edges. The two discarded positions are thickened in
independent physical Haar balls for the radial integral. -/
namespace SpinSummability.GrowingCut
open MeasureTheory Set
open scoped ENNReal

abbrev MixedSquarePair := Fin 2 → LorentzSpin
noncomputable def mixedSquarePairVolume : Measure MixedSquarePair :=
  Measure.pi fun _ : Fin 2 => lorentzChartHaar

instance : SigmaFinite mixedSquarePairVolume := by
  unfold mixedSquarePairVolume
  infer_instance

def mixedSquareFill : MixedSquarePair × MixedSquarePair → (Fin 4 → LorentzSpin) :=
  fun z => Fin.append z.1 z.2

theorem mixedSquareFill_measurePreserving :
    MeasurePreserving mixedSquareFill (mixedSquarePairVolume.prod mixedSquarePairVolume)
      daughterGroupVolume := by
  let X : Fin 2 ⊕ Fin 2 → Type := fun _ => LorentzSpin
  let E := MeasurableEquiv.sumPiEquivProdPi X
  let F := MeasurableEquiv.piCongrLeft (fun _ : Fin 4 => LorentzSpin) (finSumFinEquiv : Fin 2 ⊕ Fin 2 ≃ Fin 4)
  have hE : MeasurePreserving E.symm (mixedSquarePairVolume.prod mixedSquarePairVolume)
      (Measure.pi fun _ : Fin 2 ⊕ Fin 2 => lorentzChartHaar) :=
    measurePreserving_sumPiEquivProdPi_symm (fun _ => lorentzChartHaar)
  have hF : MeasurePreserving F (Measure.pi fun _ : Fin 2 ⊕ Fin 2 => lorentzChartHaar)
      daughterGroupVolume := measurePreserving_piCongrLeft (fun _ => lorentzChartHaar) (finSumFinEquiv : Fin 2 ⊕ Fin 2 ≃ Fin 4)
  have he : mixedSquareFill = F ∘ E.symm := by
    funext z i
    fin_cases i <;> rfl
  rw [he]
  exact hF.comp hE

noncomputable def mixedSquareRadial (a : ℝ) (x : MixedSquarePair) : ℝ :=
  physicalDaughterRadial a (mixedSquareFill (x, fun _ => x 1))

theorem mixedSquareRadial_measurable (a : ℝ) : Measurable (mixedSquareRadial a) := by
  apply lorentzCompleteRadial_measurable a
    (fun x : MixedSquarePair => daughterPosition (mixedSquareFill (x, fun _ => x 1)))
  intro i
  fin_cases i
  · exact measurable_const
  · exact measurable_pi_apply (0 : Fin 2)
  all_goals exact measurable_pi_apply (1 : Fin 2)

theorem mixedSquareRadial_integrable {a : ℝ} (ha : 4/5 < a) :
    Integrable (mixedSquareRadial a) mixedSquarePairVolume := by
  let P (x : MixedSquarePair) := daughterPosition (mixedSquareFill (x, fun _ => x 1))
  have hp (i : Fin 5) : Measurable (fun x => P x i) := by
    fin_cases i
    · exact measurable_const
    · exact measurable_pi_apply (0 : Fin 2)
    all_goals exact measurable_pi_apply (1 : Fin 2)
  refine physicalCollapsedRadial_integrable mixedSquarePairVolume 2 mixedSquareFill
    mixedSquareFill_measurePreserving P hp (fun x _ => x 1) ha (R := 1) zero_lt_one (fun _ => 1) ?_
  intro x y hy i
  have h0 : relativeRapidity (y 0) (x 1) ≤ 1 := by
    rw [relativeRapidity_symm]; exact hy 0
  have h1 : relativeRapidity (y 1) (x 1) ≤ 1 := by
    rw [relativeRapidity_symm]; exact hy 1
  fin_cases i
  · exact le_trans (le_of_eq (relativeRapidity_self 1)) zero_le_one
  · exact le_trans (le_of_eq (relativeRapidity_self (x 0))) zero_le_one
  · exact le_trans (le_of_eq (relativeRapidity_self (x 1))) zero_le_one
  · exact h0
  · exact h1

noncomputable def mixedSquareDisplacement (R : ℝ) : ℝ := 2*R + Real.log 4

theorem mixedSquareRadial_replace {a R : ℝ} (ha : 0 ≤ a) (hR : 0 ≤ R) (x y : MixedSquarePair)
    (h0 : relativeRapidity (x 1) (y 0) ≤ R) (h1 : relativeRapidity (y 0) (y 1) ≤ R) :
    physicalDaughterRadial a (mixedSquareFill (x,y)) ≤
      Real.exp (a * (25 * mixedSquareDisplacement R) + 25*a*Real.log 4) * mixedSquareRadial a x := by
  let P := daughterPosition (mixedSquareFill (x,fun _ => x 1))
  let Q := daughterPosition (mixedSquareFill (x,y))
  let d := mixedSquareDisplacement R
  have hd : R ≤ d := by
    dsimp only [d, mixedSquareDisplacement]
    linarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 4)]
  have hbound (i : Fin 5) : relativeRapidity (P i) (Q i) ≤ d := by
    fin_cases i
    · exact (relativeRapidity_self 1).le.trans (hR.trans hd)
    · exact (relativeRapidity_self (x 0)).le.trans (hR.trans hd)
    · exact (relativeRapidity_self (x 1)).le.trans (hR.trans hd)
    · exact h0.trans hd
    · change relativeRapidity (x 1) (y 1) ≤ _
      have h := relativeRapidity_le_short_path_step (x 1) (y 0) (y 1)
      dsimp only [d, mixedSquareDisplacement]
      linarith
  have he : (5 * ∑ _i : Fin 5, d) = 25 * d := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    norm_num
    ring
  simpa only [he] using lorentzCompleteRadial_le_of_displacement P Q (fun _ => d) ha hbound

/-- Remove the common radial factor from the selected wedges,
but retain their actual matrix coefficients. -/
theorem coherentDaughter_selected_envelope (data : DaughterData) (x : Fin 4 → LorentzSpin)
    (s : Finset DaughterSlot) (hs : s ⊆ daughterSlots)
    {a : ℝ} (ha : 0 ≤ a) (ha' : a < 1) :
    ‖coherentDaughterIntegrand data x‖ ≤
      physicalWedgeRadialConstant a ^ (10 - s.card) * physicalDaughterRadial a x *
        ∏ e ∈ s, Real.exp (a * relativeRapidity (daughterPosition x e.1) (daughterPosition x e.2)) *
          ‖daughterWedgeAt data x e‖ := by
  let W (e : DaughterSlot) := ‖daughterWedgeAt data x e‖
  let c := physicalWedgeRadialConstant a
  let r (e : DaughterSlot) := relativeRapidity (daughterPosition x e.1) (daughterPosition x e.2)
  let t := daughterSlots \ s
  have hE (e : DaughterSlot) : Real.exp (-a*r e) * (Real.exp (a*r e) * W e) = W e := by
    rw [← mul_assoc, ← Real.exp_add, show -a*r e + a*r e = 0 by ring, Real.exp_zero, one_mul]
  have ht : t.card = 10 - s.card := by
    rw [Finset.card_sdiff_of_subset hs, daughterSlots_card]
  have hd : ‖coherentDaughterIntegrand data x‖ = (∏ e ∈ t, W e) * ∏ e ∈ s, W e := by
    rw [coherentDaughterIntegrand, norm_prod]
    exact (Finset.prod_sdiff hs).symm
  calc
    _ ≤ (∏ e ∈ t, c * Real.exp (-a*r e)) * ∏ e ∈ s, W e := by
      rw [hd]
      exact mul_le_mul_of_nonneg_right (Finset.prod_le_prod (fun _ _ => norm_nonneg _)
        (fun e _ => coherentLorentzWedge_radial_le _ _ _ _ _ (data.outgoing_unit e)
          (data.incoming_unit e) ha ha')) (Finset.prod_nonneg fun _ _ => norm_nonneg _)
    _ = c ^ t.card * ((∏ e ∈ t, Real.exp (-a*r e)) * ∏ e ∈ s, Real.exp (-a*r e)) *
        ∏ e ∈ s, Real.exp (a*r e) * W e := by
      have hk : (∏ e ∈ s, Real.exp (-a*r e)) * (∏ e ∈ s, Real.exp (a*r e) * W e) =
          ∏ e ∈ s, W e := by
        rw [← Finset.prod_mul_distrib]
        simp_rw [hE]
      rw [Finset.prod_mul_distrib, Finset.prod_const, ← hk]
      ring
    _ = _ := by rw [ht, Finset.prod_sdiff hs, radial_eq_prod]

local instance : MeasurableSpace (Matrix (Fin 2) (Fin 2) ℂ) :=
  inferInstanceAs (MeasurableSpace (Fin 2 → Fin 2 → ℂ))

set_option maxHeartbeats 600000 in
private theorem mixedLongFactor_angular_two (a : ℝ) (ha : 0 ≤ a) (ha' : a < 1)
    (n : ℕ) (ρ : ℝ) (u v : Spinor) (hu : spinorSize u = 1) (hv : spinorSize v = 1)
    (g h : LorentzSpin) :
    (∫⁻ k : Fin 2 → SpinRotation,
      mixedLongFactor a n ρ u v (g * includeSpinRotation (k 0)) (h * includeSpinRotation (k 1))
      ∂Measure.pi (fun _ : Fin 2 => spinRotationHaar)) ≤ mixedLongGain a n := by
  let E := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => SpinRotation) (Fin.last 2)
  let μ := Measure.pi (fun _ : Fin 2 => spinRotationHaar)
  let ν := Measure.pi (fun _ : Fin 3 => spinRotationHaar)
  have hE : MeasurePreserving E ν (spinRotationHaar.prod μ) :=
    measurePreserving_piFinSuccAbove (fun _ => spinRotationHaar) (Fin.last 2)
  have hm : MeasurePreserving (fun k => (E k).2) ν μ := measurePreserving_snd.comp hE
  let F (k : Fin 2 → SpinRotation) :=
    mixedLongFactor a n ρ u v (g * includeSpinRotation (k 0)) (h * includeSpinRotation (k 1))
  have hK : Measurable includeSpinRotation := by
    have hv : Measurable (fun k : SpinRotation => k.val) := measurable_subtype_coe
    exact hv.subtype_mk
  have hG (c : LorentzSpin) (i : Fin 2) : Measurable (fun k : Fin 2 → SpinRotation =>
      c * includeSpinRotation (k i)) :=
    (measurable_const_mul c).comp (hK.comp (measurable_pi_apply i))
  have hpair := (hG g 0).prodMk (hG h 1)
  have hfm := (mixedLongFactor_measurable a n ρ u v).comp hpair
  have hF : Measurable F := hfm
  change (∫⁻ k, F k ∂μ) ≤ _
  have hint : (∫⁻ k, F ((E k).2) ∂ν) = ∫⁻ k, F k ∂μ := hm.lintegral_comp hF
  rw [← hint]
  have he (k : Fin 3 → SpinRotation) (i : Fin 2) : (E k).2 i = k i.castSucc := by
    change k ((Fin.last 2).succAbove i) = _
    rw [Fin.succAbove_last]
  have hval (k : Fin 3 → SpinRotation) : F ((E k).2) =
      mixedLongFactor a n ρ u v (g * includeSpinRotation (k 0)) (h * includeSpinRotation (k 1)) := by
    dsimp only [F]
    rw [he, he]
    rfl
  simp_rw [hval]
  exact mixedLongFactor_angular a ha ha' n ρ u v hu hv g h

private noncomputable def mixedSquareFrame (b : Fin 2 → UpperPoint) (i : Fin 2) : LorentzSpin :=
  upperFrame (b i).1 (b i).2

private theorem mixedSquareRadial_split (a : ℝ) (b : Fin 2 → UpperPoint) (k : Fin 2 → SpinRotation) :
    mixedSquareRadial a (lorentzArrayCoordinates 2 (b,k)) =
      mixedSquareRadial a (mixedSquareFrame b) := by
  let P (x : Fin 2 → LorentzSpin) := daughterPosition (mixedSquareFill (x, fun _ => x 1))
  let τ (i : Fin 5) : SpinRotation := (![1, k 0, k 1, k 1, k 1] : Fin 5 → SpinRotation) i
  have h (i : Fin 5) : P (lorentzArrayCoordinates 2 (b,k)) i =
      P (mixedSquareFrame b) i * includeSpinRotation (τ i) := by
    fin_cases i
    · simp [P, τ, daughterPosition]
    all_goals rfl
  change completeRadialKernel a (fun i j => relativeRapidity
    (P (lorentzArrayCoordinates 2 (b,k)) i) (P (lorentzArrayCoordinates 2 (b,k)) j)) =
      completeRadialKernel a (fun i j => relativeRapidity (P (mixedSquareFrame b) i)
        (P (mixedSquareFrame b) j))
  simp_rw [h, relativeRapidity_right_compact]

set_option maxHeartbeats 600000 in
theorem mixedSquareLong_weighted (a : ℝ) (ha : 0 ≤ a) (ha' : a < 1)
    (n : ℕ) (ρ : ℝ) (u v : Spinor) (hu : spinorSize u = 1) (hv : spinorSize v = 1) :
    (∫⁻ x : Fin 2 → LorentzSpin, ENNReal.ofReal (mixedSquareRadial a x) *
      mixedLongFactor a n ρ u v (x 0) (x 1) ∂mixedSquarePairVolume) ≤
      (∫⁻ x, ENNReal.ofReal (mixedSquareRadial a x) ∂mixedSquarePairVolume) * mixedLongGain a n := by
  let E := lorentzArrayCoordinates 2
  let μ := Measure.pi (fun _ : Fin 2 => upperCandidateVolume)
  let ν := Measure.pi (fun _ : Fin 2 => spinRotationHaar)
  let w (x : Fin 2 → LorentzSpin) := ENNReal.ofReal (mixedSquareRadial a x)
  let F (x : Fin 2 → LorentzSpin) := w x * mixedLongFactor a n ρ u v (x 0) (x 1)
  have hw : Measurable w := ENNReal.measurable_ofReal.comp (mixedSquareRadial_measurable a)
  have hp : Measurable (fun x : Fin 2 → LorentzSpin => (x 0,x 1)) :=
    (measurable_pi_apply 0).prodMk (measurable_pi_apply 1)
  have hL := (mixedLongFactor_measurable a n ρ u v).comp hp
  have hF : Measurable F := hw.mul hL
  have hm : MeasurePreserving E (μ.prod ν) mixedSquarePairVolume := lorentzArrayCoordinates_measurePreserving 2
  change (∫⁻ x, F x ∂mixedSquarePairVolume) ≤ (∫⁻ x, w x ∂mixedSquarePairVolume) * _
  have hFc : Measurable (fun z => F (E z)) := hF.comp E.measurable
  have hwc : Measurable (fun z => w (E z)) := hw.comp E.measurable
  rw [← hm.lintegral_comp hF, ← hm.lintegral_comp hw,
    lintegral_prod _ hFc.aemeasurable, lintegral_prod _ hwc.aemeasurable]
  have hr (b : Fin 2 → UpperPoint) (k : Fin 2 → SpinRotation) :
      w (E (b,k)) = w (mixedSquareFrame b) := congrArg ENNReal.ofReal (mixedSquareRadial_split a b k)
  simp_rw [hr]
  have hinner (b : Fin 2 → UpperPoint) :
      (∫⁻ k, F (E (b,k)) ∂ν) ≤ w (mixedSquareFrame b) * mixedLongGain a n := by
    let J (k : Fin 2 → SpinRotation) := mixedLongFactor a n ρ u v (E (b,k) 0) (E (b,k) 1)
    have hJ : Measurable J := hL.comp (E.measurable.comp (measurable_const.prodMk measurable_id))
    have he (k : Fin 2 → SpinRotation) : F (E (b,k)) = w (mixedSquareFrame b) * J k :=
      congrArg (· * J k) (hr b k)
    simp_rw [he]
    rw [lintegral_const_mul _ hJ]
    exact mul_le_mul_right (mixedLongFactor_angular_two a ha ha' n ρ u v hu hv
      (mixedSquareFrame b 0) (mixedSquareFrame b 1)) _
  simp_rw [lintegral_const, measure_univ, mul_one]
  have hframe : Measurable mixedSquareFrame := by
    apply measurable_pi_lambda _
    intro i
    exact upperFrame_measurable.comp (measurable_pi_apply i)
  have hW : Measurable (fun x => w (mixedSquareFrame x)) := hw.comp hframe
  exact (lintegral_mono hinner).trans_eq (lintegral_mul_const _ hW)



def mixedSquarePathSector (R : ℝ) : Set (Fin 4 → LorentzSpin) :=
  {z | Real.log 24 ≤ relativeRapidity (z 0) (z 1) ∧
    relativeRapidity (z 1) (z 2) ≤ R ∧ relativeRapidity (z 2) (z 3) ≤ R}

theorem mixedSquarePathSector_measurable (R : ℝ) : MeasurableSet (mixedSquarePathSector R) :=
  ((daughterRelativeRapidity_measurable 0 1) measurableSet_Ici).inter
    ((daughterRelativeRapidity_le_measurable 1 2 R).inter
      (daughterRelativeRapidity_le_measurable 2 3 R))

def mixedSquareShortSlot : Fin 2 → DaughterSlot := ![(2,3),(3,4)]

noncomputable def mixedSquareShortFactor (data : DaughterData) (γ R : ℝ) (i : Fin 2) :
    LorentzSpin → ℝ≥0∞ :=
  let e := mixedSquareShortSlot i
  physicalShortEdge γ R (data.doubledSpin e) (data.outgoing e) (data.incoming e)

noncomputable def mixedSquareConstant (a R : ℝ) : ℝ :=
  physicalWedgeRadialConstant a ^ 7 * Real.exp (a*R)^2 *
    Real.exp (a * (25 * mixedSquareDisplacement R) + 25*a*Real.log 4)

set_option maxHeartbeats 600000 in
theorem mixedSquare_pointwise (data : DaughterData) (γ R a : ℝ) (ha : 0 ≤ a) (ha' : a < 1)
    (hR : 0 ≤ R) (hγ : ∀ i : Fin 2, data.phaseLabel (mixedSquareShortSlot i) =
      γ * (data.doubledSpin (mixedSquareShortSlot i) : ℝ) / 2)
    (x y : MixedSquarePair) (hx : mixedSquareFill (x,y) ∈ mixedSquarePathSector R) :
    ENNReal.ofReal ‖coherentDaughterIntegrand data (mixedSquareFill (x,y))‖ ≤
      ENNReal.ofReal (mixedSquareConstant a R) *
        (ENNReal.ofReal (mixedSquareRadial a x) *
          mixedLongFactor a (data.doubledSpin (1,2)) (data.phaseLabel (1,2))
            (data.outgoing (1,2)) (data.incoming (1,2)) (x 0) (x 1)) *
        relativePathProduct 2 (mixedSquareShortFactor data γ R) (x 1) y := by
  let z := mixedSquareFill (x,y)
  let W (e : DaughterSlot) := ‖daughterWedgeAt data z e‖
  let r (e : DaughterSlot) := relativeRapidity (daughterPosition z e.1) (daughterPosition z e.2)
  let U := Real.exp (a*r (1,2)) * W (1,2)
  let P := W (2,3) * W (3,4)
  let E := Real.exp (a*R)
  let H := Real.exp (a * (25 * mixedSquareDisplacement R) + 25*a*Real.log 4)
  let c := physicalWedgeRadialConstant a
  let S : Finset DaughterSlot := {(1,2),(2,3),(3,4)}
  have hsub : S ⊆ daughterSlots := by decide
  have hlen : 10 - S.card = 7 := by decide
  have hs0 : relativeRapidity (x 1) (y 0) ≤ R := hx.2.1
  have hs1 : relativeRapidity (y 0) (y 1) ≤ R := hx.2.2
  have hL0 : Real.log 24 ≤ relativeRapidity (x 0) (x 1) := hx.1
  have hs0' : r (2,3) ≤ R := hs0
  have hs1' : r (3,4) ≤ R := hs1
  have h0 : Real.exp (a*r (2,3)) ≤ E := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs0' ha)
  have h1 : Real.exp (a*r (3,4)) ≤ E := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs1' ha)
  have hU : 0 ≤ U := mul_nonneg (Real.exp_pos _).le (norm_nonneg _)
  have hP : 0 ≤ P := mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have hRad0 : 0 ≤ physicalDaughterRadial a z := (Real.exp_pos _).le
  have hRad : physicalDaughterRadial a z ≤ H * mixedSquareRadial a x :=
    mixedSquareRadial_replace ha hR x y hs0 hs1
  have hc0 : 0 ≤ c := (Real.exp_pos _).le.trans (le_max_left _ _)
  have hc : 0 ≤ c ^ 7 := pow_nonneg hc0 _
  have hreal : ‖coherentDaughterIntegrand data z‖ ≤
      mixedSquareConstant a R * (mixedSquareRadial a x * U) * P := by
    have h := coherentDaughter_selected_envelope data z S hsub ha ha'
    rw [hlen] at h
    calc
      _ ≤ c ^ 7 * physicalDaughterRadial a z *
          (U * ((Real.exp (a*r (2,3)) * W (2,3)) *
            (Real.exp (a*r (3,4)) * W (3,4)))) := by
        simpa (config := {decide := true}) only [S, Finset.prod_insert, Finset.prod_singleton,
          Finset.mem_insert, Finset.mem_singleton, not_false_eq_true] using h
      _ = c ^ 7 * physicalDaughterRadial a z *
          (Real.exp (a*r (2,3)) * Real.exp (a*r (3,4))) * (U * P) := by
        dsimp only [P]
        ring
      _ ≤ c ^ 7 * (H * mixedSquareRadial a x) * (E*E) * (U * P) := by
        have hE := mul_le_mul h0 h1 (Real.exp_pos _).le (Real.exp_pos _).le
        have hC := mul_le_mul_of_nonneg_left hRad hc
        have hnonneg : 0 ≤ c ^ 7 * (H * mixedSquareRadial a x) :=
          (mul_nonneg hc hRad0).trans hC
        exact mul_le_mul_of_nonneg_right (mul_le_mul hC hE (mul_pos (Real.exp_pos _) (Real.exp_pos _)).le
          hnonneg) (mul_nonneg hU hP)
      _ = _ := by dsimp only [mixedSquareConstant, c, H, E]; ring
  have hL : mixedLongFactor a (data.doubledSpin (1,2)) (data.phaseLabel (1,2))
      (data.outgoing (1,2)) (data.incoming (1,2)) (x 0) (x 1) = ENNReal.ofReal U := by
    unfold mixedLongFactor
    rw [if_pos hL0]
    rfl
  have hS : relativePathProduct 2 (mixedSquareShortFactor data γ R) (x 1) y = ENNReal.ofReal P := by
    have hp0 : (x 1)⁻¹ * y 0 ∈ shortRapidityBall R := hs0
    have hp1 : (y 0)⁻¹ * y 1 ∈ shortRapidityBall R := hs1
    have he0 : mixedSquareShortSlot 0 = (2,3) := rfl
    have he1 : mixedSquareShortSlot 1 = (3,4) := rfl
    have hγ0 : data.phaseLabel (2,3) = γ * (data.doubledSpin (2,3) : ℝ) / 2 := hγ 0
    have hγ1 : data.phaseLabel (3,4) = γ * (data.doubledSpin (3,4) : ℝ) / 2 := hγ 1
    have hP0 : 0 ≤ W (2,3) := norm_nonneg _
    rw [show relativePathProduct 2 (mixedSquareShortFactor data γ R) (x 1) y =
      mixedSquareShortFactor data γ R 0 ((x 1)⁻¹ * y 0) *
        mixedSquareShortFactor data γ R 1 ((y 0)⁻¹ * y 1) by
        simp only [relativePathProduct, mul_one]; rfl]
    simp only [mixedSquareShortFactor, he0, he1, physicalShortEdge, indicator_of_mem hp0,
      indicator_of_mem hp1, ← hγ0, ← hγ1]
    rw [show P = W (2,3) * W (3,4) from rfl, ENNReal.ofReal_mul hP0]
    rfl
  rw [hL, hS]
  have hD : 0 ≤ mixedSquareConstant a R :=
    mul_nonneg (mul_nonneg hc (sq_nonneg _)) (Real.exp_pos _).le
  have hr0 : 0 ≤ mixedSquareRadial a x := (Real.exp_pos _).le
  simpa only [ENNReal.ofReal_mul hD, ENNReal.ofReal_mul hr0,
    ENNReal.ofReal_mul (mul_nonneg hD (mul_nonneg hr0 hU))] using ENNReal.ofReal_le_ofReal hreal


set_option maxHeartbeats 600000 in
/-- The complete daughter integral in the one-long, two-short
square path. The closing wedge is not constrained, and neither
retained Lorentz group variable is bounded. -/
theorem mixedSquare_full_lintegral (γ R η a : ℝ) (hη : 0 < η) (hR : 0 ≤ R)
    (ha : 4/5 < a) (ha' : a < 1) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ data : DaughterData,
      (∀ i : Fin 2, 0 < data.doubledSpin (mixedSquareShortSlot i)) →
      (∀ i : Fin 2, data.phaseLabel (mixedSquareShortSlot i) =
        γ * (data.doubledSpin (mixedSquareShortSlot i) : ℝ) / 2) →
      (∫⁻ z in mixedSquarePathSector R, ENNReal.ofReal ‖coherentDaughterIntegrand data z‖
        ∂daughterGroupVolume) ≤ C *
        (mixedLongGain a (data.doubledSpin (1,2)) *
          ∏ i : Fin 2, ENNReal.ofReal (((data.doubledSpin (mixedSquareShortSlot i) : ℝ) + 2) ^ (-2 + 4*η))) := by
  obtain ⟨B,hB,hs⟩ := physicalShortPath_lintegral_le γ R η hη
  let μ := mixedSquarePairVolume
  let D := ENNReal.ofReal (mixedSquareConstant a R)
  let w (x : MixedSquarePair) := ENNReal.ofReal (mixedSquareRadial a x)
  let M := ∫⁻ x, w x ∂μ
  have hM : M < ⊤ := by
    have h0 (x : MixedSquarePair) : 0 ≤ mixedSquareRadial a x := (Real.exp_pos _).le
    simpa only [M, w, μ, HasFiniteIntegral, ← ofReal_norm, Real.norm_of_nonneg (h0 _)] using
      (mixedSquareRadial_integrable ha).hasFiniteIntegral
  refine ⟨D * (B ^ 2 * M),
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.mul_lt_top (ENNReal.pow_lt_top hB) hM), ?_⟩
  intro data hn hγ
  let e : DaughterSlot := (1,2)
  let J (x : MixedSquarePair) := w x * mixedLongFactor a (data.doubledSpin e)
    (data.phaseLabel e) (data.outgoing e) (data.incoming e) (x 0) (x 1)
  let f := mixedSquareShortFactor data γ R
  let T (z : MixedSquarePair × MixedSquarePair) := relativePathProduct 2 f (z.1 1) z.2
  let P (z : MixedSquarePair × MixedSquarePair) := D * J z.1 * T z
  let W (y : Fin 4 → LorentzSpin) := ENNReal.ofReal ‖coherentDaughterIntegrand data y‖
  let A := (mixedSquarePathSector R).indicator W
  have hA : Measurable A := (ENNReal.measurable_ofReal.comp
    (coherentDaughterIntegrand_measurable data).norm).indicator (mixedSquarePathSector_measurable R)
  have hp (z : MixedSquarePair × MixedSquarePair) :
      A (mixedSquareFill z) ≤ P z := by
    by_cases h : mixedSquareFill z ∈ mixedSquarePathSector R
    · rw [show A (mixedSquareFill z) = W (mixedSquareFill z) from indicator_of_mem h _]
      exact mixedSquare_pointwise data γ R a (by linarith) ha' hR hγ z.1 z.2 h
    · rw [show A (mixedSquareFill z) = 0 from indicator_of_notMem h _]
      exact zero_le _
  have hw : Measurable w := ENNReal.measurable_ofReal.comp (mixedSquareRadial_measurable a)
  have hJ : Measurable J := by
    have hpair : Measurable (fun x : MixedSquarePair => (x 0, x 1)) :=
      (measurable_pi_apply 0).prodMk (measurable_pi_apply 1)
    have hl := (mixedLongFactor_measurable a (data.doubledSpin e) (data.phaseLabel e)
      (data.outgoing e) (data.incoming e)).comp hpair
    have hj := hw.mul hl
    exact hj
  have hf (i : Fin 2) : Measurable (f i) := physicalShortEdge_measurable _ _ _ _ _
  have hpair : Measurable (fun z : MixedSquarePair × MixedSquarePair => (z.1 1, z.2)) :=
    ((measurable_pi_apply 1).comp measurable_fst).prodMk measurable_snd
  have hTv := (relativePathProduct_measurable 2 f hf).comp hpair
  have hT : Measurable T := hTv
  have hfirst : Measurable (fun z : MixedSquarePair × MixedSquarePair => z.1) := measurable_fst
  have hJc := hJ.comp hfirst
  have hPv := (hJc.const_mul D).mul hT
  have hP : Measurable P := hPv
  have hsec : (∫⁻ y in mixedSquarePathSector R, W y ∂daughterGroupVolume) =
      ∫⁻ y, A y ∂daughterGroupVolume :=
    (lintegral_indicator (mixedSquarePathSector_measurable R) W).symm
  refine hsec.le.trans ?_
  have hmap : (∫⁻ z, A (mixedSquareFill z) ∂μ.prod μ) =
      ∫⁻ y, A y ∂daughterGroupVolume := mixedSquareFill_measurePreserving.lintegral_comp hA
  refine hmap.ge.trans ?_
  have hdint : (∫⁻ z, A (mixedSquareFill z) ∂μ.prod μ) ≤
      ∫⁻ z, P z ∂μ.prod μ := lintegral_mono hp
  refine hdint.trans ?_
  rw [lintegral_prod _ hP.aemeasurable]
  let p (i : Fin 2) := ENNReal.ofReal (((data.doubledSpin (mixedSquareShortSlot i) : ℝ) + 2) ^ (-2 + 4*η))
  have hinner (x : MixedSquarePair) :
      (∫⁻ y, P (x,y) ∂μ) ≤ D * J x * (B ^ 2 * ∏ i, p i) := by
    have hTx : Measurable (fun y => T (x,y)) := hT.comp (measurable_const.prodMk measurable_id)
    change (∫⁻ y, D * J x * T (x,y) ∂μ) ≤ _
    rw [lintegral_const_mul _ hTx]
    apply mul_le_mul_right
    have h := hs 2 (fun i => data.doubledSpin (mixedSquareShortSlot i))
      (fun i => data.outgoing (mixedSquareShortSlot i)) (fun i => data.incoming (mixedSquareShortSlot i))
      hn (fun i => data.outgoing_unit _) (fun i => data.incoming_unit _) (x 1)
    change (∫⁻ y, T (x,y) ∂μ) ≤ ∏ i, B * p i at h
    rwa [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h
  refine (lintegral_mono hinner).trans ?_
  rw [lintegral_mul_const _ (hJ.const_mul D), lintegral_const_mul D hJ]
  have hlong : (∫⁻ x, J x ∂μ) ≤ M * mixedLongGain a (data.doubledSpin e) :=
    mixedSquareLong_weighted a (by linarith) ha' _ _ _ _ (data.outgoing_unit e) (data.incoming_unit e)
  refine (mul_le_mul_left (mul_le_mul_right hlong D) _).trans_eq ?_
  change D * (M * mixedLongGain a (data.doubledSpin e)) * (B ^ 2 * ∏ i, p i) =
    D * (B ^ 2 * M) * (mixedLongGain a (data.doubledSpin e) * ∏ i, p i)
  ac_rfl

/-- Four binary marks, listed in cyclic order. Either all are short,
two opposite edges are long, or a rotation starts with a long edge
followed by two short edges. The unselected closing edge is free. -/
theorem squareMarking_classification : ∀ a b c d : Bool,
    (a = false ∧ b = false ∧ c = false ∧ d = false) ∨
      ((a = true ∧ c = true) ∨ (b = true ∧ d = true)) ∨
      ((a = true ∧ b = false ∧ c = false) ∨
        (b = true ∧ c = false ∧ d = false) ∨
        (c = true ∧ d = false ∧ a = false) ∨
        (d = true ∧ a = false ∧ b = false)) := by decide

/-- Two opposite long links cover all four angular variables,
even if the other two cycle edges are short. -/
def squareOppositeLongSelection : LongSelection where
  slot := ![some (1,2),some (1,2),some (3,4),some (3,4)]
  incident := by decide

theorem squareOppositeLongSelection_weight (data : DaughterData) :
    (∏ i, squareOppositeLongSelection.weight data i) =
      (8/((data.doubledSpin (1,2) : ℝ)+2))^2 *
        (8/((data.doubledSpin (3,4) : ℝ)+2))^2 := by
  simp only [Fin.prod_univ_succ, Fin.prod_univ_zero, LongSelection.weight,
    squareOppositeLongSelection, Matrix.cons_val_zero, Matrix.cons_val_succ,
    Option.elim_some, mul_one, pow_two]
  ring

theorem squareOppositeLongSelection_of_long (x : Fin 4 → LorentzSpin)
    (h01 : Real.log 24 ≤ relativeRapidity (x 0) (x 1))
    (h23 : Real.log 24 ≤ relativeRapidity (x 2) (x 3)) :
    x ∈ squareOppositeLongSelection.groupSector := by
  rw [LongSelection.groupSector_iff_actual]
  intro i e he
  fin_cases i
  · have h : (1,2) = e := Option.some.inj he
    subst e
    exact h01
  · have h : (1,2) = e := Option.some.inj he
    subst e
    exact h01
  · have h : (3,4) = e := Option.some.inj he
    subst e
    exact h23
  · have h : (3,4) = e := Option.some.inj he
    subst e
    exact h23

end SpinSummability.GrowingCut
