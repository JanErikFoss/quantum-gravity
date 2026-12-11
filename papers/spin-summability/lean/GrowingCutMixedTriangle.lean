import GrowingCutPhysicalThickening
import GrowingCutShortTriangle
import GrowingCutLongSelection

/-!
# The mixed triangle daughter

One physical wedge uses both long endpoint estimates. A short leaf
is integrated in its actual relative group, while bounded
displacement is used only on the common radial majorant.
-/
namespace SpinSummability.GrowingCut
open MeasureTheory Set
open scoped ENNReal

noncomputable def mixedLongFactor (a : ℝ) (n : ℕ) (ρ : ℝ) (u v : Spinor)
    (g h : LorentzSpin) : ℝ≥0∞ :=
  if Real.log 24 ≤ relativeRapidity g h then
    ENNReal.ofReal (Real.exp (a * relativeRapidity g h) *
      ‖coherentLorentzWedge n ρ (g⁻¹ * h) u v‖)
  else 0

theorem mixedLongFactor_measurable (a : ℝ) (n : ℕ) (ρ : ℝ) (u v : Spinor) :
    Measurable (fun p : LorentzSpin × LorentzSpin => mixedLongFactor a n ρ u v p.1 p.2) := by
  let G (p : LorentzSpin × LorentzSpin) := p.1⁻¹ * p.2
  have hG : Measurable G := measurable_fst.inv.mul measurable_snd
  have hb : Measurable (fun g : LorentzSpin => (g, (u, v))) :=
    measurable_id.prodMk measurable_const
  have hW := ((coherentLorentzWedge_joint_measurable n ρ).comp hb).comp hG
  have hd := Real.continuous_exp.measurable.comp (relativeRapidity_measurable.const_mul a)
  have hprod := ENNReal.measurable_ofReal.comp (hd.mul hW.norm)
  have hs : MeasurableSet {p : LorentzSpin × LorentzSpin | Real.log 24 ≤ relativeRapidity p.1 p.2} :=
    relativeRapidity_measurable measurableSet_Ici
  exact Measurable.ite hs hprod measurable_const

private theorem mean_longEndpoint_ofReal (axis : SpinRotation) {z : Spinor}
    (hz : spinorSize z = 1) (n : ℕ) {q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1/2) :
    (∫⁻ k, ENNReal.ofReal (endpointBound n (‖(spinRotate axis (spinRotate
        (spinRotationDual k) z)).1‖ ^ 2) q) ∂spinRotationHaar) ≤
      ENNReal.ofReal (8 / ((n : ℝ) + 2)) := by
  obtain ⟨hi, hb⟩ := spinRotate_haar_dual_long_endpoint axis hz n hq hq'
  rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ => Real.sqrt_nonneg _)]
  exact ENNReal.ofReal_le_ofReal hb

noncomputable def mixedLongGain (a : ℝ) (n : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal (4 / (1-a)) * ENNReal.ofReal (8 / ((n : ℝ) + 2)) ^ 2

set_option maxHeartbeats 600000 in
/-- Both long-endpoint gains survive at fixed, arbitrarily large
base boosts. The third compact coordinate is unused. -/
theorem mixedLongFactor_angular (a : ℝ) (ha : 0 ≤ a) (ha' : a < 1)
    (n : ℕ) (ρ : ℝ) (u v : Spinor) (hu : spinorSize u = 1) (hv : spinorSize v = 1)
    (g h : LorentzSpin) :
    (∫⁻ k : Fin 3 → SpinRotation,
      mixedLongFactor a n ρ u v (g * includeSpinRotation (k 0)) (h * includeSpinRotation (k 1))
      ∂Measure.pi (fun _ : Fin 3 => spinRotationHaar)) ≤ mixedLongGain a n := by
  let r := relativeRapidity g h
  let q := 12 * Real.exp (-r)
  have hr (k : Fin 3 → SpinRotation) :
      relativeRapidity (g * includeSpinRotation (k 0)) (h * includeSpinRotation (k 1)) = r :=
    relativeRapidity_right_compact g h (k 0) (k 1)
  by_cases hlong : Real.log 24 ≤ r
  · obtain ⟨α, β, hb⟩ := coherentLorentzWedge_long_le n ρ (g⁻¹ * h) ha ha' hlong
    let L (k : SpinRotation) := endpointBound n
      (‖(spinRotate (spinRotationTranspose α) (spinRotate (spinRotationDual k) v)).1‖ ^ 2) q
    let U (k : SpinRotation) := endpointBound n
      (‖(spinRotate (spinRotationTranspose β⁻¹) (spinRotate (spinRotationDual k) u)).1‖ ^ 2) q
    let c : ℝ := 4 / (1-a)
    have hc : 0 ≤ c := div_nonneg (by norm_num) (sub_nonneg.mpr ha'.le)
    have hq := longDamping_mem r hlong
    have hL := mean_longEndpoint_ofReal (spinRotationTranspose α) hv n hq.1 hq.2
    have hU := mean_longEndpoint_ofReal (spinRotationTranspose β⁻¹) hu n hq.1 hq.2
    have hendpoint (axis : SpinRotation) (z : Spinor) : Measurable (fun k : SpinRotation =>
        ENNReal.ofReal (endpointBound n (‖(spinRotate axis (spinRotate (spinRotationDual k) z)).1‖ ^ 2) q)) := by
      have hz := (spinRotate_fixed_rotation_measurable axis).comp
        ((spinRotate_fixed_spinor_measurable z).comp spinRotationDual_measurable)
      have hp := (measurable_fst.comp hz).norm.pow_const 2
      exact ENNReal.measurable_ofReal.comp
        (Real.continuous_sqrt.measurable.comp
          (((measurable_const.sub hp).add (hp.mul_const q)).pow_const n |>.add
            ((hp.add ((measurable_const.sub hp).mul_const q)).pow_const n)))
    have hLmeas : Measurable (fun k => ENNReal.ofReal (L k)) := hendpoint _ _
    have hUmeas : Measurable (fun k => ENNReal.ofReal (U k)) := hendpoint _ _
    let f : Fin 3 → SpinRotation → ℝ≥0∞ :=
      ![fun k => ENNReal.ofReal (L k), fun k => ENNReal.ofReal (U k), fun _ => 1]
    have hf (i : Fin 3) : Measurable (f i) := by
      fin_cases i
      · exact hLmeas
      · exact hUmeas
      · exact measurable_const
    have hp (k : Fin 3 → SpinRotation) :
        mixedLongFactor a n ρ u v (g * includeSpinRotation (k 0)) (h * includeSpinRotation (k 1)) ≤
          ENNReal.ofReal c * ∏ i, f i (k i) := by
      have hb' := hb (spinRotate (spinRotationDual (k 1)) u)
        (spinRotate (spinRotationDual (k 0)) v)
        ((spinRotate_size _ _).trans hu) ((spinRotate_size _ _).trans hv)
      simp only [mixedLongFactor, hr, if_pos hlong, coherentLorentzWedge_relative_split]
      calc
        _ ≤ ENNReal.ofReal (Real.exp (a * r) * ((c * Real.exp (-a*r)) * U (k 1) * L (k 0))) :=
          ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hb' (Real.exp_pos _).le)
        _ = _ := by
          have hex : Real.exp (a * r) * Real.exp (-a*r) = 1 := by
            rw [← Real.exp_add, show a*r + -a*r = 0 by ring, Real.exp_zero]
          rw [show Real.exp (a * r) * ((c * Real.exp (-a*r)) * U (k 1) * L (k 0)) =
            c * (L (k 0) * U (k 1)) by
              calc
                _ = (Real.exp (a*r) * Real.exp (-a*r)) * (c * (L (k 0) * U (k 1))) := by ring
                _ = _ := by rw [hex, one_mul]]
          have hL0 : 0 ≤ L (k 0) := Real.sqrt_nonneg _
          rw [ENNReal.ofReal_mul hc, ENNReal.ofReal_mul hL0]
          simp [Fin.prod_univ_succ, f]
    have hprod : Measurable (fun k : Fin 3 → SpinRotation => ∏ i, f i (k i)) :=
      Finset.measurable_prod _ fun i _ => (hf i).comp (measurable_pi_apply i)
    refine (lintegral_mono hp).trans ?_
    rw [lintegral_const_mul _ hprod, lintegral_fin_coordinate_prod _ _ f hf]
    change _ ≤ ENNReal.ofReal c * _
    apply mul_le_mul_right
    simp only [Fin.prod_univ_succ, Fin.prod_univ_zero, f, Matrix.cons_val_zero,
      Matrix.cons_val_succ, lintegral_const, measure_univ, mul_one, pow_two]
    exact mul_le_mul' hL hU
  · simp only [mixedLongFactor, hr, if_neg hlong, lintegral_zero, zero_le]


noncomputable def mixedTriangleRadial (a : ℝ) (x : Fin 3 → LorentzSpin) : ℝ :=
  physicalDaughterRadial a ((2 : Fin 4).insertNth (x 1) x)

theorem mixedTriangleRadial_integrable {a : ℝ} (ha : 4/5 < a) :
    Integrable (mixedTriangleRadial a) threeGroupVolume :=
  oneLeafCollapsedRadial_integrable 2 1 ha

theorem mixedTriangleRadial_measurable (a : ℝ) : Measurable (mixedTriangleRadial a) := by
  apply lorentzCompleteRadial_measurable a
    (fun (x : Fin 3 → LorentzSpin) => daughterPosition ((2 : Fin 4).insertNth (x 1) x))
  intro i
  fin_cases i
  · exact measurable_const
  · exact measurable_pi_apply (0 : Fin 3)
  · exact measurable_pi_apply (1 : Fin 3)
  · exact measurable_pi_apply (1 : Fin 3)
  · exact measurable_pi_apply (2 : Fin 3)

private noncomputable def mixedTriangleFrame (b : Fin 3 → UpperPoint) (i : Fin 3) : LorentzSpin :=
  upperFrame (b i).1 (b i).2

private theorem mixedTriangleRadial_split (a : ℝ) (b : Fin 3 → UpperPoint) (k : Fin 3 → SpinRotation) :
    mixedTriangleRadial a (lorentzArrayCoordinates 3 (b,k)) =
      mixedTriangleRadial a (mixedTriangleFrame b) := by
  let P (x : Fin 3 → LorentzSpin) := daughterPosition ((2 : Fin 4).insertNth (x 1) x)
  let τ (i : Fin 5) : SpinRotation := (![1, k 0, k 1, k 1, k 2] : Fin 5 → SpinRotation) i
  have h (i : Fin 5) : P (lorentzArrayCoordinates 3 (b,k)) i =
      P (mixedTriangleFrame b) i * includeSpinRotation (τ i) := by
    fin_cases i
    · simp [P, τ, daughterPosition]
    all_goals rfl
  change completeRadialKernel a (fun i j => relativeRapidity
    (P (lorentzArrayCoordinates 3 (b,k)) i) (P (lorentzArrayCoordinates 3 (b,k)) j)) =
      completeRadialKernel a (fun i j => relativeRapidity (P (mixedTriangleFrame b) i)
        (P (mixedTriangleFrame b) j))
  simp_rw [h, relativeRapidity_right_compact]

set_option maxHeartbeats 600000 in
theorem mixedTriangleLong_weighted (a : ℝ) (ha : 0 ≤ a) (ha' : a < 1)
    (n : ℕ) (ρ : ℝ) (u v : Spinor) (hu : spinorSize u = 1) (hv : spinorSize v = 1) :
    (∫⁻ x : Fin 3 → LorentzSpin, ENNReal.ofReal (mixedTriangleRadial a x) *
      mixedLongFactor a n ρ u v (x 0) (x 1) ∂threeGroupVolume) ≤
      (∫⁻ x, ENNReal.ofReal (mixedTriangleRadial a x) ∂threeGroupVolume) * mixedLongGain a n := by
  let E := lorentzArrayCoordinates 3
  let μ := Measure.pi (fun _ : Fin 3 => upperCandidateVolume)
  let ν := Measure.pi (fun _ : Fin 3 => spinRotationHaar)
  let w (x : Fin 3 → LorentzSpin) := ENNReal.ofReal (mixedTriangleRadial a x)
  let F (x : Fin 3 → LorentzSpin) := w x * mixedLongFactor a n ρ u v (x 0) (x 1)
  have hw : Measurable w := ENNReal.measurable_ofReal.comp (mixedTriangleRadial_measurable a)
  have hp : Measurable (fun x : Fin 3 → LorentzSpin => (x 0,x 1)) :=
    (measurable_pi_apply 0).prodMk (measurable_pi_apply 1)
  have hL := (mixedLongFactor_measurable a n ρ u v).comp hp
  have hF : Measurable F := hw.mul hL
  have hm : MeasurePreserving E (μ.prod ν) threeGroupVolume := lorentzArrayCoordinates_measurePreserving 3
  change (∫⁻ x, F x ∂threeGroupVolume) ≤ (∫⁻ x, w x ∂threeGroupVolume) * _
  have hFc : Measurable (fun z => F (E z)) := hF.comp E.measurable
  have hwc : Measurable (fun z => w (E z)) := hw.comp E.measurable
  rw [← hm.lintegral_comp hF, ← hm.lintegral_comp hw,
    lintegral_prod _ hFc.aemeasurable, lintegral_prod _ hwc.aemeasurable]
  have hr (b : Fin 3 → UpperPoint) (k : Fin 3 → SpinRotation) :
      w (E (b,k)) = w (mixedTriangleFrame b) := congrArg ENNReal.ofReal (mixedTriangleRadial_split a b k)
  simp_rw [hr]
  have hinner (b : Fin 3 → UpperPoint) :
      (∫⁻ k, F (E (b,k)) ∂ν) ≤ w (mixedTriangleFrame b) * mixedLongGain a n := by
    let J (k : Fin 3 → SpinRotation) := mixedLongFactor a n ρ u v (E (b,k) 0) (E (b,k) 1)
    have hJ : Measurable J := hL.comp (E.measurable.comp (measurable_const.prodMk measurable_id))
    have he (k : Fin 3 → SpinRotation) : F (E (b,k)) = w (mixedTriangleFrame b) * J k :=
      congrArg (· * J k) (hr b k)
    simp_rw [he]
    rw [lintegral_const_mul _ hJ]
    exact mul_le_mul_right (mixedLongFactor_angular a ha ha' n ρ u v hu hv
      (mixedTriangleFrame b 0) (mixedTriangleFrame b 1)) _
  simp_rw [lintegral_const, measure_univ, mul_one]
  have hframe : Measurable mixedTriangleFrame := by
    apply measurable_pi_lambda _
    intro i
    exact upperFrame_measurable.comp (measurable_pi_apply i)
  have hW : Measurable (fun x => w (mixedTriangleFrame x)) := hw.comp hframe
  exact (lintegral_mono hinner).trans_eq (lintegral_mul_const _ hW)


def mixedTriangleSector (R : ℝ) : Set (Fin 4 → LorentzSpin) :=
  {x | Real.log 24 ≤ relativeRapidity (x 0) (x 1) ∧ relativeRapidity (x 1) (x 2) ≤ R}

theorem mixedTriangleSector_measurable (R : ℝ) : MeasurableSet (mixedTriangleSector R) :=
  ((daughterRelativeRapidity_measurable 0 1) measurableSet_Ici).inter
    (daughterRelativeRapidity_le_measurable 1 2 R)

noncomputable def mixedTriangleConstant (a R : ℝ) : ℝ :=
  physicalWedgeRadialConstant a ^ 8 * Real.exp (a * R) *
    Real.exp (a * (25 * R) + 25 * a * Real.log 4)

private theorem radial_eq_prod (a : ℝ) (x : Fin 4 → LorentzSpin) :
    physicalDaughterRadial a x = ∏ e ∈ daughterSlots,
      Real.exp (-a * relativeRapidity (daughterPosition x e.1) (daughterPosition x e.2)) := by
  rw [← Real.exp_sum]
  unfold physicalDaughterRadial completeRadialKernel
  congr 1
  rw [← Finset.mul_sum, ← daughterSlots_twice_sum _
    (fun i j => relativeRapidity_symm (daughterPosition x i) (daughterPosition x j))
    (fun i => relativeRapidity_self _)]
  ring

set_option maxHeartbeats 600000 in
theorem mixedTriangle_pointwise (data : DaughterData) (γ R a : ℝ) (ha : 0 ≤ a) (ha' : a < 1)
    (hR : 0 ≤ R) (hγ : data.phaseLabel (2,3) = γ * (data.doubledSpin (2,3) : ℝ) / 2)
    (x : Fin 3 → LorentzSpin) (child : LorentzSpin)
    (hlong : Real.log 24 ≤ relativeRapidity (x 0) (x 1))
    (hshort : child ∈ centeredShortRapidityBall (x 1) R) :
    ENNReal.ofReal ‖coherentDaughterIntegrand data ((2 : Fin 4).insertNth child x)‖ ≤
      ENNReal.ofReal (mixedTriangleConstant a R) *
        (ENNReal.ofReal (mixedTriangleRadial a x) *
          mixedLongFactor a (data.doubledSpin (1,2)) (data.phaseLabel (1,2))
            (data.outgoing (1,2)) (data.incoming (1,2)) (x 0) (x 1)) *
        triangleShortFactor data γ R 1 ((x 1)⁻¹ * child) := by
  let y := @Fin.insertNth 3 (fun _ => LorentzSpin) 2 child x
  let l : DaughterSlot := (1,2)
  let s : DaughterSlot := (2,3)
  let I := (daughterSlots.erase l).erase s
  let r (e : DaughterSlot) := relativeRapidity (daughterPosition y e.1) (daughterPosition y e.2)
  let W (e : DaughterSlot) := ‖coherentLorentzWedge (data.doubledSpin e) (data.phaseLabel e)
    ((daughterPosition y e.1)⁻¹ * daughterPosition y e.2) (data.outgoing e) (data.incoming e)‖
  let c := physicalWedgeRadialConstant a
  have hWL (e : DaughterSlot) : W e ≤ c * Real.exp (-a * r e) :=
    coherentLorentzWedge_radial_le _ _ _ _ _ (data.outgoing_unit e) (data.incoming_unit e) ha ha'
  have hl : l ∈ daughterSlots := by decide
  have hs : s ∈ daughterSlots.erase l := by decide
  have hc : I.card = 8 := by decide
  have hprod (f : DaughterSlot → ℝ) :
      (∏ e ∈ daughterSlots, f e) = (∏ e ∈ I, f e) * f s * f l := by
    exact (Finset.prod_erase_mul _ f hl).symm.trans
      (congrArg (· * f l) (Finset.prod_erase_mul _ f hs).symm)
  have hrem : (∏ e ∈ I, W e) ≤ c ^ 8 * ∏ e ∈ I, Real.exp (-a * r e) := by
    calc
      _ ≤ ∏ e ∈ I, c * Real.exp (-a * r e) :=
        Finset.prod_le_prod (fun e _ => norm_nonneg _) (fun e _ => hWL e)
      _ = _ := by rw [Finset.prod_mul_distrib, Finset.prod_const, hc]
  have hradial : (∏ e ∈ I, Real.exp (-a * r e)) =
      physicalDaughterRadial a y * Real.exp (a * r s) * Real.exp (a * r l) := by
    rw [radial_eq_prod, hprod]
    change _ = (∏ e ∈ I, Real.exp (-a * r e)) * Real.exp (-a*r s) * Real.exp (-a*r l) *
      Real.exp (a*r s) * Real.exp (a*r l)
    have hcancel (z : ℝ) : Real.exp (-a*z) * Real.exp (a*z) = 1 := by
      rw [← Real.exp_add, show -a*z + a*z = 0 by ring, Real.exp_zero]
    calc
      _ = (∏ e ∈ I, Real.exp (-a * r e)) *
        (Real.exp (-a*r s) * Real.exp (a*r s)) * (Real.exp (-a*r l) * Real.exp (a*r l)) := by
          rw [hcancel, hcancel, mul_one, mul_one]
      _ = _ := by ring
  have hnorm : ‖coherentDaughterIntegrand data y‖ = (∏ e ∈ I, W e) * W s * W l := by
    unfold coherentDaughterIntegrand
    rw [norm_prod]
    exact hprod W
  have hsr : r s ≤ R := hshort
  have hexp : Real.exp (a * r s) ≤ Real.exp (a * R) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hsr ha)
  have hcRad : physicalDaughterRadial a y ≤
      Real.exp (a * (25 * R) + 25 * a * Real.log 4) * mixedTriangleRadial a x :=
    oneLeafPhysicalRadial_le 2 1 x child ha hR hshort
  have hp : 0 ≤ physicalDaughterRadial a y := (Real.exp_pos _).le
  let U := Real.exp (a * r l) * W l
  have hU : 0 ≤ U := mul_nonneg (Real.exp_pos _).le (norm_nonneg _)
  have h0 : ‖coherentDaughterIntegrand data y‖ ≤
      mixedTriangleConstant a R * (mixedTriangleRadial a x * U) * W s := by
    calc
      _ ≤ (c ^ 8 * ∏ e ∈ I, Real.exp (-a * r e)) * W s * W l := by
        rw [hnorm]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hrem (norm_nonneg _)) (norm_nonneg _)
      _ = (c ^ 8 * Real.exp (a * r s)) * physicalDaughterRadial a y * U * W s := by
        rw [hradial]
        dsimp only [U]
        ring
      _ ≤ (c ^ 8 * Real.exp (a * R)) *
          (Real.exp (a * (25 * R) + 25 * a * Real.log 4) * mixedTriangleRadial a x) * U * W s := by
        have hc0 : 0 ≤ c ^ 8 := by positivity
        have hC0 : 0 ≤ c ^ 8 * Real.exp (a*R) := mul_nonneg hc0 (Real.exp_pos _).le
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul (mul_le_mul_of_nonneg_left hexp hc0) hcRad hp hC0) hU) (norm_nonneg _)
      _ = _ := by dsimp only [mixedTriangleConstant, c]; ring
  have hL : mixedLongFactor a (data.doubledSpin l) (data.phaseLabel l)
      (data.outgoing l) (data.incoming l) (x 0) (x 1) = ENNReal.ofReal U := by
    unfold mixedLongFactor
    rw [if_pos hlong]
    rfl
  have hS : triangleShortFactor data γ R 1 ((x 1)⁻¹ * child) = ENNReal.ofReal (W s) := by
    have hslot : triangleShortSlot 1 = (2,3) := rfl
    have hh : (x 1)⁻¹ * child ∈ shortRapidityBall R := hshort
    simp only [triangleShortFactor, hslot, physicalShortEdge, indicator_of_mem hh, ← hγ]
    rfl
  change ENNReal.ofReal ‖coherentDaughterIntegrand data y‖ ≤ ENNReal.ofReal (mixedTriangleConstant a R) *
    (ENNReal.ofReal (mixedTriangleRadial a x) * mixedLongFactor a (data.doubledSpin l)
      (data.phaseLabel l) (data.outgoing l) (data.incoming l) (x 0) (x 1)) * _
  rw [hL, hS]
  have hd : 0 ≤ mixedTriangleConstant a R := by unfold mixedTriangleConstant; positivity
  have hr0 : 0 ≤ mixedTriangleRadial a x := (Real.exp_pos _).le
  simpa only [ENNReal.ofReal_mul hd, ENNReal.ofReal_mul hr0, ENNReal.ofReal_mul (mul_nonneg hd (mul_nonneg hr0 hU))]
    using ENNReal.ofReal_le_ofReal h0


set_option maxHeartbeats 600000 in
/-- The actual four-group daughter bound when edge (1,2) is
long and edge (2,3) is short. There is no assumption on the
closing edge. The separate powers are the two long endpoints
and the integrated short leaf. -/
theorem mixedTriangle_full_lintegral (γ R η a : ℝ) (hη : 0 < η) (hR : 0 ≤ R)
    (ha : 4/5 < a) (ha' : a < 1) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ data : DaughterData, 0 < data.doubledSpin (2,3) →
      data.phaseLabel (2,3) = γ * (data.doubledSpin (2,3) : ℝ) / 2 →
      (∫⁻ y in mixedTriangleSector R, ENNReal.ofReal ‖coherentDaughterIntegrand data y‖
        ∂daughterGroupVolume) ≤ C *
        (mixedLongGain a (data.doubledSpin (1,2)) *
          ENNReal.ofReal (((data.doubledSpin (2,3) : ℝ) + 2) ^ (-2 + 4*η))) := by
  obtain ⟨B, hB, hs⟩ := coherentLorentzWedge_short_relative_lintegral γ R η hη
  let μ := threeGroupVolume
  let ν := Measure.pi (fun _ : Fin 1 => lorentzChartHaar)
  let D := ENNReal.ofReal (mixedTriangleConstant a R)
  let w (x : Fin 3 → LorentzSpin) := ENNReal.ofReal (mixedTriangleRadial a x)
  let M := ∫⁻ x, w x ∂μ
  have hM : M < ⊤ := by
    have h0 (x : Fin 3 → LorentzSpin) : 0 ≤ mixedTriangleRadial a x := (Real.exp_pos _).le
    simpa only [M, w, μ, HasFiniteIntegral, ← ofReal_norm, Real.norm_of_nonneg (h0 _)] using
      (mixedTriangleRadial_integrable ha).hasFiniteIntegral
  refine ⟨D * (B * M),
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.mul_lt_top hB hM), ?_⟩
  intro data hn hγ
  let e : DaughterSlot := (1,2)
  let s : DaughterSlot := (2,3)
  let J (x : Fin 3 → LorentzSpin) := w x * mixedLongFactor a (data.doubledSpin e)
    (data.phaseLabel e) (data.outgoing e) (data.incoming e) (x 0) (x 1)
  let T (z : (Fin 3 → LorentzSpin) × (Fin 1 → LorentzSpin)) :=
    triangleShortFactor data γ R 1 ((z.1 1)⁻¹ * z.2 0)
  let P (z : (Fin 3 → LorentzSpin) × (Fin 1 → LorentzSpin)) := D * J z.1 * T z
  let A := (mixedTriangleSector R).indicator
    (fun y => ENNReal.ofReal ‖coherentDaughterIntegrand data y‖)
  have hA : Measurable A := (ENNReal.measurable_ofReal.comp
    (coherentDaughterIntegrand_measurable data).norm).indicator (mixedTriangleSector_measurable R)
  have hp (x : Fin 3 → LorentzSpin) (y : Fin 1 → LorentzSpin) :
      A (insertChildGroup 2 (x,y)) ≤ P (x,y) := by
    by_cases h : insertChildGroup 2 (x,y) ∈ mixedTriangleSector R
    · rw [show A (insertChildGroup 2 (x,y)) =
        ENNReal.ofReal ‖coherentDaughterIntegrand data (insertChildGroup 2 (x,y))‖ from indicator_of_mem h _]
      exact mixedTriangle_pointwise data γ R a (by linarith) ha' hR hγ x (y 0) h.1 h.2
    · rw [show A (insertChildGroup 2 (x,y)) = 0 from indicator_of_notMem h _]
      exact zero_le _
  have hw : Measurable w := ENNReal.measurable_ofReal.comp (mixedTriangleRadial_measurable a)
  have hJ : Measurable J := by
    have hpair : Measurable (fun x : Fin 3 → LorentzSpin => (x 0, x 1)) :=
      (measurable_pi_apply 0).prodMk (measurable_pi_apply 1)
    have hl := (mixedLongFactor_measurable a (data.doubledSpin e) (data.phaseLabel e)
      (data.outgoing e) (data.incoming e)).comp hpair
    have hj := hw.mul hl
    exact hj
  have hT : Measurable T := by
    have h1 : Measurable (fun z : (Fin 3 → LorentzSpin) × (Fin 1 → LorentzSpin) => z.1 1) :=
      (measurable_pi_apply 1).comp measurable_fst
    have h0 : Measurable (fun z : (Fin 3 → LorentzSpin) × (Fin 1 → LorentzSpin) => z.2 0) :=
      (measurable_pi_apply 0).comp measurable_snd
    exact (triangleShortFactor_measurable data γ R 1).comp (h1.inv.mul h0)
  have hP : Measurable P := (hJ.comp measurable_fst |>.const_mul D).mul hT
  have hE := insertChildGroup_measurePreserving 2
  let f (y : Fin 4 → LorentzSpin) := ENNReal.ofReal ‖coherentDaughterIntegrand data y‖
  have hsec : (∫⁻ y in mixedTriangleSector R, f y ∂daughterGroupVolume) =
      ∫⁻ y, A y ∂daughterGroupVolume :=
    (lintegral_indicator (mixedTriangleSector_measurable R) f).symm
  refine hsec.le.trans ?_
  have hmap : (∫⁻ z, A (insertChildGroup 2 z) ∂μ.prod ν) =
      ∫⁻ y, A y ∂daughterGroupVolume := hE.lintegral_comp hA
  refine hmap.ge.trans ?_
  have hdom (z : (Fin 3 → LorentzSpin) × (Fin 1 → LorentzSpin)) :
      A (insertChildGroup 2 z) ≤ P z := hp z.1 z.2
  have hdint : (∫⁻ z, A (insertChildGroup 2 z) ∂μ.prod ν) ≤
      ∫⁻ z, P z ∂μ.prod ν := lintegral_mono hdom
  refine hdint.trans ?_
  rw [lintegral_prod _ hP.aemeasurable]
  let p := ENNReal.ofReal (((data.doubledSpin s : ℝ) + 2) ^ (-2 + 4 * η))
  have hinner (x : Fin 3 → LorentzSpin) :
      (∫⁻ y, P (x,y) ∂ν) ≤ D * J x * (B * p) := by
    let H (g : LorentzSpin) := triangleShortFactor data γ R 1 ((x 1)⁻¹ * g)
    have hH : Measurable H :=
      (triangleShortFactor_measurable data γ R 1).comp (measurable_const_mul _)
    have hproj := measurePreserving_funUnique lorentzChartHaar (Fin 1)
    have hcalc : (∫⁻ y, T (x,y) ∂ν) = ∫⁻ g, H g ∂lorentzChartHaar :=
      hproj.lintegral_comp hH
    have hshort : (∫⁻ g, H g ∂lorentzChartHaar) ≤ B * p := by
      let S := centeredShortRapidityBall (x 1) R
      have hi (g : LorentzSpin) : H g = S.indicator (fun g =>
          ENNReal.ofReal ‖coherentLorentzWedge (data.doubledSpin s) (γ * (data.doubledSpin s : ℝ) / 2)
            ((x 1)⁻¹ * g) (data.outgoing s) (data.incoming s)‖) g := by
        by_cases hg : g ∈ S
        · have hh : (x 1)⁻¹ * g ∈ shortRapidityBall R := hg
          simp only [H, triangleShortFactor, physicalShortEdge, indicator_of_mem hg, indicator_of_mem hh]
          rfl
        · have hh : (x 1)⁻¹ * g ∉ shortRapidityBall R := hg
          simp only [H, triangleShortFactor, physicalShortEdge, indicator_of_notMem hg,
            indicator_of_notMem hh]
      simp_rw [hi]
      rw [lintegral_indicator (centeredShortRapidityBall_measurable _ _)]
      exact hs (data.doubledSpin s) hn (x 1) (data.outgoing s) (data.incoming s)
        (data.outgoing_unit s) (data.incoming_unit s)
    change (∫⁻ y, D * J x * T (x,y) ∂ν) ≤ _
    have hTx : Measurable (fun y => T (x,y)) :=
      hT.comp (measurable_const.prodMk measurable_id)
    rw [lintegral_const_mul _ hTx, hcalc]
    exact mul_le_mul_right hshort _
  refine (lintegral_mono hinner).trans ?_
  rw [lintegral_mul_const _ (hJ.const_mul D), lintegral_const_mul D hJ]
  have hlong : (∫⁻ x, J x ∂μ) ≤ M * mixedLongGain a (data.doubledSpin e) :=
    mixedTriangleLong_weighted a (by linarith) ha' _ _ _ _ (data.outgoing_unit e) (data.incoming_unit e)
  refine (mul_le_mul_left (mul_le_mul_right hlong D) _).trans_eq ?_
  change D * (M * mixedLongGain a (data.doubledSpin e)) * (B * p) =
    D * (B * M) * (mixedLongGain a (data.doubledSpin e) * p)
  ac_rfl

end SpinSummability.GrowingCut
