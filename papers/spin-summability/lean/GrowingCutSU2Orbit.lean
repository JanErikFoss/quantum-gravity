import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Topology.Compactification.OnePoint.ProjectiveLine
import GrowingCutProjectiveRotation
import GrowingCutOrbitMeasure
import GrowingCutLong

/-! The action of the actual special unitary matrices on the complex projective line. -/
namespace SpinSummability.GrowingCut

open Complex Matrix Set MeasureTheory
open scoped Matrix OnePoint

abbrev SpinRotation := Matrix.specialUnitaryGroup (Fin 2) ℂ
abbrev SpinRay := OnePoint ℂ

local instance : MeasurableSpace (Matrix (Fin 2) (Fin 2) ℂ) :=
  inferInstanceAs (MeasurableSpace (Fin 2 → Fin 2 → ℂ))
instance spinRotationMeasurableSpace : MeasurableSpace SpinRotation :=
  MeasurableSpace.comap Subtype.val inferInstance

instance spinRayMeasurableSpace : MeasurableSpace SpinRay := borel SpinRay
instance spinRayBorelSpace : BorelSpace SpinRay := ⟨rfl⟩

def spinRotationGL : SpinRotation →* GL (Fin 2) ℂ :=
  Matrix.SpecialLinearGroup.toGL.comp {
    toFun := fun g => ⟨g.val, g.prop.2⟩
    map_one' := rfl
    map_mul' := fun _ _ => rfl }

noncomputable instance : MulAction SpinRotation SpinRay :=
  MulAction.compHom SpinRay spinRotationGL

def spinRotationOf (a b : ℂ) (hab : normSq a + normSq b = 1) : SpinRotation := by
  refine ⟨!![a,b; -(starRingEnd ℂ b), starRingEnd ℂ a], ?_⟩
  rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff]
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_eq_conjTranspose,
        ← starRingEnd_apply] <;>
      first | linear_combination rotation_unit_det a b hab | ring
  · rw [Matrix.det_fin_two_of]
    linear_combination rotation_unit_det a b hab

private theorem spinRotation_star_eq_adjugate (g : SpinRotation) :
    star g.val = adjugate g.val := by
  have hd : g.val.det = 1 := g.prop.2
  have hu := Matrix.mem_unitaryGroup_iff'.mp g.prop.1
  calc
    star g.val = star g.val * 1 := (mul_one _).symm
    _ = star g.val * (g.val * adjugate g.val) := by
      rw [mul_adjugate, hd, one_smul]
    _ = _ := by rw [← mul_assoc, hu, one_mul]

theorem spinRotation_lower_left (g : SpinRotation) :
    g.val 1 0 = -(starRingEnd ℂ (g.val 0 1)) := by
  have h := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℂ => A 0 1)
    (spinRotation_star_eq_adjugate g)
  have ht : -g.val 1 0 = starRingEnd ℂ (g.val 0 1) := by
    simpa [Matrix.star_eq_conjTranspose, Matrix.adjugate_fin_two, ← starRingEnd_apply] using
      congrArg (fun z : ℂ => -(starRingEnd ℂ z)) h
  exact neg_eq_iff_eq_neg.mp ht

theorem spinRotation_lower_right (g : SpinRotation) :
    g.val 1 1 = starRingEnd ℂ (g.val 0 0) := by
  have h := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℂ => A 0 0)
    (spinRotation_star_eq_adjugate g)
  simpa [Matrix.star_eq_conjTranspose, Matrix.adjugate_fin_two, ← starRingEnd_apply] using h.symm

theorem spinRotation_unit (g : SpinRotation) :
    normSq (g.val 0 0) + normSq (g.val 0 1) = 1 := by
  apply Complex.ofReal_injective
  have h : g.val.det = 1 := g.prop.2
  rw [Matrix.det_fin_two, spinRotation_lower_left, spinRotation_lower_right] at h
  simpa only [Complex.ofReal_add, Complex.ofReal_one, ← Complex.mul_conj, mul_neg,
    sub_neg_eq_add] using h

theorem spinRotation_smul_coe (g : SpinRotation) (z : ℂ) :
    g • (z : SpinRay) =
      if rotationDen (g.val 0 0) (g.val 0 1) z = 0 then ∞
      else (rotationAffine (g.val 0 0) (g.val 0 1) z : SpinRay) := by
  change spinRotationGL g • (z : SpinRay) = _
  rw [OnePoint.smul_some_eq_ite]
  change (if g.val 1 0*z+g.val 1 1 = 0 then ∞ else
    (((g.val 0 0*z+g.val 0 1)/(g.val 1 0*z+g.val 1 1) : ℂ) : SpinRay)) = _
  rw [spinRotation_lower_left, spinRotation_lower_right]
  rfl

theorem spinRotation_smul_infty (g : SpinRotation) :
    g • (∞ : SpinRay) = if g.val 1 0 = 0 then ∞ else (g.val 0 0 / g.val 1 0 : ℂ) := by
  change spinRotationGL g • (∞ : SpinRay) = _
  exact OnePoint.smul_infty_eq_ite _

theorem spinRay_coe_measurable : Measurable (fun z : ℂ => (z : SpinRay)) :=
  OnePoint.continuous_coe.measurable

noncomputable def spinRayComplex : SpinRay → ℂ :=
  Function.extend (fun z : ℂ => (z : SpinRay)) id (fun _ => 0)

private theorem spinRayComplex_measurable : Measurable spinRayComplex :=
  OnePoint.isOpenEmbedding_coe.measurableEmbedding.measurable_extend measurable_id measurable_const

private theorem spinRayComplex_coe (z : ℂ) : spinRayComplex (z : SpinRay) = z :=
  OnePoint.coe_injective.extend_apply _ _ _

private theorem spinRotation_entry_measurable (i j : Fin 2) :
    Measurable (fun g : SpinRotation => g.val i j) :=
  (measurable_pi_apply j).comp ((measurable_pi_apply i).comp measurable_subtype_coe)

theorem spinRotation_smul_measurable :
    Measurable (fun w : SpinRotation × SpinRay => w.1 • w.2) := by
  classical
  let a (w : SpinRotation × SpinRay) := w.1.val 0 0
  let b (w : SpinRotation × SpinRay) := w.1.val 0 1
  let c (w : SpinRotation × SpinRay) := w.1.val 1 0
  let t (w : SpinRotation × SpinRay) := spinRayComplex w.2
  have ha : Measurable a := (spinRotation_entry_measurable 0 0).comp measurable_fst
  have hb : Measurable b := (spinRotation_entry_measurable 0 1).comp measurable_fst
  have hc : Measurable c := (spinRotation_entry_measurable 1 0).comp measurable_fst
  have ht : Measurable t := spinRayComplex_measurable.comp measurable_snd
  have hden : Measurable (fun w => rotationDen (a w) (b w) (t w)) := by
    unfold rotationDen
    exact (((Complex.continuous_conj.measurable.comp hb).neg.mul ht).add
      (Complex.continuous_conj.measurable.comp ha))
  have hf : Measurable (fun w => rotationAffine (a w) (b w) (t w)) :=
    ((ha.mul ht).add hb).div hden
  have heq (w : SpinRotation × SpinRay) :
      w.1 • w.2 =
        if w.2 = ∞ then (if c w = 0 then ∞ else ((a w / c w : ℂ) : SpinRay))
        else (if rotationDen (a w) (b w) (t w) = 0 then ∞
          else (rotationAffine (a w) (b w) (t w) : SpinRay)) := by
    obtain ⟨g,x⟩ := w
    cases x using OnePoint.rec with
    | infty => simpa [a,c] using spinRotation_smul_infty g
    | coe z => simpa [a,b,t,spinRayComplex_coe] using spinRotation_smul_coe g z
  simp_rw [heq]
  refine Measurable.ite (measurable_snd (OnePoint.isClosed_infty.measurableSet)) ?_ ?_
  · exact Measurable.ite (hc (measurableSet_singleton 0)) measurable_const
      (spinRay_coe_measurable.comp (ha.div hc))
  · exact Measurable.ite (hden (measurableSet_singleton 0)) measurable_const
      (spinRay_coe_measurable.comp hf)

instance spinRotationMeasurableSMul : MeasurableSMul₂ SpinRotation SpinRay :=
  ⟨spinRotation_smul_measurable⟩

noncomputable def spinRayProb : Measure SpinRay :=
  Measure.map (fun z : ℂ => (z : SpinRay)) affineProjectiveMeasure

instance : IsProbabilityMeasure affineProjectiveMeasure := ⟨affineProjectiveMeasure_univ⟩

instance : IsProbabilityMeasure spinRayProb :=
  Measure.isProbabilityMeasure_map spinRay_coe_measurable.aemeasurable

set_option maxHeartbeats 1600000 in
theorem spinRayProb_invariant (g : SpinRotation) :
    Measure.map (fun x : SpinRay => g • x) spinRayProb = spinRayProb := by
  have hg := measurable_const_smul (α := SpinRay) g
  unfold spinRayProb
  rw [Measure.map_map hg spinRay_coe_measurable]
  conv_rhs => rw [← rotationAffine_map _ _ (spinRotation_unit g),
    Measure.map_map spinRay_coe_measurable (rotationAffine_measurable _ _)]
  apply Measure.map_congr
  have h := (withDensity_absolutelyContinuous (volume : Measure ℂ)
    affineProjectiveDensity).ae_le
    (rotationDen_ae_ne_zero _ _ (spinRotation_unit g))
  filter_upwards [h] with z hz
  exact (spinRotation_smul_coe g z).trans (if_neg hz)

theorem spinRotation_transitive_from_infty (x : SpinRay) :
    ∃ g : SpinRotation, g • (∞ : SpinRay) = x := by
  cases x using OnePoint.rec with
  | infty => exact ⟨1, one_smul _ _⟩
  | coe z =>
    let r := Real.sqrt (1 + normSq z)
    have hp : 0 < 1 + normSq z := by linarith [normSq_nonneg z]
    have hr2 : r ^ 2 = 1 + normSq z := Real.sq_sqrt hp.le
    have hr : 0 < r := Real.sqrt_pos.2 hp
    let t : ℂ := ((r⁻¹ : ℝ) : ℂ)
    have ht : t ≠ 0 := by
      dsimp [t]
      exact_mod_cast inv_ne_zero hr.ne'
    have htc : starRingEnd ℂ t = t := by simp [t]
    have hab : normSq (z*t) + normSq (-t) = 1 := by
      rw [normSq_mul, normSq_neg]
      have ht2 : normSq t = (r^2)⁻¹ := by
        simp only [t, normSq_ofReal, sq, _root_.mul_inv_rev]
      rw [ht2, hr2, ← add_one_mul]
      simpa only [add_comm (normSq z) 1] using mul_inv_cancel₀ hp.ne'
    let g := spinRotationOf (z*t) (-t) hab
    refine ⟨g, ?_⟩
    rw [spinRotation_smul_infty]
    change (if -(starRingEnd ℂ (-t)) = 0 then ∞
      else (((z*t) / (-(starRingEnd ℂ (-t))) : ℂ) : SpinRay)) = _
    rw [map_neg, neg_neg, htc, if_neg ht, mul_div_cancel_right₀ _ ht]

theorem spinRotation_transitive (x y : SpinRay) :
    ∃ g : SpinRotation, g • x = y := by
  obtain ⟨g, rfl⟩ := spinRotation_transitive_from_infty x
  obtain ⟨h, rfl⟩ := spinRotation_transitive_from_infty y
  exact ⟨h*g⁻¹, by rw [SemigroupAction.mul_smul, inv_smul_smul]⟩

instance spinRotationMeasurableMul : MeasurableMul₂ SpinRotation := by
  constructor
  refine Measurable.subtype_mk ?_
  refine measurable_pi_lambda _ fun i => measurable_pi_lambda _ fun j => ?_
  change Measurable (fun w : SpinRotation × SpinRotation =>
    (w.1.val * w.2.val) i j)
  simp only [Matrix.mul_apply, Fin.sum_univ_two]
  exact (((spinRotation_entry_measurable i 0).comp measurable_fst).mul
    ((spinRotation_entry_measurable 0 j).comp measurable_snd)).add
    (((spinRotation_entry_measurable i 1).comp measurable_fst).mul
    ((spinRotation_entry_measurable 1 j).comp measurable_snd))

theorem spinRotation_haar_ray (μ : Measure SpinRotation) [IsProbabilityMeasure μ]
    [Measure.IsMulRightInvariant μ] (x : SpinRay) :
    Measure.map (fun g : SpinRotation => g • x) μ = spinRayProb :=
  orbitMeasure_eq_of_transitive μ spinRayProb spinRotation_smul_measurable
    spinRayProb_invariant x (spinRotation_transitive x)

noncomputable def spinRayPole (x : SpinRay) : ℝ := by
  classical
  exact if x = ∞ then 1 else affinePole (spinRayComplex x)

theorem spinRayPole_measurable : Measurable spinRayPole := by
  classical
  exact Measurable.ite OnePoint.isClosed_infty.measurableSet measurable_const
    (affinePole_measurable.comp spinRayComplex_measurable)

@[simp] theorem spinRayPole_coe (z : ℂ) : spinRayPole (z : SpinRay) = affinePole z := by
  classical
  simp [spinRayPole, spinRayComplex_coe]

/-- The squared projective pole overlap has uniform law under the actual SU(2)
rotation of any fixed ray. -/
theorem spinRotation_haar_pole (μ : Measure SpinRotation) [IsProbabilityMeasure μ]
    [Measure.IsMulRightInvariant μ] (x : SpinRay) :
    Measure.map (fun g : SpinRotation => spinRayPole (g • x)) μ =
      volume.restrict (Ioo (0 : ℝ) 1) := by
  have hm := measurable_smul_const (M := SpinRotation) x
  change Measure.map (spinRayPole ∘ fun g : SpinRotation => g • x) μ = _
  rw [← Measure.map_map spinRayPole_measurable hm, spinRotation_haar_ray]
  unfold spinRayProb
  rw [Measure.map_map spinRayPole_measurable spinRay_coe_measurable]
  simpa only [Function.comp_def, spinRayPole_coe] using affinePole_map

set_option maxHeartbeats 1600000 in
theorem spinRotation_haar_long_endpoint (μ : Measure SpinRotation) [IsProbabilityMeasure μ]
    [Measure.IsMulRightInvariant μ] (x : SpinRay) (n : ℕ) {q : ℝ}
    (hq : 0 ≤ q) (hq' : q ≤ 1/2) :
    Integrable (fun g : SpinRotation => endpointBound n (spinRayPole (g • x)) q) μ ∧
      (∫ g : SpinRotation, endpointBound n (spinRayPole (g • x)) q ∂μ) ≤ 8 / ((n : ℝ)+2) := by
  let p := fun g : SpinRotation => spinRayPole (g • x)
  let f := fun t : ℝ => endpointBound n t q
  have hp : Measurable p :=
    spinRayPole_measurable.comp (measurable_smul_const (M := SpinRotation) x)
  have hf : Continuous f := by unfold f endpointBound; fun_prop
  have hlaw : Measure.map p μ = volume.restrict (Ioo (0 : ℝ) 1) :=
    spinRotation_haar_pole μ x
  have hi : IntervalIntegrable f volume 0 1 := hf.intervalIntegrable _ _
  have hi' : Integrable f (Measure.map p μ) := by
    rw [hlaw]
    exact hi.1.mono_set Ioo_subset_Ioc_self
  refine ⟨(integrable_map_measure hf.measurable.aestronglyMeasurable hp.aemeasurable).mp hi', ?_⟩
  change (∫ g : SpinRotation, f (p g) ∂μ) ≤ _
  rw [← integral_map hp.aemeasurable hf.measurable.aestronglyMeasurable, hlaw,
    restrict_Ioo_eq_restrict_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  exact long_endpoint_average n hq hq'

end SpinSummability.GrowingCut
