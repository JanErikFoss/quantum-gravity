import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.RingTheory.Complex
import GrowingCutProjectiveJoint

/-! Projective action of the spinor rotation with matrix
`[[a,b],[-conj b,conj a]]`, for `normSq a + normSq b = 1`. -/
namespace SpinSummability.GrowingCut

open Complex Set MeasureTheory
open scoped ENNReal

def rotationNum (a b z : ℂ) : ℂ := a*z+b

def rotationDen (a b z : ℂ) : ℂ := -(starRingEnd ℂ b)*z+starRingEnd ℂ a

noncomputable def rotationAffine (a b z : ℂ) : ℂ := rotationNum a b z / rotationDen a b z

theorem rotation_normSq_sum (a b z : ℂ) (hab : normSq a + normSq b = 1) :
    normSq (rotationNum a b z) + normSq (rotationDen a b z) = 1+normSq z := by
  unfold rotationNum rotationDen
  simp only [normSq_apply, add_re, add_im, mul_re, mul_im, neg_re, neg_im, conj_re, conj_im] at hab ⊢
  linear_combination (z.re*z.re+z.im*z.im+1)*hab

theorem rotationAffine_hasDerivAt (a b z : ℂ) (hab : normSq a + normSq b = 1)
    (hz : rotationDen a b z ≠ 0) :
    HasDerivAt (rotationAffine a b) ((rotationDen a b z)^2)⁻¹ z := by
  have hnum : HasDerivAt (rotationNum a b) a z := by
    change HasDerivAt (fun z => a*z+b) a z
    simpa only [id_eq, mul_one, add_zero] using
      ((hasDerivAt_id z).const_mul a).fun_add (hasDerivAt_const z b)
  have hden : HasDerivAt (rotationDen a b) (-(starRingEnd ℂ b)) z := by
    change HasDerivAt (fun z => -(starRingEnd ℂ b)*z+starRingEnd ℂ a) _ z
    simpa only [id_eq, mul_one, add_zero] using
      ((hasDerivAt_id z).const_mul (-(starRingEnd ℂ b))).fun_add
        (hasDerivAt_const z (starRingEnd ℂ a))
  have h := hnum.fun_div hden hz
  have hdet : a*(starRingEnd ℂ a) + b*(starRingEnd ℂ b) = 1 := by
    have h' := congrArg (fun x : ℝ => (x : ℂ)) hab
    simpa only [Complex.ofReal_add, Complex.ofReal_one, ← Complex.mul_conj] using h'
  have hnum' : a*rotationDen a b z - rotationNum a b z*(-(starRingEnd ℂ b)) = 1 := by
    unfold rotationDen rotationNum
    linear_combination hdet
  unfold rotationAffine
  rw [hnum', one_div] at h
  exact h

theorem rotation_radial_density (a b z : ℂ) (hab : normSq a + normSq b = 1)
    (hz : rotationDen a b z ≠ 0) :
    affineProjectiveDensity (rotationAffine a b z) *
      ENNReal.ofReal (normSq (((rotationDen a b z)^2)⁻¹)) =
      affineProjectiveDensity z := by
  let d := normSq (rotationDen a b z)
  let u := normSq (rotationNum a b z)
  let v := normSq z
  have hd : 0 < d := normSq_pos.mpr hz
  have hsum : u+d = 1+v := rotation_normSq_sum a b z hab
  have h1 : 1 + ‖rotationAffine a b z‖^2 = (1+v)/d := by
    rw [Complex.sq_norm, rotationAffine, normSq_div]
    change 1+u/d = _
    field_simp [hd.ne']
    linarith
  have h2 : normSq (((rotationDen a b z)^2)⁻¹) = (d^2)⁻¹ := by
    rw [map_inv₀, map_pow]
  have h3 : 2/((1+v)/d)^2*(d^2)⁻¹ = 2/(1+v)^2 := by
    have hv : 0 ≤ v := normSq_nonneg _
    field_simp [hd.ne', show 1+v ≠ 0 by positivity]
  unfold affineProjectiveDensity
  rw [h1,h2,Complex.sq_norm]
  rw [mul_right_comm, ← ENNReal.ofReal_mul (by positivity),h3]

theorem rotation_unit_det (a b : ℂ) (hab : normSq a + normSq b = 1) :
    a*(starRingEnd ℂ a)+b*(starRingEnd ℂ b) = 1 := by
  have h' := congrArg (fun x : ℝ => (x : ℂ)) hab
  simpa only [Complex.ofReal_add, Complex.ofReal_one, ← Complex.mul_conj] using h'

theorem rotation_inverse_den (a b z : ℂ) (hab : normSq a + normSq b = 1)
    (hz : rotationDen a b z ≠ 0) :
    rotationDen (starRingEnd ℂ a) (-b) (rotationAffine a b z) =
      (rotationDen a b z)⁻¹ := by
  have h : rotationDen (starRingEnd ℂ a) (-b) (rotationAffine a b z) =
      (starRingEnd ℂ b) * (rotationNum a b z / rotationDen a b z) + a := by
    simp only [rotationDen, rotationAffine, map_neg, neg_neg, starRingEnd_apply, star_star]
  rw [h, ← mul_div_assoc, add_comm (_ / _) a, add_div' _ _ _ hz, ← one_div]
  congr 1
  unfold rotationNum rotationDen
  linear_combination rotation_unit_det a b hab

theorem rotation_inverse (a b z : ℂ) (hab : normSq a + normSq b = 1)
    (hz : rotationDen a b z ≠ 0) :
    rotationAffine (starRingEnd ℂ a) (-b) (rotationAffine a b z) = z := by
  unfold rotationAffine at ⊢
  rw [show rotationDen (starRingEnd ℂ a) (-b) (rotationNum a b z / rotationDen a b z) =
      (rotationDen a b z)⁻¹ from rotation_inverse_den a b z hab hz]
  apply (div_eq_iff (inv_ne_zero hz)).mpr
  unfold rotationNum
  change (starRingEnd ℂ a) * ((a*z+b) / rotationDen a b z) - b =
    z * (rotationDen a b z)⁻¹
  rw [← mul_div_assoc, sub_eq_add_neg, add_comm (_ / _) (-b), add_div' _ _ _ hz,
    ← div_eq_mul_inv]
  congr 1
  unfold rotationDen
  linear_combination z * rotation_unit_det a b hab

/-- The norm-square factor from the real determinant of multiplication by
a complex number is exactly the Jacobian used in the area calculation. -/
theorem complexScalar_det (d : ℂ) :
    LinearMap.det (((1 : ℂ →L[ℂ] ℂ).smulRight d).restrictScalars ℝ).toLinearMap = normSq d := by
  rw [← Algebra.norm_complex_apply, Algebra.norm_apply]
  congr 1
  ext z : 1
  simp [mul_comm]

theorem rotationAffine_measurable (a b : ℂ) :
    Measurable (rotationAffine a b) := by
  unfold rotationAffine rotationNum rotationDen
  fun_prop

theorem rotationDen_ae_ne_zero (a b : ℂ) (hab : normSq a + normSq b = 1) :
    ∀ᵐ z : ℂ ∂volume, rotationDen a b z ≠ 0 := by
  by_cases hb : b = 0
  · have ha : a ≠ 0 := by
      intro h
      simp [h, hb] at hab
    exact Filter.Eventually.of_forall fun z => by
      simpa [rotationDen, hb] using (map_ne_zero (starRingEnd ℂ)).2 ha
  · have hb' := (map_ne_zero (starRingEnd ℂ)).2 hb
    have hp : ∀ᵐ z : ℂ ∂volume, z ≠ (starRingEnd ℂ a) / (starRingEnd ℂ b) :=
      ae_iff.mpr (by simpa using
        (measure_singleton ((starRingEnd ℂ a) / (starRingEnd ℂ b)) :
          (volume : Measure ℂ) {_} = 0))
    filter_upwards [hp] with z hz h
    apply hz
    apply (eq_div_iff hb').mpr
    unfold rotationDen at h
    linear_combination -h

theorem rotationAffine_map (a b : ℂ) (hab : normSq a + normSq b = 1) :
    Measure.map (rotationAffine a b) affineProjectiveMeasure = affineProjectiveMeasure := by
  let S : Set ℂ := {z | rotationDen a b z ≠ 0}
  let T : Set ℂ := {z | rotationDen (starRingEnd ℂ a) (-b) z ≠ 0}
  have hunit : normSq (starRingEnd ℂ a) + normSq (-b) = 1 := by
    simpa only [normSq_conj, normSq_neg] using hab
  have hS : MeasurableSet S := by
    change MeasurableSet {z | rotationDen a b z ≠ 0}
    have hm : Measurable (rotationDen a b) := by unfold rotationDen; fun_prop
    exact (hm (measurableSet_singleton 0)).compl
  have hSvol : (volume : Measure ℂ).restrict S = volume :=
    Measure.restrict_eq_self_of_ae_mem (rotationDen_ae_ne_zero a b hab)
  have hTvol : (volume : Measure ℂ).restrict T = volume :=
    Measure.restrict_eq_self_of_ae_mem (rotationDen_ae_ne_zero _ _ hunit)
  have hST : rotationAffine a b '' S = T := by
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact (rotation_inverse_den a b w hab hw).trans_ne (inv_ne_zero hw)
    · intro hz
      refine ⟨rotationAffine (starRingEnd ℂ a) (-b) z, ?_, ?_⟩
      · have h := rotation_inverse_den (starRingEnd ℂ a) (-b) z hunit hz
        simp only [starRingEnd_apply, star_star, neg_neg] at h
        exact h.trans_ne (inv_ne_zero hz)
      · simpa only [starRingEnd_apply, star_star, neg_neg] using
          rotation_inverse (starRingEnd ℂ a) (-b) z hunit hz
  have hinj : InjOn (rotationAffine a b) S := by
    intro z hz w hw heq
    rw [← rotation_inverse a b z hab hz, ← rotation_inverse a b w hab hw, heq]
  let D (z : ℂ) : ℂ →L[ℝ] ℂ :=
    ((1 : ℂ →L[ℂ] ℂ).smulRight ((rotationDen a b z)^2)⁻¹).restrictScalars ℝ
  have hD : ∀ z ∈ S, HasFDerivWithinAt (rotationAffine a b) (D z) S z := by
    intro z hz
    exact ((rotationAffine_hasDerivAt a b z hab hz).hasFDerivAt.restrictScalars ℝ).hasFDerivWithinAt
  ext s hs
  let g := s.indicator (fun _ : ℂ => (1 : ℝ≥0∞))
  have hg : Measurable g := measurable_const.indicator hs
  suffices ht : (∫⁻ z, g (rotationAffine a b z) ∂affineProjectiveMeasure) =
      ∫⁻ z, g z ∂affineProjectiveMeasure by
    rw [← lintegral_map hg (rotationAffine_measurable a b)] at ht
    simpa only [g, lintegral_indicator_const hs, one_mul] using ht
  unfold affineProjectiveMeasure
  have hcomp : Measurable (fun z => g (rotationAffine a b z)) :=
    hg.comp (rotationAffine_measurable a b)
  rw [lintegral_withDensity_eq_lintegral_mul _ affineProjectiveDensity_measurable hcomp,
    lintegral_withDensity_eq_lintegral_mul _ affineProjectiveDensity_measurable hg]
  calc
    _ = ∫⁻ z in S, affineProjectiveDensity z * g (rotationAffine a b z) := by simp only [hSvol, Pi.mul_apply]
    _ = ∫⁻ z in rotationAffine a b '' S, affineProjectiveDensity z * g z := by
      rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hS hD hinj]
      apply setLIntegral_congr_fun hS
      intro z hz
      change affineProjectiveDensity z * g (rotationAffine a b z) =
        ENNReal.ofReal |(D z).toLinearMap.det| *
          (affineProjectiveDensity (rotationAffine a b z) * g (rotationAffine a b z))
      dsimp only [D]
      rw [complexScalar_det, abs_of_nonneg (normSq_nonneg _), ← mul_assoc, mul_comm
        (ENNReal.ofReal _), rotation_radial_density a b z hab hz]
    _ = _ := by simp only [hST, hTvol, Pi.mul_apply]

end SpinSummability.GrowingCut
