import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Tactic

/-! The normalized area of the affine projective chart. The infinite
radial coordinate is replaced by the squared pole coordinate in (0,1). -/
namespace SpinSummability.GrowingCut

open Real Set MeasureTheory

noncomputable def projectiveSquaredRadius (p : ℝ) : ℝ := p/(1-p)

theorem projectiveSquaredRadius_image :
    projectiveSquaredRadius '' Ioo (0 : ℝ) 1 = Ioi 0 := by
  ext u
  constructor
  · rintro ⟨p,hp,rfl⟩
    exact div_pos hp.1 (sub_pos.mpr hp.2)
  · intro hu
    have hu' : 0 < u := hu
    have hden : 0 < 1+u := by linarith
    refine ⟨u/(1+u), ⟨div_pos hu' hden, (div_lt_one hden).mpr (by linarith)⟩, ?_⟩
    unfold projectiveSquaredRadius
    have he : 1-u/(1+u) = 1/(1+u) := by
      field_simp
      ring
    rw [he]
    field_simp

theorem projectiveSquaredRadius_inj :
    InjOn projectiveSquaredRadius (Ioo (0 : ℝ) 1) := by
  intro p hp q hq hpq
  change p/(1-p) = q/(1-q) at hpq
  have h := (div_eq_div_iff (sub_pos.mpr hp.2).ne' (sub_pos.mpr hq.2).ne').mp hpq
  linarith

theorem projectiveSquaredRadius_deriv {p : ℝ} (hp : p ∈ Ioo 0 1) :
    HasDerivAt projectiveSquaredRadius ((1-p)^2)⁻¹ p := by
  have hs := (hasDerivAt_const p (1 : ℝ)).fun_sub (hasDerivAt_id p)
  have h := (hasDerivAt_id p).fun_div hs (sub_pos.mpr hp.2).ne'
  convert h using 1
  simp only [id_eq, zero_sub, one_mul, mul_neg, mul_one, sub_neg_eq_add]
  rw [show 1-p+p = 1 by ring, one_div]

theorem squaredRadius_area_substitution {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) :
    (∫ u in Ioi (0 : ℝ), ((1+u)^2)⁻¹ • f u) =
      ∫ p in Ioo (0 : ℝ) 1, f (projectiveSquaredRadius p) := by
  have h := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
    (fun p hp => (projectiveSquaredRadius_deriv (p := p) hp).hasDerivWithinAt)
    projectiveSquaredRadius_inj (fun u => ((1+u)^2)⁻¹ • f u)
  rw [projectiveSquaredRadius_image] at h
  rw [h]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro p hp
  change |((1-p)^2)⁻¹| • ((1+projectiveSquaredRadius p)^2)⁻¹ •
      f (projectiveSquaredRadius p) = _
  rw [abs_of_nonneg (by positivity), smul_smul]
  have hsum : 1+projectiveSquaredRadius p = (1-p)⁻¹ := by
    unfold projectiveSquaredRadius
    field_simp [(sub_pos.mpr hp.2).ne']
    ring
  rw [hsum, inv_pow, inv_inv, inv_mul_cancel₀ (pow_ne_zero _ (sub_pos.mpr hp.2).ne'), one_smul]

/-- The normalized polar radius density, after removing the uniform azimuth. -/
theorem radius_area_substitution {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) :
    (∫ r in Ioi (0 : ℝ), (2*r / (1+r^2)^2) • f r) =
      ∫ p in Ioo (0 : ℝ) 1, f (sqrt (projectiveSquaredRadius p)) := by
  have h := integral_comp_rpow_Ioi (fun u : ℝ => ((1+u)^2)⁻¹ • f (sqrt u))
    (show (2 : ℝ) ≠ 0 by norm_num)
  rw [squaredRadius_area_substitution] at h
  rw [← h]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro r hr
  have hr' : 0 ≤ r := le_of_lt hr
  norm_num [Real.rpow_two, Real.rpow_one, Real.sqrt_sq hr', smul_smul, div_eq_mul_inv]

open scoped ENNReal

noncomputable def poleFromSquare (u : ℝ) : ℝ := u/(1+u)

theorem poleFromSquare_projectiveSquaredRadius {p : ℝ} (hp : p ∈ Ioo 0 1) :
    poleFromSquare (projectiveSquaredRadius p) = p := by
  have hs : 0 < 1-p := sub_pos.mpr hp.2
  unfold poleFromSquare projectiveSquaredRadius
  have h : 1+p/(1-p) = 1/(1-p) := by
    field_simp [hs.ne']
    ring
  rw [h]
  field_simp [hs.ne']

/-- The normalized squared-radius density has uniform pole overlap,
tested against an arbitrary nonnegative function. -/
theorem pole_overlap_lintegral (g : ℝ → ℝ≥0∞) :
    (∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (((1+u)^2)⁻¹) * g (poleFromSquare u)) =
      ∫⁻ p in Ioo (0 : ℝ) 1, g p := by
  have h := lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo
    (fun p hp => (projectiveSquaredRadius_deriv (p := p) hp).hasDerivWithinAt)
    projectiveSquaredRadius_inj
    (fun u => ENNReal.ofReal (((1+u)^2)⁻¹) * g (poleFromSquare u))
  rw [projectiveSquaredRadius_image] at h
  rw [h]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with p hp
  have hsum : 1+projectiveSquaredRadius p = (1-p)⁻¹ := by
    unfold projectiveSquaredRadius
    field_simp [ne_of_gt (sub_pos.mpr hp.2)]
    ring
  change ENNReal.ofReal |((1-p)^2)⁻¹| *
      (ENNReal.ofReal (((1+projectiveSquaredRadius p)^2)⁻¹) *
        g (poleFromSquare (projectiveSquaredRadius p))) = _
  rw [poleFromSquare_projectiveSquaredRadius hp, abs_of_nonneg (by positivity),
    hsum, inv_pow, inv_inv, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
    inv_mul_cancel₀ (pow_ne_zero _ (sub_pos.mpr hp.2).ne'), ENNReal.ofReal_one, one_mul]

theorem radius_pole_overlap_lintegral (g : ℝ → ℝ≥0∞) :
    (∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (2*r/(1+r^2)^2) * g (poleFromSquare (r^2))) =
      ∫⁻ p in Ioo (0 : ℝ) 1, g p := by
  have hsq : (fun r : ℝ => r^2) '' Ioi (0 : ℝ) = Ioi 0 := by
    ext u
    constructor
    · rintro ⟨r,hr,rfl⟩
      exact pow_pos (show 0 < r from hr) _
    · intro hu
      exact ⟨sqrt u, sqrt_pos.2 hu, sq_sqrt hu.le⟩
  have hder (r : ℝ) : HasDerivAt (fun t : ℝ => t^2) (2*r) r := by
    simpa using (hasDerivAt_id r).pow 2
  have hinj : InjOn (fun r : ℝ => r^2) (Ioi 0) :=
    by
      intro x hx y hy h
      have hh : (x-y)*(x+y) = 0 := by nlinarith
      rcases mul_eq_zero.mp hh with h | h
      · linarith
      · linarith [show 0 < x from hx, show 0 < y from hy]
  have h := lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi
    (fun r _ => (hder r).hasDerivWithinAt) hinj
    (fun u => ENNReal.ofReal (((1+u)^2)⁻¹) * g (poleFromSquare u))
  rw [hsq,pole_overlap_lintegral] at h
  rw [h]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  have hr' : 0 ≤ r := le_of_lt hr
  rw [abs_of_nonneg (by positivity), ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
  rfl

/-- The normalized affine measure of the projective sphere. The density
is 1 / (π (1 + |z|²)²), with the factor 2 written separately for polar
coordinates. -/
noncomputable def affineProjectiveDensity (z : ℂ) : ℝ≥0∞ :=
  ENNReal.ofReal (2/(1+‖z‖^2)^2) * (ENNReal.ofReal (2*π))⁻¹

noncomputable def affineProjectiveMeasure : Measure ℂ := volume.withDensity affineProjectiveDensity

noncomputable def affinePole (z : ℂ) : ℝ := poleFromSquare (‖z‖^2)

theorem affinePole_measurable : Measurable affinePole := by
  unfold affinePole poleFromSquare
  fun_prop

theorem affineProjectiveDensity_measurable : Measurable affineProjectiveDensity := by
  unfold affineProjectiveDensity
  fun_prop

/-- The squared pole overlap has uniform distribution for the normalized
geometric projective measure. -/
theorem affinePole_lintegral (g : ℝ → ℝ≥0∞) (hg : Measurable g) :
    (∫⁻ z, g (affinePole z) ∂affineProjectiveMeasure) = ∫⁻ p in Ioo (0 : ℝ) 1, g p := by
  let rad := fun r : ℝ => ENNReal.ofReal (2*r/(1+r^2)^2) * g (poleFromSquare (r^2))
  let c := (ENNReal.ofReal (2*π))⁻¹
  let μ := (volume : Measure ℝ).restrict (Ioi 0)
  let ν := (volume : Measure ℝ).restrict (Ioo (-π) π)
  have hrad : Measurable rad := by
    unfold rad poleFromSquare
    fun_prop
  have hpolar := Complex.lintegral_comp_polarCoord_symm
    (fun z => affineProjectiveDensity z * g (affinePole z))
  change (∫⁻ w : ℝ × ℝ in Ioi (0 : ℝ) ×ˢ Ioo (-π) π, ENNReal.ofReal w.1 •
    (affineProjectiveDensity (Complex.polarCoord.symm w) *
      g (affinePole (Complex.polarCoord.symm w)))) = _ at hpolar
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict] at hpolar
  unfold affineProjectiveMeasure
  have hm : Measurable (fun z : ℂ => g (affinePole z)) := hg.comp affinePole_measurable
  rw [lintegral_withDensity_eq_lintegral_mul (volume : Measure ℂ)
    affineProjectiveDensity_measurable hm]
  simp only [Pi.mul_apply]
  rw [← hpolar]
  calc
    _ = ∫⁻ w : ℝ × ℝ, rad w.1 * c ∂(μ.prod ν) := by
      apply lintegral_congr_ae
      have hp : ∀ᵐ w : ℝ × ℝ ∂μ.prod ν, w ∈ Ioi (0 : ℝ) ×ˢ Ioo (-π) π := by
        dsimp only [μ,ν]
        rw [Measure.prod_restrict]
        exact ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioo)
      filter_upwards [hp] with w hw
      have h0 : 0 ≤ w.1 := (show 0 < w.1 from hw.1).le
      unfold affineProjectiveDensity affinePole rad c
      rw [Complex.norm_polarCoord_symm, abs_of_nonneg h0]
      simp only [smul_eq_mul]
      calc
        _ = (ENNReal.ofReal w.1 * ENNReal.ofReal (2/(1+w.1^2)^2)) *
              g (poleFromSquare (w.1^2)) * (ENNReal.ofReal (2*π))⁻¹ := by ac_rfl
        _ = _ := by
          rw [← ENNReal.ofReal_mul h0,
            show w.1*(2/(1+w.1^2)^2) = 2*w.1/(1+w.1^2)^2 by ring]
    _ = ∫⁻ r, rad r ∂μ := by
      rw [lintegral_prod_mul hrad.aemeasurable measurable_const.aemeasurable, lintegral_const]
      have hν : ν univ = ENNReal.ofReal (2*π) := by
        unfold ν
        rw [Measure.restrict_apply_univ, Real.volume_Ioo]
        congr 1
        ring
      rw [hν]
      unfold c
      rw [ENNReal.inv_mul_cancel (by positivity) ENNReal.ofReal_ne_top, mul_one]
    _ = _ := radius_pole_overlap_lintegral g

theorem affinePole_map :
    Measure.map affinePole affineProjectiveMeasure = volume.restrict (Ioo (0 : ℝ) 1) := by
  ext s hs
  let g := s.indicator (fun _ : ℝ => (1 : ℝ≥0∞))
  have hg : Measurable g := measurable_const.indicator hs
  calc
    _ = ∫⁻ p, g p ∂(Measure.map affinePole affineProjectiveMeasure) := by
      rw [show (∫⁻ p, g p ∂(Measure.map affinePole affineProjectiveMeasure)) =
           1 * (Measure.map affinePole affineProjectiveMeasure) s from lintegral_indicator_const hs 1,
        one_mul]
    _ = ∫⁻ z, g (affinePole z) ∂affineProjectiveMeasure := lintegral_map hg affinePole_measurable
    _ = ∫⁻ p in Ioo (0 : ℝ) 1, g p := affinePole_lintegral _ hg
    _ = _ := by
      rw [show (∫⁻ p in Ioo (0 : ℝ) 1, g p) = 1 * (volume.restrict (Ioo (0 : ℝ) 1)) s from
        lintegral_indicator_const hs 1, one_mul]


/-- In particular the geometric affine area has total mass one. -/
theorem affineProjectiveMeasure_univ : affineProjectiveMeasure univ = 1 := by
  calc
    _ = (Measure.map affinePole affineProjectiveMeasure) univ := by
      rw [Measure.map_apply affinePole_measurable MeasurableSet.univ, preimage_univ]
    _ = _ := by
      rw [affinePole_map, Measure.restrict_apply_univ, Real.volume_Ioo]
      norm_num

/-- Transport bounded pole observables from the geometric area to the
ordinary normalized radial chart. -/
theorem affinePole_integral (f : ℝ → ℝ) (hf : Measurable f) :
    (∫ z, f (affinePole z) ∂affineProjectiveMeasure) = ∫ p in (0 : ℝ)..1, f p := by
  rw [← integral_map affinePole_measurable.aemeasurable hf.aestronglyMeasurable, affinePole_map,
    intervalIntegral.integral_of_le (by norm_num), integral_Ioc_eq_integral_Ioo]

/-- Exact mass of one coherent overlap factor for a free projective ray. -/
theorem affinePole_overlap_integral (n : ℕ) :
    (∫ z, affinePole z ^ ((n : ℝ)/2) ∂affineProjectiveMeasure) = 2/((n : ℝ)+2) := by
  rw [affinePole_integral (fun p => p ^ ((n : ℝ)/2)) (by fun_prop)]
  have h : -1 < (n : ℝ)/2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  rw [integral_rpow (Or.inl h), one_rpow, zero_rpow (by positivity : 0 < (n : ℝ)/2+1).ne', sub_zero]
  field_simp

end SpinSummability.GrowingCut
