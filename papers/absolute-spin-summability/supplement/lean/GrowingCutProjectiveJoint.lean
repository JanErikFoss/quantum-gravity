import GrowingCutProjectiveMeasure

/-! Joint projective radial and azimuth coordinates for normalized area. -/
namespace SpinSummability.GrowingCut

open Real Set MeasureTheory
open scoped ENNReal

noncomputable def affinePolarChart (z : ℂ) : ℝ × ℝ :=
  (affinePole z, Complex.arg z)

theorem affinePolarChart_measurable : Measurable affinePolarChart :=
  affinePole_measurable.prodMk Complex.measurable_arg

noncomputable def azimuthMeasure : Measure ℝ :=
  (ENNReal.ofReal (2*π))⁻¹ • (volume.restrict (Ioo (-π) π))

theorem azimuthMeasure_univ : azimuthMeasure univ = 1 := by
  unfold azimuthMeasure
  rw [Measure.smul_apply, smul_eq_mul, Measure.restrict_apply_univ, Real.volume_Ioo,
    show π - -π = 2*π by ring]
  exact ENNReal.inv_mul_cancel (by positivity) ENNReal.ofReal_ne_top

local instance : IsFiniteMeasure azimuthMeasure :=
  ⟨by rw [azimuthMeasure_univ]; exact ENNReal.one_lt_top⟩

theorem affinePolar_lintegral (g : ℝ × ℝ → ℝ≥0∞) (hg : Measurable g) :
    (∫⁻ z, g (affinePolarChart z) ∂affineProjectiveMeasure) =
      ∫⁻ p, g p ∂((volume.restrict (Ioo (0 : ℝ) 1)).prod azimuthMeasure) := by
  let rad := fun w : ℝ × ℝ =>
    ENNReal.ofReal (2*w.1/(1+w.1^2)^2) * g (poleFromSquare (w.1^2),w.2)
  let c := (ENNReal.ofReal (2*π))⁻¹
  let μ := (volume : Measure ℝ).restrict (Ioi 0)
  let ν := (volume : Measure ℝ).restrict (Ioo (-π) π)
  have hrad : Measurable rad := by
    unfold rad poleFromSquare
    fun_prop
  have hpolar := Complex.lintegral_comp_polarCoord_symm
    (fun z => affineProjectiveDensity z * g (affinePolarChart z))
  change (∫⁻ w : ℝ × ℝ in Ioi (0 : ℝ) ×ˢ Ioo (-π) π, ENNReal.ofReal w.1 •
    (affineProjectiveDensity (Complex.polarCoord.symm w) *
      g (affinePolarChart (Complex.polarCoord.symm w)))) = _ at hpolar
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict] at hpolar
  unfold affineProjectiveMeasure
  have hm : Measurable (fun z : ℂ => g (affinePolarChart z)) := hg.comp affinePolarChart_measurable
  rw [lintegral_withDensity_eq_lintegral_mul (volume : Measure ℂ)
    affineProjectiveDensity_measurable hm]
  simp only [Pi.mul_apply]
  rw [← hpolar]
  calc
    _ = ∫⁻ w : ℝ × ℝ, c * rad w ∂(μ.prod ν) := by
      apply lintegral_congr_ae
      have hp : ∀ᵐ w : ℝ × ℝ ∂μ.prod ν, w ∈ Ioi (0 : ℝ) ×ˢ Ioo (-π) π := by
        dsimp only [μ,ν]
        rw [Measure.prod_restrict]
        exact ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioo)
      filter_upwards [hp] with w hw
      have he := Complex.polarCoord.right_inv (show w ∈ Complex.polarCoord.target from hw)
      rw [Complex.polarCoord_apply] at he
      have hang : Complex.arg (Complex.polarCoord.symm w) = w.2 := congrArg Prod.snd he
      have h0 : 0 ≤ w.1 := (show 0 < w.1 from hw.1).le
      unfold affineProjectiveDensity affinePolarChart affinePole rad c
      rw [Complex.norm_polarCoord_symm, abs_of_nonneg h0, hang]
      simp only [smul_eq_mul]
      calc
        _ = (ENNReal.ofReal w.1 * ENNReal.ofReal (2/(1+w.1^2)^2)) *
              g (poleFromSquare (w.1^2),w.2) * (ENNReal.ofReal (2*π))⁻¹ := by ac_rfl
        _ = _ := by
          rw [← ENNReal.ofReal_mul h0,
            show w.1*(2/(1+w.1^2)^2) = 2*w.1/(1+w.1^2)^2 by ring]
          ac_rfl
    _ = c * ∫⁻ θ, ∫⁻ r, rad (r,θ) ∂μ ∂ν := by
      rw [lintegral_const_mul c hrad, lintegral_prod_symm' rad hrad]
    _ = c * ∫⁻ θ, (∫⁻ p in Ioo (0 : ℝ) 1, g (p,θ)) ∂ν := by
      congr 1
      exact lintegral_congr (μ := ν)
        (f := fun θ : ℝ => ∫⁻ r, rad (r,θ) ∂μ)
        (g := fun θ : ℝ => ∫⁻ p in Ioo (0 : ℝ) 1, g (p,θ))
        (fun θ => radius_pole_overlap_lintegral (fun p => g (p,θ)))
    _ = _ := by
      rw [lintegral_prod_symm' g hg]
      unfold azimuthMeasure
      rw [lintegral_smul_measure]
      simp only [smul_eq_mul]
      rfl

/-- The projective pole and azimuth are independent, with both marginals
normalized to probability. -/
theorem affinePolar_map :
    Measure.map affinePolarChart affineProjectiveMeasure =
      (volume.restrict (Ioo (0 : ℝ) 1)).prod azimuthMeasure := by
  ext s hs
  let g := s.indicator (fun _ : ℝ × ℝ => (1 : ℝ≥0∞))
  have hg : Measurable g := measurable_const.indicator hs
  calc
    _ = ∫⁻ p, g p ∂(Measure.map affinePolarChart affineProjectiveMeasure) := by
      rw [show (∫⁻ p, g p ∂(Measure.map affinePolarChart affineProjectiveMeasure)) =
           1 * (Measure.map affinePolarChart affineProjectiveMeasure) s from
        lintegral_indicator_const hs 1, one_mul]
    _ = ∫⁻ z, g (affinePolarChart z) ∂affineProjectiveMeasure :=
      lintegral_map hg affinePolarChart_measurable
    _ = ∫⁻ p, g p ∂((volume.restrict (Ioo (0 : ℝ) 1)).prod azimuthMeasure) := affinePolar_lintegral _ hg
    _ = _ := by
      rw [show (∫⁻ p, g p ∂((volume.restrict (Ioo (0 : ℝ) 1)).prod azimuthMeasure)) =
          1 * ((volume.restrict (Ioo (0 : ℝ) 1)).prod azimuthMeasure) s from
        lintegral_indicator_const hs 1, one_mul]

noncomputable def normalizeAzimuth (θ : ℝ) : ℝ := (θ+π)/(2*π)

theorem normalizeAzimuth_measurable : Measurable normalizeAzimuth := by
  unfold normalizeAzimuth
  fun_prop

theorem normalizeAzimuth_map : Measure.map normalizeAzimuth azimuthMeasure =
    volume.restrict (Ioo (0 : ℝ) 1) := by
  let f := fun t : ℝ => 2*π*t-π
  have hp : 0 < 2*π := by positivity
  have himage : f '' Ioo (0 : ℝ) 1 = Ioo (-π) π := by
    ext θ
    constructor
    · rintro ⟨t,ht,rfl⟩
      refine ⟨?_,?_⟩ <;> dsimp [f] <;>
        nlinarith [mul_pos hp ht.1, mul_pos hp (sub_pos.mpr ht.2)]
    · intro hθ
      have hi : (θ+π)/(2*π) ∈ Ioo (0 : ℝ) 1 :=
        ⟨div_pos (by linarith [hθ.1]) hp, (div_lt_one hp).mpr (by linarith [hθ.2])⟩
      refine ⟨_,hi,?_⟩
      dsimp [f]
      field_simp [hp.ne']
      ring
  have hf : InjOn f (Ioo 0 1) := by
    intro x _ y _ h
    change 2*π*x-π = 2*π*y-π at h
    have h' : (2*π)*(x-y)=0 := by linarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp h').resolve_left hp.ne')
  have hder (t : ℝ) : HasDerivAt f (2*π) t := by
    simpa [f] using ((hasDerivAt_id t).const_mul (2*π)).sub_const π
  have hinv (t : ℝ) : normalizeAzimuth (f t) = t := by
    unfold normalizeAzimuth f
    rw [sub_add_cancel, mul_div_cancel_left₀ _ hp.ne']
  have htransport (g : ℝ → ℝ≥0∞) :
      (∫⁻ θ, g (normalizeAzimuth θ) ∂azimuthMeasure) = ∫⁻ t in Ioo (0 : ℝ) 1, g t := by
    have h := lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo
      (fun t _ => (hder t).hasDerivWithinAt) hf (fun θ => g (normalizeAzimuth θ))
    rw [himage] at h
    unfold azimuthMeasure
    rw [lintegral_smul_measure, h]
    simp only [abs_of_pos hp, hinv, smul_eq_mul]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← mul_assoc,
      ENNReal.inv_mul_cancel (by positivity) ENNReal.ofReal_ne_top, one_mul]
  ext s hs
  let g := s.indicator (fun _ : ℝ => (1 : ℝ≥0∞))
  have hg : Measurable g := measurable_const.indicator hs
  calc
    _ = ∫⁻ θ, g θ ∂(Measure.map normalizeAzimuth azimuthMeasure) := by
      rw [show (∫⁻ θ, g θ ∂(Measure.map normalizeAzimuth azimuthMeasure)) =
        1 * (Measure.map normalizeAzimuth azimuthMeasure) s from lintegral_indicator_const hs 1,
        one_mul]
    _ = ∫⁻ θ, g (normalizeAzimuth θ) ∂azimuthMeasure := lintegral_map hg normalizeAzimuth_measurable
    _ = ∫⁻ t in Ioo (0 : ℝ) 1, g t := htransport g
    _ = _ := by
      rw [show (∫⁻ t in Ioo (0 : ℝ) 1, g t) =
          1 * (volume.restrict (Ioo (0 : ℝ) 1)) s from lintegral_indicator_const hs 1, one_mul]

/-- The affine projective measure becomes the product of two uniform
interval measures in the squared overlap and normalized azimuth. -/
theorem affineNormalizedPolar_map :
    Measure.map (fun z => (affinePole z, normalizeAzimuth (Complex.arg z)))
      affineProjectiveMeasure =
      (volume.restrict (Ioc (0 : ℝ) 1)).prod (volume.restrict (Ioc (0 : ℝ) 1)) := by
  let ψ : ℝ × ℝ → ℝ × ℝ := Prod.map id normalizeAzimuth
  have hψ : Measurable ψ := measurable_id.prodMap normalizeAzimuth_measurable
  change Measure.map (ψ ∘ affinePolarChart) affineProjectiveMeasure = _
  rw [← Measure.map_map hψ affinePolarChart_measurable, affinePolar_map]
  unfold ψ
  rw [← Measure.map_prod_map _ _ measurable_id normalizeAzimuth_measurable,
    Measure.map_id, normalizeAzimuth_map, restrict_Ioo_eq_restrict_Ioc]

end SpinSummability.GrowingCut
