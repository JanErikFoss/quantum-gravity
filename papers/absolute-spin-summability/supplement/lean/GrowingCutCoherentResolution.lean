import GrowingCutShortJetProjective
import Mathlib.MeasureTheory.Integral.Pi

/-! Coherent resolution of identity in the existing physical
magnetic basis and normalized projective probability. -/
namespace SpinSummability.GrowingCut
open MeasureTheory Set
open scoped ENNReal Matrix

private theorem resolutionChart_continuous :
    Continuous (fun p : ℝ × ℝ => chartSpinor p.1 p.2) := by
  unfold chartSpinor
  fun_prop

private theorem resolutionChart_ray_measurable :
    Measurable (fun p : ℝ × ℝ => spinorRay (chartSpinor p.1 p.2)) := by
  have hm : Measurable spinorRay := by
    unfold spinorRay
    exact Measurable.ite (measurable_snd (measurableSet_singleton (0 : ℂ))) measurable_const
      (spinRay_coe_measurable.comp (measurable_fst.div measurable_snd))
  exact hm.comp resolutionChart_continuous.measurable

private theorem resolutionChart_ae :
    ∀ᵐ p : ℝ × ℝ ∂poleChartMeasure, p.1 ∈ Ioo (0 : ℝ) 1 := by
  unfold poleChartMeasure
  apply (Measure.ae_prod_iff_ae_ae (measurableSet_Ioo.preimage measurable_fst)).2
  have he : (volume : Measure ℝ).restrict (Ioc (0 : ℝ) 1) = volume.restrict (Ioo 0 1) :=
    Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm
  rw [he]
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  exact Filter.Eventually.of_forall fun _ => hx

theorem coherentChart_integral (F : Spinor → ℂ) (hF : Continuous F) :
    (∫ z, F (spinRayUnitSection z) ∂spinRayProb) =
      ∫ p : ℝ × ℝ, F (chartSpinor p.1 p.2) ∂poleChartMeasure := by
  let q (p : ℝ × ℝ) := spinorRay (chartSpinor p.1 p.2)
  let g (z : SpinRay) := F (spinRayUnitSection z)
  have hg : Measurable g := hF.measurable.comp spinRayUnitSection_measurable
  have hmap : Measure.map q poleChartMeasure = spinRayProb := chartSpinor_ray_map
  rw [← hmap, integral_map resolutionChart_ray_measurable.aemeasurable hg.aestronglyMeasurable]
  apply integral_congr_ae
  filter_upwards [resolutionChart_ae] with p hp
  simp only [g, spinRayUnitSection_chart _ _ hp]

theorem coherentChart_integrable (F : Spinor → ℂ) (hF : Continuous F) :
    Integrable (fun z => F (spinRayUnitSection z)) spinRayProb := by
  let q (p : ℝ × ℝ) := spinorRay (chartSpinor p.1 p.2)
  let g (z : SpinRay) := F (spinRayUnitSection z)
  have hg : Measurable g := hF.measurable.comp spinRayUnitSection_measurable
  have hmap : Measure.map q poleChartMeasure = spinRayProb := chartSpinor_ray_map
  rw [← hmap]
  apply (integrable_map_measure hg.aestronglyMeasurable resolutionChart_ray_measurable.aemeasurable).2
  have hi : Integrable (fun p : ℝ × ℝ => F (chartSpinor p.1 p.2)) poleChartMeasure := by
    unfold poleChartMeasure
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    exact ((hF.comp resolutionChart_continuous).continuousOn.integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc)).mono_set (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  apply hi.congr
  filter_upwards [resolutionChart_ae] with p hp
  simp only [Function.comp_apply, g, spinRayUnitSection_chart _ _ hp]

private theorem continuous_coherentComponents (n t : ℕ) :
    Continuous (fun z : Spinor => coherentComponents n z t) := by
  unfold coherentComponents spinorMonomial
  fun_prop

noncomputable def coherentResolutionEntry (n : ℕ) (t u : Fin (n+1)) (z : SpinRay) : ℂ :=
  (↑(n+1 : ℕ) : ℂ) *
    star (coherentComponents n (spinRayUnitSection z) t) *
      coherentComponents n (spinRayUnitSection z) u

theorem coherentResolutionEntry_integrable (n : ℕ) (t u : Fin (n+1)) :
    Integrable (coherentResolutionEntry n t u) spinRayProb := by
  have hF : Continuous (fun z : Spinor => (↑(n+1 : ℕ) : ℂ) *
      star (coherentComponents n z t) * coherentComponents n z u) :=
    (continuous_const.mul (Complex.continuous_conj.comp
      (continuous_coherentComponents n t))).mul (continuous_coherentComponents n u)
  exact coherentChart_integrable _ hF

private theorem axisBoost_zero_resolution (z : Spinor) : axisBoost 0 z = z := by
  simp [axisBoost]

private theorem homogeneousMonomial_resolution (n t : ℕ) (z : Spinor) (hz : spinorSize z = 1) :
    homogeneousMonomial n t 0 z = spinorMonomial n t z := by
  simp [homogeneousMonomial, hz, unitPhase]

/-- The one-leg resolution with weight 2j+1, in the actual
normalized coherent ray measure. -/
theorem coherentResolution_one_leg (n : ℕ) (t u : Fin (n+1)) :
    (∫ z, coherentResolutionEntry n t u z ∂spinRayProb) = if t = u then 1 else 0 := by
  let F (z : Spinor) := (↑(n+1 : ℕ) : ℂ) *
    star (coherentComponents n z t) * coherentComponents n z u
  have hF : Continuous F := (continuous_const.mul
    (Complex.continuous_conj.comp (continuous_coherentComponents n t))).mul
      (continuous_coherentComponents n u)
  change (∫ z, F (spinRayUnitSection z) ∂spinRayProb) = _
  rw [coherentChart_integral F hF]
  have hi : Integrable (fun p : ℝ × ℝ => F (chartSpinor p.1 p.2)) poleChartMeasure := by
    unfold poleChartMeasure
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    exact ((hF.comp resolutionChart_continuous).continuousOn.integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc)).mono_set (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  unfold poleChartMeasure at *
  rw [integral_prod _ hi]
  let C : ℂ := (↑(n+1 : ℕ) : ℂ) * (↑(Real.sqrt (n.choose t)) : ℂ) * (↑(Real.sqrt (n.choose u)) : ℂ)
  have hRow (x : ℝ) (hx : x ∈ Ioc (0 : ℝ) 1) :
      (∫ θ in Ioc (0 : ℝ) 1, F (chartSpinor x θ)) =
      C * ∫ θ in Ioc (0 : ℝ) 1, star (homogeneousMonomial n t 0 (chartSpinor x θ)) *
        homogeneousMonomial n u 0 (axisBoost 0 (chartSpinor x θ)) := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [] with θ
    have hz : spinorSize (chartSpinor x θ) = 1 := chartSpinor_size x θ ⟨hx.1.le,hx.2⟩
    rw [axisBoost_zero_resolution, homogeneousMonomial_resolution _ _ _ hz,
      homogeneousMonomial_resolution _ _ _ hz]
    simp only [F, C, coherentComponents, StarMul.star_mul, Complex.star_def, Complex.conj_ofReal]
    ring
  have he :
      (∫ x in Ioc (0 : ℝ) 1, ∫ θ in Ioc (0 : ℝ) 1, F (chartSpinor x θ)) =
        ∫ x in Ioc (0 : ℝ) 1, C * ∫ θ in Ioc (0 : ℝ) 1,
          star (homogeneousMonomial n t 0 (chartSpinor x θ)) *
          homogeneousMonomial n u 0 (axisBoost 0 (chartSpinor x θ)) := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with x hx
    exact hRow x hx
  rw [he, integral_const_mul]
  by_cases h : t = u
  · subst u
    rw [if_pos rfl]
    have hC : C = (↑(((n+1)*n.choose t : ℕ) : ℝ) : ℂ) := by
      dsimp only [C]
      rw [mul_assoc, ← Complex.ofReal_mul, ← sq, Real.sq_sqrt (Nat.cast_nonneg _)]
      push_cast
      rfl
    rw [hC, ← intervalIntegral.integral_of_le zero_le_one]
    simp_rw [← intervalIntegral.integral_of_le zero_le_one]
    exact chartBoostDiagonal_at_zero n t (by omega) 0
  · rw [if_neg h, ← intervalIntegral.integral_of_le zero_le_one]
    simp_rw [← intervalIntegral.integral_of_le zero_le_one,
      chart_axis_off_diagonal n t u (fun he => h (Fin.ext he)) 0 0,
      intervalIntegral.integral_zero, mul_zero]


section Tensor
variable {ι : Type*} [Fintype ι] (n : ι → ℕ)

abbrev CoherentMagneticTuple := (i : ι) → Fin (n i + 1)

noncomputable def coherentTensorRayMeasure : Measure (ι → SpinRay) :=
  Measure.pi fun _ : ι => spinRayProb

noncomputable def coherentTensorEntry (a b : CoherentMagneticTuple n) (z : ι → SpinRay) : ℂ :=
  ∏ i, coherentResolutionEntry (n i) (b i) (a i) (z i)

theorem coherentTensorEntry_integrable (a b : CoherentMagneticTuple n) :
    Integrable (coherentTensorEntry n a b) (coherentTensorRayMeasure (ι := ι)) :=
  Integrable.fintype_prod (fun i => coherentResolutionEntry_integrable (n i) (b i) (a i))

/-- The tensor resolution is the identity in the actual product
magnetic basis. The dimension weights occur once per coherent leg. -/
theorem coherentResolution_tensor (a b : CoherentMagneticTuple n) [Decidable (a = b)] :
    (∫ z, coherentTensorEntry n a b z ∂coherentTensorRayMeasure (ι := ι)) =
      if a = b then 1 else 0 := by
  classical
  unfold coherentTensorEntry coherentTensorRayMeasure
  rw [integral_fintype_prod_eq_prod]
  simp_rw [coherentResolution_one_leg]
  by_cases h : a = b
  · subst b
    simp
  · rw [if_neg h]
    obtain ⟨i, hi⟩ : ∃ i, b i ≠ a i := by
      by_contra! hh
      exact h (funext fun j => (hh j).symm)
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    exact if_neg hi

noncomputable def coherentTensorKet (z : ι → SpinRay) (a : CoherentMagneticTuple n) : ℂ :=
  ∏ i, coherentComponents (n i) (spinRayUnitSection (z i)) (a i)

noncomputable def coherentTensorDimension : ℂ :=
  ∏ i, (↑(n i+1 : ℕ) : ℂ)

theorem coherentTensorEntry_eq_ket (a b : CoherentMagneticTuple n) (z : ι → SpinRay) :
    coherentTensorEntry n a b z = coherentTensorDimension n *
      (coherentTensorKet n z a * star (coherentTensorKet n z b)) := by
  simp only [coherentTensorEntry, coherentResolutionEntry, coherentTensorDimension, coherentTensorKet,
    star_prod, Finset.prod_mul_distrib]
  ring

variable [DecidableEq ι]

noncomputable def projectedCoherentEntry
    (P : Matrix (CoherentMagneticTuple n) (CoherentMagneticTuple n) ℂ)
    (a b : CoherentMagneticTuple n) (z : ι → SpinRay) : ℂ :=
  ∑ i, ∑ j, P a i * coherentTensorEntry n i j z * Pᴴ j b

theorem projectedCoherentEntry_eq_ket
    (P : Matrix (CoherentMagneticTuple n) (CoherentMagneticTuple n) ℂ)
    (a b : CoherentMagneticTuple n) (z : ι → SpinRay) :
    projectedCoherentEntry n P a b z = coherentTensorDimension n *
      ((P *ᵥ coherentTensorKet n z) a * star ((P *ᵥ coherentTensorKet n z) b)) := by
  classical
  unfold projectedCoherentEntry Matrix.mulVec dotProduct
  simp_rw [coherentTensorEntry_eq_ket, Matrix.conjTranspose_apply, star_sum,
    StarMul.star_mul, Finset.sum_mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- The shared-leg identity after orthogonal projection. For the
physical application the index type is Fin 4 and P is the SU(2)
invariant orthogonal projector. No invariance assertion about P
is needed to verify this algebraic resolution. -/
theorem coherentResolution_projected
    (P : Matrix (CoherentMagneticTuple n) (CoherentMagneticTuple n) ℂ)
    (hself : Pᴴ = P) (hidem : P * P = P) (a b : CoherentMagneticTuple n) :
    (∫ z, projectedCoherentEntry n P a b z ∂coherentTensorRayMeasure (ι := ι)) = P a b := by
  classical
  have hi (i j : CoherentMagneticTuple n) :
      Integrable (fun z => P a i * coherentTensorEntry n i j z * Pᴴ j b)
        (coherentTensorRayMeasure (ι := ι)) :=
    ((coherentTensorEntry_integrable n i j).const_mul _).mul_const _
  unfold projectedCoherentEntry
  rw [integral_finset_sum _ (fun i _ => integrable_finset_sum _ fun j _ => hi i j)]
  have row (i : CoherentMagneticTuple n) :
      (∫ z, ∑ j, P a i * coherentTensorEntry n i j z * Pᴴ j b
        ∂coherentTensorRayMeasure (ι := ι)) = P a i * Pᴴ i b := by
    rw [integral_finset_sum _ (fun j _ => hi i j)]
    simp_rw [integral_mul_const, integral_const_mul, coherentResolution_tensor]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      simp [Ne.symm hj]
    · simp
  simp_rw [row]
  change (P * Pᴴ) a b = P a b
  rw [hself, hidem]

end Tensor

end SpinSummability.GrowingCut
