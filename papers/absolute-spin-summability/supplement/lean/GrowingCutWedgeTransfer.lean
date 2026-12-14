import GrowingCutCovariance

/-! The normalized projective coherent wedge agrees with the axis-chart
magnetic pairing. Off-diagonal terms vanish by the checked azimuth integral. -/
namespace SpinSummability.GrowingCut

open Complex MeasureTheory Set
open scoped Matrix

private theorem spinorSize_pos_of_ne_zero {z : Spinor} (hz : z ≠ 0) : 0 < spinorSize z := by
  have h₀ : 0 ≤ spinorSize z := by unfold spinorSize; positivity
  apply lt_of_le_of_ne h₀
  intro h
  unfold spinorSize at h
  have h₁ : ‖z.1‖ = 0 := by nlinarith [sq_nonneg ‖z.2‖]
  have h₂ : ‖z.2‖ = 0 := by nlinarith [sq_nonneg ‖z.1‖]
  exact hz (Prod.ext (norm_eq_zero.mp h₁) (norm_eq_zero.mp h₂))

private theorem chartSpinor_ne_zero (x θ : ℝ) : chartSpinor x θ ≠ 0 := by
  intro h
  by_cases hx : 0 < x
  · have h₁ := congrArg Prod.fst h
    have hsq := chartSpinor_first x θ hx.le
    rw [h₁] at hsq
    exact hx.ne' (by simpa using hsq.symm)
  · have h₂ := congrArg Prod.snd h
    change (↑(Real.sqrt (1-x)) : ℂ) = 0 at h₂
    have hp : 0 < Real.sqrt (1-x) := Real.sqrt_pos.2 (by linarith)
    exact hp.ne' (by exact_mod_cast h₂)

private theorem axisBoost_ne_zero (r : ℝ) {z : Spinor} (hz : z ≠ 0) :
    axisBoost r z ≠ 0 := by
  rw [← spinBoostMatrix_action]
  change Matrix.SpecialLinearGroup.toGL (spinBoost r) • z ≠ 0
  exact (smul_ne_zero_iff_ne _).mpr hz

private theorem continuous_homogeneousMonomial_map {X : Type*} [TopologicalSpace X]
    (n t : ℕ) (ρ : ℝ) {z : X → Spinor} (hz : Continuous z) (hn : ∀ x, z x ≠ 0) :
    Continuous (fun x => homogeneousMonomial n t ρ (z x)) := by
  have hs : Continuous (fun x => spinorSize (z x)) := by unfold spinorSize; fun_prop
  have hl : Continuous (fun x => Real.log (spinorSize (z x))) := by
    rw [continuous_iff_continuousAt]
    intro x
    have hlog : ContinuousAt Real.log (spinorSize (z x)) :=
      Real.continuousAt_log (spinorSize_pos_of_ne_zero (hn x)).ne'
    exact ContinuousAt.comp' (f := fun y : X => spinorSize (z y)) hlog hs.continuousAt
  have hm : Continuous (fun x => spinorMonomial n t (z x)) := by
    unfold spinorMonomial
    fun_prop
  unfold homogeneousMonomial unitPhase
  simp_rw [Real.rpow_def_of_pos (spinorSize_pos_of_ne_zero (hn _))]
  fun_prop

private noncomputable def chartMagneticPair (n t u : ℕ) (ρ r : ℝ) (w : ℝ × ℝ) : ℂ :=
  star (homogeneousMonomial n t ρ (chartSpinor w.1 w.2)) *
    homogeneousMonomial n u ρ (axisBoost r (chartSpinor w.1 w.2))

private theorem chartMagneticPair_continuous (n t u : ℕ) (ρ r : ℝ) :
    Continuous (chartMagneticPair n t u ρ r) := by
  have hc : Continuous (fun w : ℝ × ℝ => chartSpinor w.1 w.2) := by
    unfold chartSpinor
    fun_prop
  have hb : Continuous (fun w : ℝ × ℝ => axisBoost r (chartSpinor w.1 w.2)) := by
    unfold axisBoost
    fun_prop
  exact (Complex.continuous_conj.comp
    (continuous_homogeneousMonomial_map n t ρ hc (fun w => chartSpinor_ne_zero w.1 w.2))).mul
    (continuous_homogeneousMonomial_map n u ρ hb
      (fun w => axisBoost_ne_zero r (chartSpinor_ne_zero w.1 w.2)))

private noncomputable def chartMeasure : Measure (ℝ × ℝ) :=
  (volume.restrict (Ioc (0 : ℝ) 1)).prod (volume.restrict (Ioc (0 : ℝ) 1))

private theorem chartMagneticPair_integrable (n t u : ℕ) (ρ r : ℝ) :
    Integrable (chartMagneticPair n t u ρ r) chartMeasure := by
  unfold chartMeasure
  rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
  exact ((chartMagneticPair_continuous n t u ρ r).continuousOn.integrableOn_compact
    (isCompact_Icc.prod isCompact_Icc)).mono_set (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)

private theorem chartMagneticPair_integral (n t u : ℕ) (ρ r : ℝ) :
    (∫ w, chartMagneticPair n t u ρ r w ∂chartMeasure) =
      ∫ x in (0 : ℝ)..1, ∫ θ in (0 : ℝ)..1, chartMagneticPair n t u ρ r (x,θ) := by
  change (∫ w, chartMagneticPair n t u ρ r w ∂((volume.restrict (Ioc (0 : ℝ) 1)).prod
    (volume.restrict (Ioc (0 : ℝ) 1)))) = _
  rw [integral_prod _ (chartMagneticPair_integrable n t u ρ r)]
  simp only [intervalIntegral.integral_of_le zero_le_one]

private theorem chartMagneticPair_off (n t u : ℕ) (ρ r : ℝ) (h : t ≠ u) :
    (∫ w, chartMagneticPair n t u ρ r w ∂chartMeasure) = 0 := by
  rw [chartMagneticPair_integral]
  simp only [chartMagneticPair,chart_axis_off_diagonal n t u h ρ r,
    intervalIntegral.integral_zero]

private noncomputable def magneticCoeff (n t : ℕ) (z : Spinor) : ℂ :=
  (n.choose t : ℂ) * spinorMonomial n t z

private theorem coherentWedge_axis_expand (n : ℕ) (ρ r : ℝ)
    (outgoing incoming : Spinor) (w : ℝ × ℝ) :
    lorentzWedgeIntegrand n ρ (spinBoost r) outgoing incoming (chartSpinor w.1 w.2) =
      ∑ t ∈ Finset.range (n+1), ∑ u ∈ Finset.range (n+1),
        (star (magneticCoeff n t outgoing) * magneticCoeff n u incoming) *
          chartMagneticPair n t u ρ r w := by
  have hz := chartSpinor_ne_zero w.1 w.2
  unfold lorentzWedgeIntegrand
  change star (coherentHomogeneous n ρ outgoing (chartSpinor w.1 w.2)) *
    coherentHomogeneous n ρ incoming (spinBoostMatrix r • chartSpinor w.1 w.2) = _
  rw [spinBoostMatrix_action, coherentHomogeneous_eq_magnetic_sum _ _ _ _ (spinorSize_pos_of_ne_zero hz),
    coherentHomogeneous_eq_magnetic_sum _ _ _ _ (spinorSize_pos_of_ne_zero (axisBoost_ne_zero r hz))]
  simp only [star_sum,Finset.sum_mul_sum]
  apply Finset.sum_congr rfl
  intro t _
  apply Finset.sum_congr rfl
  intro u _
  unfold magneticCoeff chartMagneticPair
  rw [StarMul.star_mul]
  ring

private theorem axis_diagonal_coeff (n t : ℕ) (ρ r : ℝ) (outgoing incoming : Spinor) :
    (↑(n+1 : ℕ) : ℂ) *
      ((star (magneticCoeff n t outgoing) * magneticCoeff n t incoming) *
        ∫ w, chartMagneticPair n t t ρ r w ∂chartMeasure) =
      star (coherentComponents n outgoing t) * chartBoostDiagonal n t ρ r *
        coherentComponents n incoming t := by
  rw [chartMagneticPair_integral]
  unfold coherentComponents magneticCoeff chartBoostDiagonal chartMagneticPair
  let c : ℂ := ((Real.sqrt (n.choose t)) : ℂ)
  have hc : c*c = (n.choose t : ℂ) := by
    dsimp [c]
    rw [← Complex.ofReal_mul, ← sq, Real.sq_sqrt (Nat.cast_nonneg _)]
    norm_cast
  simp only [Nat.cast_mul, Complex.ofReal_mul, Complex.ofReal_natCast, StarMul.star_mul, Complex.star_def,
    Complex.conj_natCast, Complex.conj_ofReal]
  change (↑(n+1 : ℕ) : ℂ) *
      ((star (spinorMonomial n t outgoing) * (n.choose t : ℂ) *
        ((n.choose t : ℂ) * spinorMonomial n t incoming)) * _) =
    star (spinorMonomial n t outgoing) * c * (((↑(n+1 : ℕ) : ℂ) * (n.choose t : ℂ)) * _) *
      (c * spinorMonomial n t incoming)
  rw [← hc]
  ring

/-- The general Lorentzian projective wedge, evaluated at an axis boost,
is precisely the normalized coherent magnetic pairing already bounded. -/
theorem coherentLorentzWedge_axis (n : ℕ) (ρ r : ℝ) (outgoing incoming : Spinor) :
    coherentLorentzWedge n ρ (spinBoost r) outgoing incoming =
      coherentAxisWedge n ρ r outgoing incoming := by
  rw [coherentLorentzWedge_chart]
  change (↑(n+1 : ℕ) : ℂ) *
      (∫ w, lorentzWedgeIntegrand n ρ (spinBoost r) outgoing incoming (chartSpinor w.1 w.2)
        ∂chartMeasure) = _
  simp_rw [coherentWedge_axis_expand]
  rw [integral_finset_sum]
  swap
  · intro t _
    exact integrable_finset_sum _ (fun u _ => (chartMagneticPair_integrable n t u ρ r).const_mul _)
  have hrow (t : ℕ) (ht : t ∈ Finset.range (n+1)) :
      (∫ w, ∑ u ∈ Finset.range (n+1), (star (magneticCoeff n t outgoing) *
          magneticCoeff n u incoming) * chartMagneticPair n t u ρ r w ∂chartMeasure) =
        (star (magneticCoeff n t outgoing) * magneticCoeff n t incoming) *
          ∫ w, chartMagneticPair n t t ρ r w ∂chartMeasure := by
    rw [integral_finset_sum _ (fun u _ => (chartMagneticPair_integrable n t u ρ r).const_mul _)]
    simp_rw [integral_const_mul]
    exact Finset.sum_eq_single_of_mem t ht (fun u _ h => by rw [chartMagneticPair_off n t u ρ r h.symm,mul_zero])
  rw [Finset.mul_sum]
  unfold coherentAxisWedge magneticPairing
  apply Finset.sum_congr rfl
  intro t ht
  rw [hrow t ht,axis_diagonal_coeff]

/-- Long-rapidity pointwise bound for the actual Lorentzian coherent wedge,
with two rotated endpoint factors from the intrinsic Cartan decomposition. -/
theorem coherentLorentzWedge_long_le (n : ℕ) (ρ : ℝ) (g : LorentzSpin) {a : ℝ}
    (ha : 0 ≤ a) (ha' : a < 1) (hr : Real.log 24 ≤ lorentzRapidity g) :
    ∃ k l : SpinRotation, ∀ outgoing incoming : Spinor,
      spinorSize outgoing = 1 → spinorSize incoming = 1 →
      ‖coherentLorentzWedge n ρ g outgoing incoming‖ ≤
        ((4/(1-a))*Real.exp (-a*lorentzRapidity g)) *
          endpointBound n (‖(spinRotate (spinRotationTranspose l⁻¹) outgoing).1‖^2)
            (12*Real.exp (-lorentzRapidity g)) *
          endpointBound n (‖(spinRotate (spinRotationTranspose k) incoming).1‖^2)
            (12*Real.exp (-lorentzRapidity g)) := by
  obtain ⟨k,l,hkl⟩ := coherentLorentzWedge_reduce_to_boost n ρ g
  refine ⟨k,l,fun outgoing incoming ho hi => ?_⟩
  rw [hkl,coherentLorentzWedge_axis]
  exact coherentAxisWedge_long_le n ρ ha ha' hr _ _
    ((spinRotate_size _ _).trans ho) ((spinRotate_size _ _).trans hi)

end SpinSummability.GrowingCut
