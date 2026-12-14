import GrowingCutShortJetTransport
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Projective norm of mixed physical jets

The radial bounds are lifted to the exact projective probability.
Lorentz transport preserves the full norm, and bounded rapidity
keeps the adjoint word in a bounded set of directions.
-/
namespace SpinSummability.GrowingCut
open Complex Set MeasureTheory intervalIntegral
open scoped OnePoint

private theorem chart_ray_measurable :
    Measurable (fun p : ℝ × ℝ => spinorRay (chartSpinor p.1 p.2)) := by
  have hm : Measurable spinorRay := by
    unfold spinorRay
    exact Measurable.ite (measurable_snd (measurableSet_singleton 0)) measurable_const
      (spinRay_coe_measurable.comp (measurable_fst.div measurable_snd))
  have hc : Continuous (fun p : ℝ × ℝ => chartSpinor p.1 p.2) := by
    unfold chartSpinor
    fun_prop
  exact hm.comp hc.measurable

/-- In the open pole chart the second component is positive real.
The chart and affine representatives agree exactly, not merely up
to phase. -/
theorem spinRayUnitSection_chart (x θ : ℝ) (hx : x ∈ Ioo 0 1) :
    spinRayUnitSection (spinorRay (chartSpinor x θ)) = chartSpinor x θ := by
  let z := chartSpinor x θ
  let r := Real.sqrt (1 - x)
  have hr : 0 < r := Real.sqrt_pos.2 (sub_pos.mpr hx.2)
  have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have hzr : z.2 = (r : ℂ) := rfl
  have hZ : spinorSize z = 1 := chartSpinor_size x θ ⟨hx.1.le,hx.2.le⟩
  have hZ' : ‖z.1‖ ^ 2 + r ^ 2 = 1 := by
    simpa only [spinorSize, hzr, Complex.norm_real, Real.norm_of_nonneg hr.le] using hZ
  let w := z.1 / (r : ℂ)
  have hw : 1 + ‖w‖ ^ 2 = (r ^ 2)⁻¹ := by
    dsimp [w]
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hr.le, div_pow]
    rw [← one_div (r ^ 2)]
    apply (eq_div_iff (pow_ne_zero _ hr.ne')).2
    rw [add_mul, div_mul_cancel₀ _ (pow_ne_zero _ hr.ne')]
    linarith
  have hs : (Real.sqrt (1 + ‖w‖ ^ 2))⁻¹ = r := by
    rw [hw, Real.sqrt_inv, Real.sqrt_sq hr.le, inv_inv]
  change spinRayUnitSection (spinorRay z) = z
  unfold spinorRay
  rw [hzr, if_neg hrC, spinRayUnitSection_coe]
  change (↑((Real.sqrt (1 + ‖w‖ ^ 2))⁻¹) : ℂ) • ((w,1) : Spinor) = z
  rw [hs]
  apply Prod.ext
  · change (r : ℂ) * (z.1 / (r : ℂ)) = z.1
    rw [mul_comm, div_mul_cancel₀ _ hrC]
  · simpa using hzr.symm

noncomputable def poleChartMeasure : Measure (ℝ × ℝ) :=
  (volume.restrict (Ioc (0 : ℝ) 1)).prod (volume.restrict (Ioc (0 : ℝ) 1))

/-- Chart transport for a general measured spinor expression. -/
theorem projective_integral_eq_poleChart (F : Spinor → ℝ) (hm : Measurable F) :
    (∫ x, F (spinRayUnitSection x) ∂spinRayProb) =
      ∫ w : ℝ × ℝ, F (chartSpinor w.1 w.2) ∂poleChartMeasure := by
  change (∫ x, (F ∘ spinRayUnitSection) x ∂spinRayProb) = _
  unfold poleChartMeasure
  rw [← chartSpinor_ray_map, integral_map chart_ray_measurable.aemeasurable
    ((hm.comp spinRayUnitSection_measurable).aestronglyMeasurable)]
  apply MeasureTheory.integral_congr_ae
  have hx : ∀ᵐ p : ℝ × ℝ
      ∂((volume.restrict (Ioc (0 : ℝ) 1)).prod (volume.restrict (Ioc (0 : ℝ) 1))),
      p.1 ∈ Ioo (0 : ℝ) 1 := by
    apply (Measure.ae_prod_iff_ae_ae (measurableSet_Ioo.preimage measurable_fst)).2
    have hre : (volume : Measure ℝ).restrict (Ioc (0 : ℝ) 1) = volume.restrict (Ioo 0 1) :=
      Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm
    rw [hre]
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    exact Filter.Eventually.of_forall fun _ => hx
  filter_upwards [hx] with p hp
  simp only [Function.comp_apply, spinRayUnitSection_chart _ _ hp]

theorem measurable_jetMixed (n : ℕ) (ρ : ℝ) (ds : List JetDirection) (l : SpinJetLabel) :
    Measurable (jetMixed n ρ ds l) := by
  induction ds generalizing l with
  | nil =>
    simp only [jetMixed, jetBasis, scaledSpinJet]
    exact measurable_const.mul (measurable_spinJet _ _ _)
  | cons A ds ih =>
    simp only [jetMixed]
    exact Finset.measurable_sum _ fun i _ => measurable_const.mul (ih (jetNext l i))

theorem jetMixed_continuousAt (n : ℕ) (ρ : ℝ) (ds : List JetDirection) (l : SpinJetLabel)
    (z : Spinor) (hz : 0 < spinorSize z) : ContinuousAt (jetMixed n ρ ds l) z := by
  induction ds generalizing l with
  | nil =>
    simp only [jetMixed, jetBasis, scaledSpinJet]
    exact continuousAt_const.mul (spinJet_continuousAt _ _ _ z hz)
  | cons A ds ih =>
    simp only [jetMixed]
    have hs (s : Finset (Fin 8)) :
        ContinuousAt (fun w => ∑ i ∈ s, jetCoeff n ρ A.a A.u A.v l i *
          jetMixed n ρ ds (jetNext l i) w) z := by
      classical
      induction s using Finset.induction_on with
      | empty => simpa only [Finset.sum_empty] using (continuousAt_const : ContinuousAt (fun _ : Spinor => (0 : ℂ)) z)
      | @insert i s hi ihs =>
        simp only [Finset.sum_insert hi]
        exact (continuousAt_const.mul (ih (jetNext l i))).add ihs
    exact hs Finset.univ

theorem jetMixed_smul (n k : ℕ) (ρ : ℝ) (ds : List JetDirection) (l : SpinJetLabel)
    (hl : SpinJetWindow n k l.depth l.exponents) (c : ℂ) (z : Spinor)
    (hc : c ≠ 0) (hz : z ≠ 0) :
    jetMixed n ρ ds l (c • z) = spinHomogeneity n ρ c * jetMixed n ρ ds l z := by
  induction ds generalizing l k with
  | nil =>
    simp only [jetMixed, jetBasis, scaledSpinJet]
    rw [physicalSpinJet_smul n l.depth ρ l.exponents hl.1 hl.2.1 c z hc hz]
    ring
  | cons A ds ih =>
    simp only [jetMixed, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : jetCoeff n ρ A.a A.u A.v l i = 0
    · simp [hi]
    · have hh := jetNext_window hl ρ A.a A.u A.v i hi
      rw [ih (k+1) _ hh]
      ring

private theorem complex_coe_sq_norm (c : ℂ) :
    (↑(‖c‖ ^ 2) : ℂ) = star c * c := by
  rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.sq_norm]

private theorem jetHomogeneity_normSq (n : ℕ) (ρ : ℝ) (c : ℂ) (hc : c ≠ 0) :
    ‖spinHomogeneity n ρ c‖ ^ 2 = (‖c‖ ^ 4)⁻¹ := by
  have hh := physicalSpinJetPair_weight_four n 0 0 ρ ⟨0,n,0,0⟩ ⟨0,n,0,0⟩
    (by simp) (by simp) (by simp) (by simp) c ((0,1) : Spinor) hc (by simp)
  have hzero : spinJet (jetWeight n 0) ρ ⟨0,n,0,0⟩ ((0,1) : Spinor) = 1 := by
    simp [spinJet,spinJetMonomial,spinJetRadial,unitPhase,spinorSize]
  have he : star (spinHomogeneity n ρ c) * spinHomogeneity n ρ c = (↑((‖c‖ ^ 4)⁻¹) : ℂ) := by
    simpa only [physicalSpinJet_smul n 0 ρ ⟨0,n,0,0⟩ (by simp) (by simp) c (0,1) hc (by simp),
      hzero, mul_one, star_one] using hh
  rw [← complex_coe_sq_norm] at he
  exact Complex.ofReal_injective he

theorem jetMixed_sqNorm_weight_four (n k : ℕ) (ρ : ℝ) (ds : List JetDirection)
    (l : SpinJetLabel) (hl : SpinJetWindow n k l.depth l.exponents) :
    ProjectiveWeightFour (fun z => (↑(‖jetMixed n ρ ds l z‖ ^ 2) : ℂ)) := by
  intro c z hc hz
  simp only [jetMixed_smul n k ρ ds l hl c z hc hz, norm_mul, mul_pow,
    jetHomogeneity_normSq n ρ c hc, Complex.ofReal_mul]

noncomputable def jetProjectiveEnergy (n : ℕ) (F : Spinor → ℂ) : ℝ :=
  ((n : ℝ) + 1) * ∫ x, ‖F (spinRayUnitSection x)‖ ^ 2 ∂spinRayProb

theorem jetProjectiveEnergy_transport (n k : ℕ) (ρ : ℝ) (ds : List JetDirection)
    (l : SpinJetLabel) (hl : SpinJetWindow n k l.depth l.exponents) (g : LorentzSpin) :
    jetProjectiveEnergy n (lorentzSpinPull g (jetMixed n ρ ds l)) =
      jetProjectiveEnergy n (jetMixed n ρ ds l) := by
  let P (z : Spinor) : ℂ := ↑(‖jetMixed n ρ ds l z‖ ^ 2)
  have hm : Measurable P :=
    Complex.continuous_ofReal.measurable.comp ((measurable_jetMixed n ρ ds l).norm.pow_const _)
  have he := projectiveSpinIntegral_transport g P (jetMixed_sqNorm_weight_four n k ρ ds l hl) hm
  have he' : (↑(∫ x, ‖jetMixed n ρ ds l (g.val • spinRayUnitSection x)‖ ^ 2 ∂spinRayProb) : ℂ) =
      (↑(∫ x, ‖jetMixed n ρ ds l (spinRayUnitSection x)‖ ^ 2 ∂spinRayProb) : ℂ) := by
    simpa only [P, _root_.integral_complex_ofReal] using he
  exact congrArg (((n : ℝ) + 1) * ·) (Complex.ofReal_injective he')

private theorem jetMixed_chart_product_integrable (n : ℕ) (ρ : ℝ) (ds : List JetDirection)
    (l : SpinJetLabel) :
    Integrable (fun p : ℝ × ℝ => ‖jetMixed n ρ ds l (chartSpinor p.1 p.2)‖ ^ 2)
      poleChartMeasure := by
  have hchart : Continuous (fun p : ℝ × ℝ => chartSpinor p.1 p.2) := by
    unfold chartSpinor
    fun_prop
  have hc : ContinuousOn (fun p : ℝ × ℝ => ‖jetMixed n ρ ds l (chartSpinor p.1 p.2)‖ ^ 2)
      (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := by
    apply ContinuousOn.pow
    apply ContinuousOn.norm
    intro p hp
    have hs : 0 < spinorSize (chartSpinor p.1 p.2) := by
      rw [chartSpinor_size _ _ hp.1]
      norm_num
    exact (ContinuousAt.comp (f := fun p : ℝ × ℝ => chartSpinor p.1 p.2)
      (jetMixed_continuousAt _ _ _ _ _ hs) (hchart.continuousAt (x := p))).continuousWithinAt
  unfold poleChartMeasure
  rw [Measure.prod_restrict]
  refine (hc.integrableOn_compact (μ := volume.prod volume) (isCompact_Icc.prod isCompact_Icc)).mono_set ?_
  exact Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self

theorem jetProjectiveEnergy_eq_angular (n : ℕ) (ρ : ℝ) (ds : List JetDirection)
    (l : SpinJetLabel) :
    jetProjectiveEnergy n (jetMixed n ρ ds l) =
      ∫ θ in (0 : ℝ)..1, jetChartEnergy n θ (jetMixed n ρ ds l) := by
  unfold jetProjectiveEnergy
  rw [projective_integral_eq_poleChart _ ((measurable_jetMixed n ρ ds l).norm.pow_const _)]
  have hp := jetMixed_chart_product_integrable n ρ ds l
  unfold poleChartMeasure at hp ⊢
  rw [integral_prod_symm _ hp]
  simp only [jetChartEnergy, intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
    MeasureTheory.integral_const_mul]

noncomputable def jetProjectiveBudget (N : ℕ) : ℝ :=
  (((2 * N : ℕ) : ℝ) + 1) ^ (2 * N + 1) * ((2 * N).factorial : ℝ)

theorem jetProjectiveEnergy_initial_le (n : ℕ) (γ M : ℝ) (hM : 0 ≤ M)
    (ds : List JetDirection) (hds : ∀ D ∈ ds, D.size ≤ M) :
    jetProjectiveEnergy n (jetMixed n (γ * n / 2) ds (initialJetLabel n)) ≤
      jetProjectiveBudget ds.length *
        (128 * (1 + |γ| + (ds.length : ℝ)) * M * jetRoot n) ^ (2 * ds.length) := by
  let B := jetProjectiveBudget ds.length *
        (128 * (1 + |γ| + (ds.length : ℝ)) * M * jetRoot n) ^ (2 * ds.length)
  let F (θ : ℝ) := jetChartEnergy n θ (jetMixed n (γ * n / 2) ds (initialJetLabel n))
  rw [jetProjectiveEnergy_eq_angular]
  have hbound (θ : ℝ) : F θ ≤ B :=
    jetMixed_energy_le n ds.length 0 γ θ M hM ds hds _ (SpinJetWindow.initial n) (by simp)
  have hi : IntervalIntegrable F volume 0 1 := by
    have hp := jetMixed_chart_product_integrable n (γ * n / 2) ds (initialJetLabel n)
    unfold poleChartMeasure at hp
    have hinner := hp.integral_prod_right
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)]
    simpa only [F, jetChartEnergy, intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
      using hinner.const_mul ((n : ℝ) + 1)
  have he := intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1)
    hi (intervalIntegral.intervalIntegrable_const (c := B)) (fun θ _ => hbound θ)
  simpa only [F, intervalIntegral.integral_const, sub_zero, one_smul] using he

/-- The bounded-rapidity transported moment profiles have the same
projective norm scaling as at the pole. -/
theorem jetProjectiveEnergy_ad_transport_le (n : ℕ) (γ M R : ℝ) (hM : 0 ≤ M)
    (ds : List JetDirection) (hds : ∀ D ∈ ds, D.size ≤ M)
    (g : LorentzSpin) (hg : lorentzRapidity g ≤ R) :
    let N := ds.length
    let Mg := (1 + 24 * Real.cosh R) * M
    jetProjectiveEnergy n
      (lorentzSpinPull g (jetMixed n (γ * n / 2) (ds.map (fun D => D.ad g)) (initialJetLabel n))) ≤
      jetProjectiveBudget N * (128 * (1 + |γ| + (N : ℝ)) * Mg * jetRoot n) ^ (2 * N) := by
  dsimp only
  rw [jetProjectiveEnergy_transport n 0 _ _ _ (SpinJetWindow.initial n)]
  have hK : 0 ≤ 1 + 24 * Real.cosh R := by positivity [Real.cosh_pos R]
  have hD (E : JetDirection) (hE : E ∈ ds.map (fun D => D.ad g)) :
      E.size ≤ (1 + 24 * Real.cosh R) * M := by
    obtain ⟨D, hD, rfl⟩ := List.mem_map.mp hE
    exact (D.ad_size_le_of_rapidity g hg).trans
      (mul_le_mul_of_nonneg_left (hds D hD) hK)
  simpa only [List.length_map] using jetProjectiveEnergy_initial_le n γ _
    (mul_nonneg hK hM) _ hD

/-- An actual mixed derivative can be represented by the jet sum
inside the transported physical norm, including on the ray sampler. -/
theorem physicalJetProjectiveEnergy_pull_eq (n : ℕ) (ρ : ℝ) (ds : List JetDirection)
    (g : LorentzSpin) :
    jetProjectiveEnergy n (lorentzSpinPull g (physicalJetMixed n ρ ds)) =
      jetProjectiveEnergy n (lorentzSpinPull g (jetMixed n ρ ds (initialJetLabel n))) := by
  unfold jetProjectiveEnergy
  congr 1
  apply MeasureTheory.integral_congr_ae
  filter_upwards [spinRayUnitSection_ae_shell] with x hx
  have hz : 0 < spinorSize (spinRayUnitSection x) := by
    rw [show spinorSize (spinRayUnitSection x) = 1 from hx]
    norm_num
  have hgz := (JetSpinPath.fixed g).pos_at 0 _ hz
  change 0 < spinorSize (g.val • spinRayUnitSection x) at hgz
  simp only [lorentzSpinPull]
  rw [physicalJetMixed_eq _ _ _ _ hgz]

theorem physicalJetProjectiveEnergy_ad_transport_le (n : ℕ) (γ M R : ℝ) (hM : 0 ≤ M)
    (ds : List JetDirection) (hds : ∀ D ∈ ds, D.size ≤ M) (g : LorentzSpin)
    (hg : lorentzRapidity g ≤ R) :
    let N := ds.length
    let Mg := (1 + 24 * Real.cosh R) * M
    jetProjectiveEnergy n
      (lorentzSpinPull g (physicalJetMixed n (γ * n / 2) (ds.map (fun D => D.ad g)))) ≤
      jetProjectiveBudget N * (128 * (1 + |γ| + (N : ℝ)) * Mg * jetRoot n) ^ (2 * N) := by
  dsimp only
  rw [physicalJetProjectiveEnergy_pull_eq]
  exact jetProjectiveEnergy_ad_transport_le n γ M R hM ds hds g hg

end SpinSummability.GrowingCut
