import GrowingCutSU2Orbit
import GrowingCutCoherent

/-! Transport the physical spinor endpoints, including their fixed axis
frames, to the projective law already proved for normalized Haar measure. -/
namespace SpinSummability.GrowingCut

open Matrix Complex MeasureTheory Set
open scoped Matrix OnePoint LinearAlgebra.Projectivization

noncomputable def spinRotate (g : SpinRotation) (z : Spinor) : Spinor := g.val • z

theorem spinRotate_eq (g : SpinRotation) (z : Spinor) :
    spinRotate g z =
      (g.val 0 0*z.1+g.val 0 1*z.2,
        -(starRingEnd ℂ (g.val 0 1))*z.1+(starRingEnd ℂ (g.val 0 0))*z.2) := by
  rw [spinRotate, Matrix.fin_two_smul_prod, spinRotation_lower_left, spinRotation_lower_right]

theorem spinRotate_size (g : SpinRotation) (z : Spinor) :
    spinorSize (spinRotate g z) = spinorSize z := by
  let a := g.val 0 0
  let b := g.val 0 1
  have hab : normSq a + normSq b = 1 := spinRotation_unit g
  rw [spinRotate_eq]
  unfold spinorSize
  simp only [Complex.sq_norm]
  change normSq (a*z.1+b*z.2) + normSq (-(starRingEnd ℂ b)*z.1+(starRingEnd ℂ a)*z.2) =
    normSq z.1 + normSq z.2
  simp only [normSq_apply, add_re, add_im, mul_re, mul_im, neg_re, neg_im, conj_re, conj_im] at hab ⊢
  linear_combination (z.1.re*z.1.re+z.1.im*z.1.im+z.2.re*z.2.re+z.2.im*z.2.im)*hab

noncomputable def spinorRay (z : Spinor) : SpinRay :=
  if z.2 = 0 then ∞ else (z.1/z.2 : ℂ)

theorem spinorRay_of_projectivization (z : Spinor) (hz : z ≠ 0) :
    spinorRay z = (OnePoint.equivProjectivization ℂ).symm (Projectivization.mk ℂ z hz) := by
  obtain ⟨u,v⟩ := z
  rw [spinorRay, OnePoint.equivProjectivization_symm_apply_mk]
  simp only [div_eq_inv_mul]

theorem spinRotate_ne_zero (g : SpinRotation) {z : Spinor} (hz : z ≠ 0) :
    spinRotate g z ≠ 0 := by
  change spinRotationGL g • z ≠ 0
  exact (smul_ne_zero_iff_ne _).mpr hz

theorem spinorRay_rotate (g : SpinRotation) {z : Spinor} (hz : z ≠ 0) :
    spinorRay (spinRotate g z) = g • spinorRay z := by
  rw [spinorRay_of_projectivization _ (spinRotate_ne_zero g hz),
    spinorRay_of_projectivization _ hz]
  change (OnePoint.equivProjectivization ℂ).symm
    (Projectivization.mk ℂ (spinRotationGL g • z) _) =
    spinRotationGL g • (OnePoint.equivProjectivization ℂ).symm (Projectivization.mk ℂ z hz)
  calc
    _ = (OnePoint.equivProjectivization ℂ).symm
        (spinRotationGL g • Projectivization.mk ℂ z hz) :=
      congrArg (OnePoint.equivProjectivization ℂ).symm
        (Projectivization.smul_mk (spinRotationGL g) hz).symm
    _ = _ := by
      conv_rhs => rw [Equiv.smul_def, Equiv.apply_symm_apply]

theorem spinorRay_pole (z : Spinor) (hz : spinorSize z = 1) :
    spinRayPole (spinorRay z) = ‖z.1‖^2 := by
  unfold spinorRay
  by_cases h : z.2 = 0
  · have h₁ : ‖z.1‖^2 = 1 := by simpa [spinorSize,h] using hz
    simp [h, spinRayPole, h₁]
  · rw [if_neg h, spinRayPole_coe]
    unfold affinePole poleFromSquare
    rw [norm_div, div_pow]
    have hd : ‖z.2‖^2 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.mpr h)
    unfold spinorSize at hz
    field_simp
    nlinarith [sq_nonneg ‖z.1‖, sq_nonneg ‖z.2‖]

theorem spinorSize_unit_ne_zero {z : Spinor} (hz : spinorSize z = 1) : z ≠ 0 := by
  rintro rfl
  simp [spinorSize] at hz

theorem spinRotate_pole_framed (k g : SpinRotation) {z : Spinor} (hz : spinorSize z = 1) :
    ‖(spinRotate k (spinRotate g z)).1‖^2 = spinRayPole (k • (g • spinorRay z)) := by
  have hgz : spinorSize (spinRotate g z) = 1 := (spinRotate_size g z).trans hz
  rw [← spinorRay_pole _ ((spinRotate_size k _).trans hgz),
    spinorRay_rotate _ (spinorSize_unit_ne_zero hgz),
    spinorRay_rotate _ (spinorSize_unit_ne_zero hz)]

theorem spinRotation_haar_pole_framed (μ : Measure SpinRotation) [IsProbabilityMeasure μ]
    [Measure.IsMulRightInvariant μ] (k : SpinRotation) (x : SpinRay) :
    Measure.map (fun g : SpinRotation => spinRayPole (k • (g • x))) μ =
      volume.restrict (Ioo (0 : ℝ) 1) := by
  have hk : Measurable (k • · : SpinRay → SpinRay) := measurable_const_smul k
  have hg : Measurable (· • x : SpinRotation → SpinRay) := measurable_smul_const x
  change Measure.map (spinRayPole ∘ ((k • ·) ∘ (· • x))) μ = _
  rw [← Measure.map_map spinRayPole_measurable (hk.comp hg), ← Measure.map_map hk hg,
    spinRotation_haar_ray, spinRayProb_invariant]
  rw [← spinRotation_haar_ray μ x, Measure.map_map spinRayPole_measurable hg]
  exact spinRotation_haar_pole μ x

/-- The bound in the physical squared first-component norm, with an arbitrary
fixed SU(2) axis frame at the endpoint. -/
theorem spinRotate_haar_long_endpoint (μ : Measure SpinRotation) [IsProbabilityMeasure μ]
    [Measure.IsMulRightInvariant μ] (k : SpinRotation) {z : Spinor} (hz : spinorSize z = 1)
    (n : ℕ) {q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1/2) :
    Integrable (fun g : SpinRotation => endpointBound n (‖(spinRotate k (spinRotate g z)).1‖^2) q) μ ∧
      (∫ g : SpinRotation, endpointBound n (‖(spinRotate k (spinRotate g z)).1‖^2) q ∂μ) ≤
        8 / ((n : ℝ)+2) := by
  simp_rw [spinRotate_pole_framed k _ hz]
  let p := fun g : SpinRotation => spinRayPole (k • (g • spinorRay z))
  let f := fun t : ℝ => endpointBound n t q
  have hp : Measurable p := spinRayPole_measurable.comp
    ((measurable_const_smul (α := SpinRay) k).comp (measurable_smul_const (spinorRay z)))
  have hf : Continuous f := by unfold f endpointBound; fun_prop
  have hlaw : Measure.map p μ = volume.restrict (Ioo (0 : ℝ) 1) :=
    spinRotation_haar_pole_framed μ k (spinorRay z)
  have hi : IntervalIntegrable f volume 0 1 := hf.intervalIntegrable _ _
  have hi' : Integrable f (Measure.map p μ) := by
    rw [hlaw]
    exact hi.1.mono_set Ioo_subset_Ioc_self
  refine ⟨(integrable_map_measure hf.measurable.aestronglyMeasurable hp.aemeasurable).mp hi', ?_⟩
  change (∫ g : SpinRotation, f (p g) ∂μ) ≤ _
  rw [← integral_map hp.aemeasurable hf.measurable.aestronglyMeasurable, hlaw,
    restrict_Ioo_eq_restrict_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  exact long_endpoint_average n hq hq'

private theorem spinRotate_fixed_spinor_measurable (z : Spinor) :
    Measurable (fun g : SpinRotation => spinRotate g z) := by
  simp_rw [spinRotate_eq]
  exact (((spinRotation_entry_measurable 0 0).mul_const z.1).add
    ((spinRotation_entry_measurable 0 1).mul_const z.2)).prodMk
    ((((Complex.continuous_conj.measurable.comp (spinRotation_entry_measurable 0 1)).neg).mul_const z.1).add
      ((Complex.continuous_conj.measurable.comp (spinRotation_entry_measurable 0 0)).mul_const z.2))

private theorem spinRotate_fixed_rotation_measurable (g : SpinRotation) :
    Measurable (spinRotate g) := by
  change Measurable (fun z : Spinor => spinRotate g z)
  simp_rw [spinRotate_eq]
  fun_prop

theorem coherentAxisWedge_measurable_spinors (n : ℕ) (ρ r : ℝ) :
    Measurable (fun w : Spinor × Spinor => coherentAxisWedge n ρ r w.1 w.2) := by
  unfold coherentAxisWedge magneticPairing
  have hc (t : ℕ) : Continuous (fun z : Spinor => coherentComponents n z t) := by
    unfold coherentComponents spinorMonomial
    fun_prop
  apply Finset.measurable_sum
  intro t _
  exact (((Complex.continuous_conj.measurable.comp
    ((hc t).measurable.comp measurable_fst)).mul_const (chartBoostDiagonal n t ρ r)).mul
    ((hc t).measurable.comp measurable_snd))

private theorem framedAxisWedge_measurable (n : ℕ) (ρ r : ℝ)
    (k l : SpinRotation) (z w : Spinor) :
    Measurable (fun x : SpinRotation × SpinRotation =>
      coherentAxisWedge n ρ r (spinRotate k (spinRotate x.1 z))
        (spinRotate l (spinRotate x.2 w))) := by
  let f : SpinRotation → Spinor := spinRotate k ∘ (spinRotate · z)
  let h : SpinRotation → Spinor := spinRotate l ∘ (spinRotate · w)
  have hf : Measurable f := (spinRotate_fixed_rotation_measurable k).comp
    (spinRotate_fixed_spinor_measurable z)
  have hh : Measurable h := (spinRotate_fixed_rotation_measurable l).comp
    (spinRotate_fixed_spinor_measurable w)
  change Measurable ((fun w : Spinor × Spinor => coherentAxisWedge n ρ r w.1 w.2) ∘
    Prod.map f h)
  exact (coherentAxisWedge_measurable_spinors n ρ r).comp (hf.prodMap hh)

/-- Both independently rotated coherent endpoints of one long axis-chart
wedge yield inverse-spin factors. The axis frames are arbitrary and fixed. -/
theorem coherentAxisWedge_framed_haar_bound
    (μ : Measure SpinRotation) [IsProbabilityMeasure μ] [Measure.IsMulRightInvariant μ]
    (n : ℕ) (ρ : ℝ) {a r : ℝ} (ha : 0 ≤ a) (ha' : a < 1)
    (hr : Real.log 24 ≤ r) (k l : SpinRotation) {z w : Spinor}
    (hz : spinorSize z = 1) (hw : spinorSize w = 1) :
    let K := (4/(1-a))*Real.exp (-a*r)
    let A := fun x : SpinRotation × SpinRotation =>
      coherentAxisWedge n ρ r (spinRotate k (spinRotate x.1 z))
        (spinRotate l (spinRotate x.2 w))
    Integrable A (μ.prod μ) ∧
      (∫ x, ‖A x‖ ∂(μ.prod μ)) ≤ K * (8/((n : ℝ)+2))^2 := by
  let q := 12 * Real.exp (-r)
  let L := fun g : SpinRotation => endpointBound n (‖(spinRotate k (spinRotate g z)).1‖^2) q
  let R := fun g : SpinRotation => endpointBound n (‖(spinRotate l (spinRotate g w)).1‖^2) q
  intro K A
  have hq := longDamping_mem r hr
  obtain ⟨hL,hLa⟩ := spinRotate_haar_long_endpoint μ k hz n hq.1 hq.2
  obtain ⟨hR,hRa⟩ := spinRotate_haar_long_endpoint μ l hw n hq.1 hq.2
  have hK : 0 ≤ K := mul_nonneg (div_nonneg (by norm_num) (sub_nonneg.mpr ha'.le))
    (Real.exp_nonneg _)
  have hd (x : SpinRotation × SpinRotation) : ‖A x‖ ≤ K * (L x.1 * R x.2) := by
    rw [← mul_assoc]
    exact coherentAxisWedge_long_le n ρ ha ha' hr _ _
      ((spinRotate_size k _).trans ((spinRotate_size x.1 _).trans hz))
      ((spinRotate_size l _).trans ((spinRotate_size x.2 _).trans hw))
  have henv : Integrable (fun x : SpinRotation × SpinRotation => K * (L x.1 * R x.2)) (μ.prod μ) :=
    (Integrable.mul_prod hL hR).const_mul K
  have hA : Integrable A (μ.prod μ) :=
    henv.mono' (framedAxisWedge_measurable n ρ r k l z w).aestronglyMeasurable
      (ae_of_all _ hd)
  refine ⟨hA, (integral_mono hA.norm henv hd).trans ?_⟩
  rw [integral_const_mul, integral_prod_mul, sq]
  apply mul_le_mul_of_nonneg_left _ hK
  exact mul_le_mul hLa hRa (integral_nonneg fun _ => Real.sqrt_nonneg _) (by positivity)

end SpinSummability.GrowingCut
