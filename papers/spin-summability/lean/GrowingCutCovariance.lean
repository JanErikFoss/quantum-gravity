import GrowingCutCartan

/-! The physical coherent wedge integral and its compact-frame covariance.
The two coherent spinors use the bilinear magnetic-component convention,
so moving a matrix from the integration spinor to an endpoint transposes it. -/
namespace SpinSummability.GrowingCut

open Complex Matrix MeasureTheory
open scoped Matrix OnePoint LinearAlgebra.Projectivization

noncomputable def spinorBilinear (w z : Spinor) : ℂ := w.1*z.1+w.2*z.2

private theorem spinorBilinear_smul (w z : Spinor) (c : ℂ) :
    spinorBilinear w (c • z) = c * spinorBilinear w z := by
  change w.1*(c*z.1)+w.2*(c*z.2) = c*(w.1*z.1+w.2*z.2)
  ring

private theorem spinorSize_smul (z : Spinor) (c : ℂ) :
    spinorSize (c • z) = ‖c‖^2 * spinorSize z := by
  change ‖c*z.1‖^2+‖c*z.2‖^2 = ‖c‖^2*(‖z.1‖^2+‖z.2‖^2)
  simp only [norm_mul, mul_pow, mul_add]

noncomputable def coherentHomogeneous (n : ℕ) (ρ : ℝ) (w z : Spinor) : ℂ :=
  (↑(Real.exp ((-1-(n : ℝ)/2) * Real.log (spinorSize z))) : ℂ) *
    unitPhase ρ (spinorSize z) * spinorBilinear w z ^ n

private theorem coherentHomogeneous_unit_smul (n : ℕ) (ρ : ℝ) (w z : Spinor) (c : ℂ)
    (hc : ‖c‖ = 1) :
    coherentHomogeneous n ρ w (c • z) = c^n * coherentHomogeneous n ρ w z := by
  have hsize : spinorSize (c • z) = spinorSize z := by rw [spinorSize_smul,hc,one_pow,one_mul]
  rw [coherentHomogeneous, hsize, spinorBilinear_smul, mul_pow]
  unfold coherentHomogeneous
  ring

private theorem coherentHomogeneous_measurable (n : ℕ) (ρ : ℝ) (w : Spinor) :
    Measurable (coherentHomogeneous n ρ w) := by
  have hs : Measurable spinorSize := by unfold spinorSize; fun_prop
  have hl := Real.measurable_log.comp hs
  have hb : Measurable (spinorBilinear w) := by unfold spinorBilinear; fun_prop
  have ha : Measurable (fun z => ((Real.exp ((-1-(n : ℝ)/2) * Real.log (spinorSize z))) : ℂ)) :=
    Complex.continuous_ofReal.measurable.comp (hl.const_mul _).exp
  have hp : Measurable (fun z => unitPhase ρ (spinorSize z)) := by
    unfold unitPhase
    exact Complex.continuous_exp.measurable.comp
      ((Complex.continuous_ofReal.measurable.comp (hl.const_mul ρ)).mul_const Complex.I)
  exact (ha.mul hp).mul (hb.pow_const n)

def spinRotationTranspose (k : SpinRotation) : SpinRotation :=
  spinRotationOf (k.val 0 0) (k.val 1 0) (by
    rw [spinRotation_lower_left, normSq_neg, normSq_conj]
    exact spinRotation_unit k)

theorem spinRotationTranspose_val (k : SpinRotation) :
    (spinRotationTranspose k).val = k.valᵀ := by
  ext i j
  fin_cases i <;> fin_cases j
  · rfl
  · rfl
  · change -(starRingEnd ℂ (k.val 1 0)) = k.val 0 1
    rw [spinRotation_lower_left, map_neg, neg_neg, starRingEnd_apply, starRingEnd_apply, star_star]
  · exact (spinRotation_lower_right k).symm

private theorem spinorBilinear_transpose (k : SpinRotation) (w z : Spinor) :
    spinorBilinear w (spinRotate k z) = spinorBilinear (spinRotate (spinRotationTranspose k) w) z := by
  unfold spinRotate
  rw [spinRotationTranspose_val, Matrix.fin_two_smul_prod, Matrix.fin_two_smul_prod]
  simp only [spinorBilinear, Matrix.transpose_apply]
  ring

theorem coherentHomogeneous_rotate (n : ℕ) (ρ : ℝ) (k : SpinRotation) (w z : Spinor) :
    coherentHomogeneous n ρ w (spinRotate k z) =
      coherentHomogeneous n ρ (spinRotate (spinRotationTranspose k) w) z := by
  simp only [coherentHomogeneous, spinRotate_size, spinorBilinear_transpose]

private noncomputable def affineUnit (z : ℂ) : Spinor :=
  let c : ℂ := (Real.sqrt (1+‖z‖^2))⁻¹
  (c*z,c)

private theorem affineUnit_size (z : ℂ) : spinorSize (affineUnit z) = 1 := by
  have h : 0 < Real.sqrt (1+‖z‖^2) := Real.sqrt_pos.2 (by positivity)
  unfold affineUnit spinorSize
  dsimp
  rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg h.le, mul_pow, inv_pow,
    Real.sq_sqrt (by positivity)]
  field_simp
  ring

private theorem affineUnit_ray (z : ℂ) : spinorRay (affineUnit z) = (z : SpinRay) := by
  have h : (↑(Real.sqrt (1+‖z‖^2)) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.2 (by positivity : 0 < 1+‖z‖^2)).ne'
  unfold affineUnit spinorRay
  dsimp
  rw [if_neg (inv_ne_zero h), mul_comm, mul_div_cancel_right₀ _ (inv_ne_zero h)]

private noncomputable def spinRayUnit : SpinRay → Spinor :=
  Function.extend (fun z : ℂ => (z : SpinRay)) affineUnit (fun _ => (1,0))

private theorem spinRayUnit_measurable : Measurable spinRayUnit := by
  apply OnePoint.isOpenEmbedding_coe.measurableEmbedding.measurable_extend _ measurable_const
  unfold affineUnit
  fun_prop

private theorem spinRayUnit_coe (z : ℂ) : spinRayUnit (z : SpinRay) = affineUnit z :=
  OnePoint.coe_injective.extend_apply _ _ _

private theorem spinRayUnit_infty : spinRayUnit (∞ : SpinRay) = (1,0) := by
  unfold spinRayUnit
  apply Function.extend_apply'
  rintro ⟨x,hx⟩
  exact OnePoint.coe_ne_infty x hx

private theorem spinRayUnit_size (x : SpinRay) : spinorSize (spinRayUnit x) = 1 := by
  cases x using OnePoint.rec with
  | infty => simp [spinRayUnit_infty,spinorSize]
  | coe z => rw [spinRayUnit_coe,affineUnit_size]

private theorem spinRayUnit_ray (x : SpinRay) : spinorRay (spinRayUnit x) = x := by
  cases x using OnePoint.rec with
  | infty => simp [spinRayUnit_infty,spinorRay]
  | coe z => rw [spinRayUnit_coe,affineUnit_ray]

private theorem scaled_of_unit_same_ray {u v : Spinor} (hu : spinorSize u = 1)
    (hv : spinorSize v = 1) (he : spinorRay u = spinorRay v) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ c • v = u := by
  have hnu := spinorSize_unit_ne_zero hu
  have hnv := spinorSize_unit_ne_zero hv
  rw [spinorRay_of_projectivization _ hnu, spinorRay_of_projectivization _ hnv] at he
  obtain ⟨c,hc⟩ := (Projectivization.mk_eq_mk_iff' ℂ u v hnu hnv).mp
    ((OnePoint.equivProjectivization ℂ).symm.injective he)
  have hs := congrArg spinorSize hc
  rw [spinorSize_smul,hv,hu,mul_one] at hs
  exact ⟨c,by nlinarith [norm_nonneg c],hc⟩

noncomputable def lorentzWedgeIntegrand (n : ℕ) (ρ : ℝ) (g : LorentzSpin)
    (outgoing incoming z : Spinor) : ℂ :=
  star (coherentHomogeneous n ρ outgoing z) *
    coherentHomogeneous n ρ incoming (g.val • z)

private theorem lorentzWedgeIntegrand_unit_smul (n : ℕ) (ρ : ℝ) (g : LorentzSpin)
    (outgoing incoming z : Spinor) (c : ℂ) (hc : ‖c‖ = 1) :
    lorentzWedgeIntegrand n ρ g outgoing incoming (c • z) =
      lorentzWedgeIntegrand n ρ g outgoing incoming z := by
  have hcn : ‖c^n‖ = 1 := by simp [norm_pow,hc]
  have hprod : star (c^n) * c^n = 1 := by
    rw [mul_comm, ← starRingEnd_apply, Complex.mul_conj, ← Complex.sq_norm, hcn, one_pow,
      Complex.ofReal_one]
  unfold lorentzWedgeIntegrand
  rw [smul_comm g.val c z, coherentHomogeneous_unit_smul _ _ _ _ _ hc,
    coherentHomogeneous_unit_smul _ _ _ _ _ hc, StarMul.star_mul]
  calc
    _ = (star (c^n) * c^n) *
        (star (coherentHomogeneous n ρ outgoing z) *
          coherentHomogeneous n ρ incoming (g.val • z)) := by ring
    _ = _ := by rw [hprod,one_mul]

private theorem lorentzWedgeIntegrand_same_ray (n : ℕ) (ρ : ℝ) (g : LorentzSpin)
    (outgoing incoming : Spinor) {u v : Spinor} (hu : spinorSize u = 1)
    (hv : spinorSize v = 1) (he : spinorRay u = spinorRay v) :
    lorentzWedgeIntegrand n ρ g outgoing incoming u =
      lorentzWedgeIntegrand n ρ g outgoing incoming v := by
  obtain ⟨c,hc,hcv⟩ := scaled_of_unit_same_ray hu hv he
  rw [← hcv, lorentzWedgeIntegrand_unit_smul _ _ _ _ _ _ _ hc]

/-- The normalized projective integral of the two lowest-type coherent sections. -/
noncomputable def coherentLorentzWedge (n : ℕ) (ρ : ℝ) (g : LorentzSpin)
    (outgoing incoming : Spinor) : ℂ :=
  (↑(n+1 : ℕ) : ℂ) *
    ∫ x, lorentzWedgeIntegrand n ρ g outgoing incoming (spinRayUnit x) ∂spinRayProb

private theorem lorentzWedgeIntegrand_measurable (n : ℕ) (ρ : ℝ) (g : LorentzSpin)
    (outgoing incoming : Spinor) :
    Measurable (lorentzWedgeIntegrand n ρ g outgoing incoming) := by
  have hg : Measurable (fun z : Spinor => g.val • z) := by
    simp_rw [Matrix.fin_two_smul_prod]
    fun_prop
  exact (Complex.continuous_conj.measurable.comp
    (coherentHomogeneous_measurable n ρ outgoing)).mul
    ((coherentHomogeneous_measurable n ρ incoming).comp hg)

private theorem coherentHomogeneous_joint_measurable (n : ℕ) (ρ : ℝ) :
    Measurable (fun w : Spinor × Spinor => coherentHomogeneous n ρ w.1 w.2) := by
  have hs : Measurable (fun w : Spinor × Spinor => spinorSize w.2) := by
    unfold spinorSize
    fun_prop
  have hl := Real.measurable_log.comp hs
  have hb : Measurable (fun w : Spinor × Spinor => spinorBilinear w.1 w.2) := by
    unfold spinorBilinear
    fun_prop
  have ha : Measurable (fun w : Spinor × Spinor =>
      ((Real.exp ((-1-(n : ℝ)/2) * Real.log (spinorSize w.2))) : ℂ)) :=
    Complex.continuous_ofReal.measurable.comp (hl.const_mul _).exp
  have hp : Measurable (fun w : Spinor × Spinor => unitPhase ρ (spinorSize w.2)) := by
    unfold unitPhase
    exact Complex.continuous_exp.measurable.comp
      ((Complex.continuous_ofReal.measurable.comp (hl.const_mul ρ)).mul_const Complex.I)
  exact (ha.mul hp).mul (hb.pow_const n)

theorem lorentzSpin_action_measurable : Measurable (fun w : LorentzSpin × Spinor => w.1.val • w.2) := by
  simp_rw [Matrix.fin_two_smul_prod]
  have h (i j : Fin 2) := (lorentzSpin_entry_measurable i j).comp
    (measurable_fst : Measurable (Prod.fst : LorentzSpin × Spinor → LorentzSpin))
  have h₁ := measurable_fst.comp (measurable_snd : Measurable (Prod.snd : LorentzSpin × Spinor → Spinor))
  have h₂ := measurable_snd.comp (measurable_snd : Measurable (Prod.snd : LorentzSpin × Spinor → Spinor))
  exact (((h 0 0).mul h₁).add ((h 0 1).mul h₂)).prodMk
    (((h 1 0).mul h₁).add ((h 1 1).mul h₂))

set_option maxHeartbeats 800000 in
/-- Measurability in the relative group matrix and in both spinors,
before choosing any Cartan decomposition. -/
theorem coherentLorentzWedge_joint_measurable (n : ℕ) (ρ : ℝ) :
    Measurable (fun y : LorentzSpin × (Spinor × Spinor) =>
      coherentLorentzWedge n ρ y.1 y.2.1 y.2.2) := by
  let X := LorentzSpin × (Spinor × Spinor)
  let F := fun w : X × SpinRay =>
    lorentzWedgeIntegrand n ρ w.1.1 w.1.2.1 w.1.2.2 (spinRayUnit w.2)
  have hm : Measurable F := by
    have hG : Measurable (fun w : X × SpinRay => w.1.1) := measurable_fst.comp measurable_fst
    have hu : Measurable (fun w : X × SpinRay => w.1.2.1) :=
      measurable_fst.comp (measurable_snd.comp measurable_fst)
    have hv : Measurable (fun w : X × SpinRay => w.1.2.2) :=
      measurable_snd.comp (measurable_snd.comp measurable_fst)
    have hZ : Measurable (fun w : X × SpinRay => spinRayUnit w.2) :=
      spinRayUnit_measurable.comp measurable_snd
    let B : X × SpinRay → LorentzSpin × Spinor := fun w => (w.1.1, spinRayUnit w.2)
    let A : LorentzSpin × Spinor → Spinor := fun w => w.1.val • w.2
    have hB : Measurable B := hG.prodMk hZ
    have hA : Measurable A := lorentzSpin_action_measurable
    let H : Spinor × Spinor → ℂ := fun w => coherentHomogeneous n ρ w.1 w.2
    have hH : Measurable H := coherentHomogeneous_joint_measurable n ρ
    change Measurable (fun w => star (H (w.1.2.1,spinRayUnit w.2)) *
      H (w.1.2.2,(A ∘ B) w))
    exact (Complex.continuous_conj.measurable.comp
      (hH.comp (hu.prodMk hZ))).mul (hH.comp (hv.prodMk (hA.comp hB)))
  have hI : Measurable (fun y : X => ∫ x : SpinRay, F (y,x) ∂spinRayProb) :=
    hm.stronglyMeasurable.integral_prod_right'.measurable
  exact hI.const_mul _

private theorem spinRotate_inverse (l : SpinRotation) (z : Spinor) :
    spinRotate l⁻¹ (spinRotate l z) = z := by
  unfold spinRotate
  change l.valᴴ • l.val • z = z
  have hl : l.valᴴ*l.val = 1 := Matrix.mem_unitaryGroup_iff'.mp l.prop.1
  rw [← SemigroupAction.mul_smul, hl, one_smul]

private theorem lorentzWedgeIntegrand_frames (n : ℕ) (ρ : ℝ) (g : LorentzSpin)
    (k l : SpinRotation) (outgoing incoming z : Spinor) :
    lorentzWedgeIntegrand n ρ (includeSpinRotation k * g * includeSpinRotation l)
      outgoing incoming z =
    lorentzWedgeIntegrand n ρ g (spinRotate (spinRotationTranspose l⁻¹) outgoing)
      (spinRotate (spinRotationTranspose k) incoming) (spinRotate l z) := by
  unfold lorentzWedgeIntegrand
  change star (coherentHomogeneous n ρ outgoing z) *
    coherentHomogeneous n ρ incoming ((k.val*g.val*l.val) • z) = _
  rw [SemigroupAction.mul_smul, SemigroupAction.mul_smul]
  change star (coherentHomogeneous n ρ outgoing z) *
    coherentHomogeneous n ρ incoming (spinRotate k (g.val • spinRotate l z)) = _
  rw [coherentHomogeneous_rotate n ρ k]
  have ho := coherentHomogeneous_rotate n ρ l⁻¹ outgoing (spinRotate l z)
  rw [spinRotate_inverse] at ho
  rw [ho]

/-- Changes of Lorentz-group frames transport to the spinor endpoints of the
actual projective integral. Haar probability is not used here, only
rotation invariance of the normalized projective measure. -/
theorem coherentLorentzWedge_frames (n : ℕ) (ρ : ℝ) (g : LorentzSpin)
    (k l : SpinRotation) (outgoing incoming : Spinor) :
    coherentLorentzWedge n ρ (includeSpinRotation k * g * includeSpinRotation l)
      outgoing incoming =
    coherentLorentzWedge n ρ g (spinRotate (spinRotationTranspose l⁻¹) outgoing)
      (spinRotate (spinRotationTranspose k) incoming) := by
  let u := spinRotate (spinRotationTranspose l⁻¹) outgoing
  let v := spinRotate (spinRotationTranspose k) incoming
  let f := fun x : SpinRay => lorentzWedgeIntegrand n ρ g u v (spinRayUnit x)
  have hf : Measurable f :=
    (lorentzWedgeIntegrand_measurable n ρ g u v).comp spinRayUnit_measurable
  have hl := measurable_const_smul (α := SpinRay) l
  unfold coherentLorentzWedge
  congr 1
  calc
    _ = ∫ x : SpinRay, f (l • x) ∂spinRayProb := by
      apply integral_congr_ae
      filter_upwards [] with x
      rw [lorentzWedgeIntegrand_frames]
      change lorentzWedgeIntegrand n ρ g u v (spinRotate l (spinRayUnit x)) =
        lorentzWedgeIntegrand n ρ g u v (spinRayUnit (l • x))
      apply lorentzWedgeIntegrand_same_ray
      · rw [spinRotate_size,spinRayUnit_size]
      · exact spinRayUnit_size _
      · rw [spinorRay_rotate _ (spinorSize_unit_ne_zero (spinRayUnit_size x)),
          spinRayUnit_ray,spinRayUnit_ray]
    _ = ∫ x, f x ∂spinRayProb := by
      rw [← integral_map hl.aemeasurable hf.aestronglyMeasurable, spinRayProb_invariant]

theorem coherentHomogeneous_eq_magnetic_sum (n : ℕ) (ρ : ℝ) (w z : Spinor)
    (hz : 0 < spinorSize z) :
    coherentHomogeneous n ρ w z =
      ∑ t ∈ Finset.range (n+1), (n.choose t : ℂ) *
        spinorMonomial n t w * homogeneousMonomial n t ρ z := by
  unfold coherentHomogeneous spinorBilinear
  rw [add_pow, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t _
  unfold homogeneousMonomial
  rw [Real.rpow_def_of_pos hz, mul_comm (Real.log (spinorSize z)) (-1-(n : ℝ)/2)]
  simp only [spinorMonomial,mul_pow]
  ring

theorem coherentLorentzWedge_reduce_to_boost (n : ℕ) (ρ : ℝ) (g : LorentzSpin) :
    ∃ k l : SpinRotation,
      ∀ outgoing incoming : Spinor,
        coherentLorentzWedge n ρ g outgoing incoming =
          coherentLorentzWedge n ρ (spinBoost (lorentzRapidity g))
            (spinRotate (spinRotationTranspose l⁻¹) outgoing)
            (spinRotate (spinRotationTranspose k) incoming) := by
  obtain ⟨_,k,l,heq⟩ := lorentz_cartan_group g
  refine ⟨k,l,fun outgoing incoming => ?_⟩
  conv_lhs => rw [heq]
  exact coherentLorentzWedge_frames n ρ _ k l outgoing incoming

private theorem chartSpinor_measurable :
    Measurable (fun w : ℝ × ℝ => chartSpinor w.1 w.2) := by
  unfold chartSpinor
  fun_prop

private theorem spinorRay_measurable : Measurable spinorRay := by
  unfold spinorRay
  exact Measurable.ite (measurable_snd (measurableSet_singleton 0)) measurable_const
    (spinRay_coe_measurable.comp (measurable_fst.div measurable_snd))

private theorem chartRay_affinePolar (z : ℂ) :
    spinorRay (chartSpinor (affinePole z) (normalizeAzimuth (Complex.arg z))) =
      (-z : ℂ) := by
  let d : ℝ := Real.sqrt (1+‖z‖^2)
  have hd : 0 < d := Real.sqrt_pos.2 (by positivity)
  have hdc : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  have hp : Real.sqrt (affinePole z) = ‖z‖ / d := by
    unfold affinePole poleFromSquare
    rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg _)]
  have hp' : Real.sqrt (1-affinePole z) = d⁻¹ := by
    have h : 1-affinePole z = 1/(1+‖z‖^2) := by
      unfold affinePole poleFromSquare
      field_simp
      ring
    rw [h, Real.sqrt_div (by norm_num), Real.sqrt_one, one_div]
  have ha : 2*Real.pi*normalizeAzimuth (Complex.arg z) = Complex.arg z + Real.pi := by
    unfold normalizeAzimuth
    field_simp [Real.pi_ne_zero]
  have hex : Complex.exp ((Real.pi : ℂ)*Complex.I) = -1 := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_pi, Real.sin_pi]
    simp
  unfold chartSpinor spinorRay
  dsimp
  rw [hp,hp',ha,Complex.ofReal_inv, if_neg (inv_ne_zero hdc), Complex.ofReal_add,
    add_mul,Complex.exp_add,hex,Complex.ofReal_div]
  have he := Complex.norm_mul_exp_arg_mul_I z
  congr 1
  calc
    _ = -(‖z‖ * Complex.exp ((Complex.arg z : ℂ)*Complex.I)) := by
      field_simp
    _ = _ := by rw [he]

/-- The exact Haar-projective law for the chart representative used in the
axis integrals. The azimuth's shift by π rotates, but does not alter, the law. -/
theorem chartSpinor_ray_map :
    Measure.map (fun w : ℝ × ℝ => spinorRay (chartSpinor w.1 w.2))
      ((volume.restrict (Set.Ioc (0 : ℝ) 1)).prod (volume.restrict (Set.Ioc (0 : ℝ) 1))) =
      spinRayProb := by
  have hchart : Measurable (fun w : ℝ × ℝ => spinorRay (chartSpinor w.1 w.2)) :=
    spinorRay_measurable.comp chartSpinor_measurable
  have hp : Measurable (fun z : ℂ => (affinePole z, normalizeAzimuth (Complex.arg z))) :=
    affinePole_measurable.prodMk (normalizeAzimuth_measurable.comp Complex.measurable_arg)
  rw [← affineNormalizedPolar_map,Measure.map_map hchart hp]
  simp only [Function.comp_def,chartRay_affinePolar]
  have hrot (z : ℂ) : rotationAffine Complex.I 0 z = -z := by
    unfold rotationAffine rotationNum rotationDen
    simp only [map_zero,neg_zero,zero_mul,zero_add,add_zero,Complex.conj_I]
    apply (div_eq_iff (neg_ne_zero.mpr Complex.I_ne_zero)).mpr
    ring
  have hmap : Measure.map (fun z : ℂ => -z) affineProjectiveMeasure = affineProjectiveMeasure := by
    simp_rw [← hrot]
    exact rotationAffine_map Complex.I 0 (by simp)
  have hn : Measurable (fun z : ℂ => -z) := measurable_id.neg
  change Measure.map ((fun z : ℂ => (z : SpinRay)) ∘ fun z : ℂ => -z) affineProjectiveMeasure = _
  rw [← Measure.map_map spinRay_coe_measurable hn,hmap]
  rfl

/-- Evaluation of the general coherent wedge in the existing pole/azimuth
chart, with the identical normalized product measure. -/
theorem coherentLorentzWedge_chart (n : ℕ) (ρ : ℝ) (g : LorentzSpin)
    (outgoing incoming : Spinor) :
    coherentLorentzWedge n ρ g outgoing incoming =
      (↑(n+1 : ℕ) : ℂ) *
        ∫ w : ℝ × ℝ, lorentzWedgeIntegrand n ρ g outgoing incoming (chartSpinor w.1 w.2)
          ∂((volume.restrict (Set.Ioc (0 : ℝ) 1)).prod (volume.restrict (Set.Ioc (0 : ℝ) 1))) := by
  unfold coherentLorentzWedge
  congr 1
  have hchart : Measurable (fun w : ℝ × ℝ => spinorRay (chartSpinor w.1 w.2)) :=
    spinorRay_measurable.comp chartSpinor_measurable
  have hf : Measurable (fun x : SpinRay => lorentzWedgeIntegrand n ρ g outgoing incoming
      (spinRayUnit x)) :=
    (lorentzWedgeIntegrand_measurable n ρ g outgoing incoming).comp spinRayUnit_measurable
  rw [← chartSpinor_ray_map, integral_map hchart.aemeasurable hf.aestronglyMeasurable]
  apply integral_congr_ae
  have hsupport : ∀ᵐ w : ℝ × ℝ
      ∂((volume.restrict (Set.Ioc (0 : ℝ) 1)).prod (volume.restrict (Set.Ioc (0 : ℝ) 1))),
      w.1 ∈ Set.Ioc (0 : ℝ) 1 := by
    apply (Measure.ae_prod_iff_ae_ae (measurableSet_Ioc.preimage measurable_fst)).mpr
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    exact Filter.Eventually.of_forall (fun _ => hx)
  filter_upwards [hsupport] with w hw
  have hs : spinorSize (chartSpinor w.1 w.2) = 1 :=
    chartSpinor_size _ _ ⟨hw.1.le,hw.2⟩
  exact lorentzWedgeIntegrand_same_ray n ρ g outgoing incoming
    (spinRayUnit_size _) hs (spinRayUnit_ray _)

/-- The same normalized affine section used by the physical wedge. -/
noncomputable def affineUnitSection (w : ℂ) : Spinor :=
  (↑((Real.sqrt (1 + ‖w‖ ^ 2))⁻¹) : ℂ) • ((w,1) : Spinor)

/-- A measurable normalized spinor representative of a projective ray. -/
noncomputable def spinRayUnitSection : SpinRay → Spinor := spinRayUnit

theorem spinRayUnitSection_measurable : Measurable spinRayUnitSection := spinRayUnit_measurable

theorem spinRayUnitSection_size (x : SpinRay) : spinorSize (spinRayUnitSection x) = 1 :=
  spinRayUnit_size x

theorem spinRayUnitSection_ray (x : SpinRay) : spinorRay (spinRayUnitSection x) = x :=
  spinRayUnit_ray x

theorem spinRayUnitSection_coe (w : ℂ) : spinRayUnitSection (w : SpinRay) = affineUnitSection w := by
  unfold spinRayUnitSection
  rw [spinRayUnit_coe]
  simp [affineUnitSection, affineUnit]

theorem lorentzWedgeIntegrand_isMeasurable (n : ℕ) (ρ : ℝ) (g : LorentzSpin)
    (v w : Spinor) : Measurable (lorentzWedgeIntegrand n ρ g v w) :=
  lorentzWedgeIntegrand_measurable n ρ g v w

end SpinSummability.GrowingCut
