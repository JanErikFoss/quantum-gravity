import GrowingCutShortJetMixed
import GrowingCutCovariance
import GrowingCutLorentzGenerators

/-!
# Lorentz invariance of the physical affine pairing

A product of two homogeneous waves at the same labels has real
homogeneity −4. In the unnormalized affine section (w,1), the
projective integral is flat area divided by π. Translations and the
Weyl element suffice for the determinant-one group.
-/
namespace SpinSummability.GrowingCut
open Complex MeasureTheory Set Matrix
open scoped Matrix ENNReal

/-- Real degree −4, with cancellation of the complex phase. -/
def ProjectiveWeightFour (F : Spinor → ℂ) : Prop :=
  ∀ (c : ℂ) (z : Spinor), c ≠ 0 → z ≠ 0 →
    F (c • z) = (↑((‖c‖ ^ 4)⁻¹) : ℂ) * F z

noncomputable def affineSpinIntegral (F : Spinor → ℂ) : ℂ :=
  (↑(Real.pi⁻¹) : ℂ) * ∫ w : ℂ, F (w, 1) ∂volume

def lorentzSpinPull (g : LorentzSpin) (F : Spinor → ℂ) (z : Spinor) : ℂ :=
  F (g.val • z)

@[simp] theorem lorentzSpinPull_one (F : Spinor → ℂ) : lorentzSpinPull 1 F = F := by
  funext z
  simp [lorentzSpinPull]

theorem lorentzSpinPull_mul (g h : LorentzSpin) (F : Spinor → ℂ) :
    lorentzSpinPull (g * h) F = lorentzSpinPull h (lorentzSpinPull g F) := by
  funext z
  simp only [lorentzSpinPull, Matrix.SpecialLinearGroup.coe_mul, SemigroupAction.mul_smul]

private theorem lorentzSpin_smul_ne_zero (g : LorentzSpin) {z : Spinor} (hz : z ≠ 0) :
    g.val • z ≠ 0 := by
  intro h
  apply hz
  have he := congrArg (fun w : Spinor => ((g⁻¹ : LorentzSpin).val) • w) h
  change ((g⁻¹ : LorentzSpin).val) • (g.val • z) = ((g⁻¹ : LorentzSpin).val) • (0 : Spinor) at he
  rwa [← SemigroupAction.mul_smul, ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel,
    Matrix.SpecialLinearGroup.coe_one, one_smul, smul_zero] at he

theorem ProjectiveWeightFour.pull {F : Spinor → ℂ} (hF : ProjectiveWeightFour F)
    (g : LorentzSpin) : ProjectiveWeightFour (lorentzSpinPull g F) := by
  intro c z hc hz
  unfold lorentzSpinPull
  rw [smul_comm g.val c z, hF c _ hc (lorentzSpin_smul_ne_zero g hz)]

theorem affineSpinIntegral_translation (t : ℂ) (F : Spinor → ℂ) :
    affineSpinIntegral (lorentzSpinPull (lorentzTranslation t) F) = affineSpinIntegral F := by
  have he (w : ℂ) : (lorentzTranslation t).val • ((w, 1) : Spinor) = (w + t, 1) := by
    rw [lorentzTranslation_val, Matrix.fin_two_smul_prod]
    simp
  unfold affineSpinIntegral lorentzSpinPull
  simp_rw [he]
  rw [integral_add_right_eq_self (fun w : ℂ => F (w, 1)) t]

private noncomputable def weylAffine (w : ℂ) : ℂ := -w⁻¹

private theorem weylAffine_invol (w : ℂ) : weylAffine (weylAffine w) = w := by
  simp [weylAffine]

private theorem weylAffine_nonzero {w : ℂ} (hw : w ≠ 0) : weylAffine w ≠ 0 := by
  simpa [weylAffine] using inv_ne_zero hw

/-- Flat affine area transforms with |w|⁻⁴ under Weyl inversion.
The missing chart point is null. -/
theorem affineSpin_weyl_substitution (f : ℂ → ℂ) :
    (∫ w : ℂ, (↑((‖w‖ ^ 4)⁻¹) : ℂ) * f (weylAffine w) ∂volume) =
      ∫ w : ℂ, f w ∂volume := by
  let S : Set ℂ := {0}ᶜ
  have hS : MeasurableSet S := (measurableSet_singleton 0).compl
  have hSvol : (volume : Measure ℂ).restrict S = volume := by
    apply Measure.restrict_eq_self_of_ae_mem
    exact ae_iff.mpr (by simp [S])
  have himage : weylAffine '' S = S := by
    ext w
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact weylAffine_nonzero hv
    · intro hw
      exact ⟨weylAffine w, weylAffine_nonzero hw, weylAffine_invol w⟩
  let D (w : ℂ) : ℂ →L[ℝ] ℂ :=
    ((1 : ℂ →L[ℂ] ℂ).smulRight ((w ^ 2)⁻¹)).restrictScalars ℝ
  have hD : ∀ w ∈ S, HasFDerivWithinAt weylAffine (D w) S w := by
    intro w hw
    have hd : HasDerivAt weylAffine (w ^ 2)⁻¹ w := by
      have h := ((hasDerivAt_id w).inv (show w ≠ 0 from hw)).neg
      convert h using 1
      simp [neg_div, one_div]
    exact (hd.hasFDerivAt.restrictScalars ℝ).hasFDerivWithinAt
  have hinj : InjOn weylAffine S := by
    intro x hx y hy he
    simpa only [weylAffine_invol] using congrArg weylAffine he
  have hh := integral_image_eq_integral_abs_det_fderiv_smul (volume : Measure ℂ) hS hD hinj f
  rw [himage, hSvol] at hh
  rw [hh]
  apply integral_congr_ae
  filter_upwards with w
  change _ = |(D w).toLinearMap.det| • _
  dsimp only [D]
  rw [complexScalar_det, abs_of_nonneg (normSq_nonneg _), Complex.normSq_inv,
    ← Complex.sq_norm, norm_pow, ← pow_mul, Complex.real_smul]

theorem affineSpinIntegral_weyl (F : Spinor → ℂ) (hF : ProjectiveWeightFour F) :
    affineSpinIntegral (lorentzSpinPull lorentzWeyl F) = affineSpinIntegral F := by
  unfold affineSpinIntegral lorentzSpinPull
  congr 1
  trans ∫ w : ℂ, (↑((‖w‖ ^ 4)⁻¹) : ℂ) * F (weylAffine w, 1) ∂volume
  · apply integral_congr_ae
    have hs : ∀ᵐ w : ℂ ∂volume, w ≠ 0 := ae_iff.mpr (by simp)
    filter_upwards [hs] with w hw
    have ha : lorentzWeyl.val • ((w,1) : Spinor) = (-w) • ((weylAffine w, 1) : Spinor) := by
      rw [lorentzWeyl_val, Matrix.fin_two_smul_prod]
      simp [weylAffine, hw]
    rw [ha, hF _ _ (neg_ne_zero.mpr hw) (by simp), norm_neg]
  · exact affineSpin_weyl_substitution (fun w => F (w, 1))

/-- The flat pairing is invariant under the full determinant-one
Lorentz spin group. -/
theorem affineSpinIntegral_transport (g : LorentzSpin) (F : Spinor → ℂ)
    (hF : ProjectiveWeightFour F) :
    affineSpinIntegral (lorentzSpinPull g F) = affineSpinIntegral F := by
  let H : Subgroup LorentzSpin :=
    { carrier := {h | ∀ P, ProjectiveWeightFour P →
        affineSpinIntegral (lorentzSpinPull h P) = affineSpinIntegral P}
      one_mem' := by simp
      mul_mem' := by
        intro a b ha hb P hp
        rw [lorentzSpinPull_mul, hb _ (hp.pull a), ha _ hp]
      inv_mem' := by
        intro a ha P hp
        have he := ha _ (hp.pull a⁻¹)
        rw [← lorentzSpinPull_mul, inv_mul_cancel, lorentzSpinPull_one] at he
        exact he.symm }
  have hg := lorentz_mem_of_translations_weyl H
    (fun t P _ => affineSpinIntegral_translation t P)
    (fun P h => affineSpinIntegral_weyl P h) g
  exact hg F hF

/-- Common homogeneity factor for an EPRL wave with fixed labels. -/
noncomputable def spinHomogeneity (n : ℕ) (ρ : ℝ) (c : ℂ) : ℂ :=
  spinJetRadial (-1 - (n : ℝ)/2) ρ (‖c‖ ^ 2) * c ^ n

private theorem normSq_spinHomogeneity (n : ℕ) (ρ : ℝ) (c : ℂ) (hc : c ≠ 0) :
    ‖spinHomogeneity n ρ c‖ ^ 2 = (‖c‖ ^ 4)⁻¹ := by
  let r := ‖c‖
  have hr : 0 < r := norm_pos_iff.mpr hc
  have hlog : Real.log (r ^ 2) = 2 * Real.log r := by simp [Real.log_pow]
  have hpow (k : ℕ) : r ^ k = Real.exp ((k : ℝ) * Real.log r) := by
    rw [Real.exp_nat_mul, Real.exp_log hr]
  have he : (Real.exp ((-1 - (n : ℝ)/2) * Real.log (r ^ 2))) ^ 2 * (r ^ n) ^ 2 =
      Real.exp (-(4 * Real.log r)) := by
    rw [hpow n, ← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]
    congr 1
    rw [hlog]
    push_cast
    ring
  unfold spinHomogeneity spinJetRadial
  simp only [norm_mul, norm_unitPhase, mul_one, Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_nonneg _), norm_pow, mul_pow]
  change _ = (r ^ 4)⁻¹
  rw [he, Real.exp_neg, hpow 4]
  norm_num

private theorem coherentHomogeneous_smul_full (n : ℕ) (ρ : ℝ) (w z : Spinor)
    (c : ℂ) (hc : c ≠ 0) (hz : z ≠ 0) :
    coherentHomogeneous n ρ w (c • z) =
      spinHomogeneity n ρ c * coherentHomogeneous n ρ w z := by
  have hc₂ : 0 < ‖c‖ ^ 2 := pow_pos (norm_pos_iff.mpr hc) _
  have hz₀ : 0 < spinorSize z := by
    have h : z.1 ≠ 0 ∨ z.2 ≠ 0 := by
      by_contra! hh
      exact hz (Prod.ext hh.1 hh.2)
    unfold spinorSize
    rcases h with h | h
    · exact add_pos_of_pos_of_nonneg (pow_pos (norm_pos_iff.2 h) _) (sq_nonneg _)
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (pow_pos (norm_pos_iff.2 h) _)
  have hs : spinorSize (c • z) = ‖c‖ ^ 2 * spinorSize z := by
    change ‖c*z.1‖^2 + ‖c*z.2‖^2 = _
    simp only [norm_mul, mul_pow, spinorSize, mul_add]
  have hb : spinorBilinear w (c • z) = c * spinorBilinear w z := by
    change w.1*(c*z.1) + w.2*(c*z.2) = c * (w.1*z.1 + w.2*z.2)
    ring
  have he (q : ℝ) : Real.exp (q * Real.log (‖c‖ ^ 2 * spinorSize z)) =
      Real.exp (q * Real.log (‖c‖ ^ 2)) * Real.exp (q * Real.log (spinorSize z)) := by
    rw [Real.log_mul hc₂.ne' hz₀.ne', mul_add, Real.exp_add]
  have hp : unitPhase ρ (‖c‖ ^ 2 * spinorSize z) =
      unitPhase ρ (‖c‖ ^ 2) * unitPhase ρ (spinorSize z) := by
    unfold unitPhase
    rw [Real.log_mul hc₂.ne' hz₀.ne', mul_add, Complex.ofReal_add, add_mul, Complex.exp_add]
  simp only [coherentHomogeneous, hs, hb, he, hp, Complex.ofReal_mul, mul_pow, spinHomogeneity,
    spinJetRadial]
  ring

theorem lorentzWedgeIntegrand_weight_four (n : ℕ) (ρ : ℝ) (g : LorentzSpin)
    (v w : Spinor) : ProjectiveWeightFour (lorentzWedgeIntegrand n ρ g v w) := by
  intro c z hc hz
  unfold lorentzWedgeIntegrand
  rw [smul_comm g.val c z, coherentHomogeneous_smul_full _ _ _ _ _ hc hz,
    coherentHomogeneous_smul_full _ _ _ _ _ hc (lorentzSpin_smul_ne_zero g hz), StarMul.star_mul]
  have he : star (spinHomogeneity n ρ c) * spinHomogeneity n ρ c =
      (↑((‖c‖ ^ 4)⁻¹) : ℂ) := by
    rw [mul_comm, Complex.star_def, Complex.mul_conj, ← Complex.sq_norm,
      normSq_spinHomogeneity n ρ c hc]
  rw [show star (coherentHomogeneous n ρ v z) * star (spinHomogeneity n ρ c) *
      (spinHomogeneity n ρ c * coherentHomogeneous n ρ w (g.val • z)) =
      (star (spinHomogeneity n ρ c) * spinHomogeneity n ρ c) *
        (star (coherentHomogeneous n ρ v z) * coherentHomogeneous n ρ w (g.val • z)) by ring, he]

private noncomputable def affineDensityReal (w : ℂ) : ℝ :=
  (Real.pi * (1 + ‖w‖ ^ 2) ^ 2)⁻¹

private theorem affineProjectiveDensity_eq (w : ℂ) :
    affineProjectiveDensity w = ENNReal.ofReal (affineDensityReal w) := by
  have hπ : 0 < 2 * Real.pi := by positivity [Real.pi_pos]
  unfold affineProjectiveDensity affineDensityReal
  rw [← ENNReal.ofReal_inv_of_pos hπ, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  field_simp [Real.pi_ne_zero]

private theorem affineWeightFour_density_cancel (F : Spinor → ℂ) (hF : ProjectiveWeightFour F)
    (w : ℂ) : (affineDensityReal w : ℂ) * F (affineUnitSection w) =
      (Real.pi⁻¹ : ℝ) * F (w, 1) := by
  let r : ℝ := Real.sqrt (1 + ‖w‖ ^ 2)
  have hr : 0 < r := Real.sqrt_pos.2 (by positivity)
  have hr2 : r ^ 2 = 1 + ‖w‖ ^ 2 := Real.sq_sqrt (by positivity)
  have hc : (↑r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have hb : affineUnitSection w = (↑(r⁻¹) : ℂ) • ((w, 1) : Spinor) := by
    simp [affineUnitSection, r]
  rw [hb, hF _ _ (by exact_mod_cast inv_ne_zero hr.ne') (by simp)]
  have hnorm : ‖(↑(r⁻¹) : ℂ)‖ = r⁻¹ := by
    rw [Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hr.le)]
  rw [hnorm, inv_pow, inv_inv]
  have hpow : r ^ 4 = (1 + ‖w‖ ^ 2) ^ 2 := by
    rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, hr2]
  rw [hpow, ← mul_assoc, ← Complex.ofReal_mul]
  unfold affineDensityReal
  congr 1
  field_simp [Real.pi_ne_zero]

/-- Generic bridge between the unit-spinor projective convention and
the flat affine integral. It applies to every measurable degree −4
pairing, not just the unperturbed coherent states. -/
theorem projectiveSpinIntegral_eq_affine (F : Spinor → ℂ)
    (hF : ProjectiveWeightFour F) (hm : Measurable F) :
    (∫ x, F (spinRayUnitSection x) ∂spinRayProb) = affineSpinIntegral F := by
  change (∫ x, (F ∘ spinRayUnitSection) x
    ∂Measure.map (fun z : ℂ => (z : SpinRay)) affineProjectiveMeasure) = _
  rw [integral_map spinRay_coe_measurable.aemeasurable
    ((hm.comp spinRayUnitSection_measurable).aestronglyMeasurable)]
  simp_rw [Function.comp_apply, spinRayUnitSection_coe]
  unfold affineProjectiveMeasure
  let d (x : ℂ) : NNReal := Real.toNNReal (affineDensityReal x)
  have hd : Measurable d := by unfold d affineDensityReal; fun_prop
  have hd₀ (w : ℂ) : 0 ≤ affineDensityReal w := by unfold affineDensityReal; positivity [Real.pi_pos]
  have he : affineProjectiveDensity = (fun x => (d x : ℝ≥0∞)) := by
    funext w
    rw [affineProjectiveDensity_eq]
    rfl
  rw [he, integral_withDensity_eq_integral_smul hd]
  unfold affineSpinIntegral
  simp_rw [NNReal.smul_def, d, Real.coe_toNNReal _ (hd₀ _),
    Complex.real_smul, affineWeightFour_density_cancel _ hF]
  exact MeasureTheory.integral_const_mul _ _

theorem coherentLorentzWedge_eq_affine (n : ℕ) (ρ : ℝ) (g : LorentzSpin) (v w : Spinor) :
    coherentLorentzWedge n ρ g v w =
      (↑(n+1 : ℕ) : ℂ) * affineSpinIntegral (lorentzWedgeIntegrand n ρ g v w) := by
  change (↑(n+1 : ℕ) : ℂ) * (∫ x, lorentzWedgeIntegrand n ρ g v w (spinRayUnitSection x)
    ∂spinRayProb) = _
  rw [projectiveSpinIntegral_eq_affine _ (lorentzWedgeIntegrand_weight_four n ρ g v w)
    (lorentzWedgeIntegrand_isMeasurable n ρ g v w)]

theorem lorentzSpinPull_measurable (g : LorentzSpin) {F : Spinor → ℂ} (hm : Measurable F) :
    Measurable (lorentzSpinPull g F) := by
  unfold lorentzSpinPull
  apply hm.comp
  change Measurable (fun z : Spinor => g.val • z)
  simp_rw [Matrix.fin_two_smul_prod]
  fun_prop

/-- Moving both factors of the physical projective pairing by the same
Lorentz matrix preserves its value. The weight condition accounts for
the Jacobian, so no invariance of the spherical probability itself
under boosts is claimed. -/
theorem projectiveSpinIntegral_transport (g : LorentzSpin) (F : Spinor → ℂ)
    (hF : ProjectiveWeightFour F) (hm : Measurable F) :
    (∫ x, F (g.val • spinRayUnitSection x) ∂spinRayProb) =
      ∫ x, F (spinRayUnitSection x) ∂spinRayProb := by
  change (∫ x, lorentzSpinPull g F (spinRayUnitSection x) ∂spinRayProb) = _
  rw [projectiveSpinIntegral_eq_affine _ (hF.pull g) (lorentzSpinPull_measurable g hm),
    projectiveSpinIntegral_eq_affine _ hF hm, affineSpinIntegral_transport g F hF]

theorem coherentLorentzWedge_simultaneous_transport (n : ℕ) (ρ : ℝ)
    (g h : LorentzSpin) (v w : Spinor) :
    (↑(n+1 : ℕ) : ℂ) *
      (∫ x, star (coherentHomogeneous n ρ v (h.val • spinRayUnitSection x)) *
        coherentHomogeneous n ρ w (g.val • (h.val • spinRayUnitSection x)) ∂spinRayProb) =
      coherentLorentzWedge n ρ g v w := by
  have he := projectiveSpinIntegral_transport h (lorentzWedgeIntegrand n ρ g v w)
    (lorentzWedgeIntegrand_weight_four n ρ g v w) (lorentzWedgeIntegrand_isMeasurable n ρ g v w)
  change _ = (↑(n+1 : ℕ) : ℂ) * (∫ x, lorentzWedgeIntegrand n ρ g v w (spinRayUnitSection x)
    ∂spinRayProb)
  rw [← he]
  rfl

end SpinSummability.GrowingCut
