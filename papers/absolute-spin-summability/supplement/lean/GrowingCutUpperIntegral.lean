import GrowingCutUpperHalf
import GrowingCutPhysicalDaughter
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic

/-! The one-link radial integral in the explicit upper-half-space
candidate measure. Left invariance of the candidate is a separate theorem. -/
namespace SpinSummability.GrowingCut

open Real Set MeasureTheory
open scoped ENNReal

private theorem cont_rpow_of_positive {X : Type*} [TopologicalSpace X]
    {f : X → ℝ} (hf : Continuous f) (hp : ∀ x, 0 < f x) (r : ℝ) :
    Continuous (fun x => f x ^ r) :=
  hf.rpow_const (fun x => Or.inl (hp x).ne')

private theorem rpow_sum_le_product (p A B S : ℝ) (hp : 0 ≤ p)
    (hA : 0 < A) (hB : 0 < B) (hAS : A ≤ S) (hBS : B ≤ S) :
    S^(-p) ≤ A^(-p/2) * B^(-p/2) := by
  have hS : 0 < S := hA.trans_le hAS
  have hsq : A*B ≤ S^2 := by
    rw [sq]
    exact mul_le_mul hAS hBS hB.le hS.le
  calc
    _ = (S^2)^(-p/2) := by
      rw [← Real.rpow_natCast_mul hS.le]
      congr 1
      push_cast
      ring
    _ ≤ (A*B)^(-p/2) := Real.rpow_le_rpow_of_nonpos (mul_pos hA hB) hsq (by linarith)
    _ = _ := Real.mul_rpow hA.le hB.le

private theorem integrable_real_quadratic_tail (p : ℝ) (hp : 1/2 < p) :
    Integrable (fun x : ℝ => (1+x^2)^(-p)) := by
  let f := fun x : ℝ => (1+x^2)^(-p)
  have hf : Continuous f := cont_rpow_of_positive (by fun_prop) (by intro x; positivity) _
  have hc : IntegrableOn f (Ioc 0 1) :=
    (hf.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  have htail : IntegrableOn f (Ioi 1) := by
    refine (integrableOn_Ioi_rpow_of_lt (a := -2*p) (by linarith) zero_lt_one).mono'
      hf.measurable.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx₀ : 0 < x := zero_lt_one.trans hx
    unfold f
    rw [Real.norm_of_nonneg (by positivity)]
    calc
      _ ≤ (x^2)^(-p) := Real.rpow_le_rpow_of_nonpos (sq_pos_of_pos hx₀) (by linarith) (by linarith)
      _ = _ := by rw [← Real.rpow_natCast_mul hx₀.le]; congr 1; push_cast; ring
  have hpos : IntegrableOn f (Ioi 0) := by
    rw [← Ioc_union_Ioi_eq_Ioi zero_le_one]
    exact hc.union htail
  have hneg : IntegrableOn f (Iic 0) := by
    apply (integrableOn_Iic_iff_integrableOn_Iio).mpr
    have hn := ((Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
      (Homeomorph.neg ℝ).measurableEmbedding).2 hpos
    change IntegrableOn (fun x : ℝ => f (-x)) ((fun x : ℝ => -x) ⁻¹' Ioi 0) at hn
    have he : (fun x : ℝ => f (-x)) = f := by funext x; simp [f]
    have hset : (fun x : ℝ => -x) ⁻¹' Ioi 0 = Iio 0 := by ext x; simp
    rw [he,hset] at hn
    exact hn
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]
  exact hneg.union hpos

private theorem integrable_complex_quadratic_tail (p : ℝ) (hp : 1 < p) :
    Integrable (fun z : ℂ => (1+Complex.normSq z)^(-p)) := by
  let f := fun z : ℂ => (1+Complex.normSq z)^(-p)
  have hf : Continuous f := cont_rpow_of_positive (by fun_prop)
    (fun z => by linarith [Complex.normSq_nonneg z]) _
  apply (Complex.volume_preserving_equiv_real_prod.symm.integrable_comp_emb
    Complex.measurableEquivRealProd.symm.measurableEmbedding).mp
  have h := integrable_real_quadratic_tail (p/2) (by linarith)
  have henv := Integrable.mul_prod h h
  apply henv.mono' (hf.measurable.comp Complex.measurableEquivRealProd.symm.measurable).aestronglyMeasurable
  refine ae_of_all _ fun w => ?_
  change ‖f (Complex.measurableEquivRealProd.symm w)‖ ≤
    (1+w.1^2)^(- (p/2)) * (1+w.2^2)^(- (p/2))
  unfold f
  have hnn : 0 ≤ 1+Complex.normSq (Complex.measurableEquivRealProd.symm w) :=
    add_nonneg zero_le_one (Complex.normSq_nonneg _)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hnn _)]
  have hn : Complex.normSq (Complex.measurableEquivRealProd.symm w) = w.1^2+w.2^2 := by
    rw [Complex.measurableEquivRealProd_symm_apply]
    simp [Complex.normSq_apply,sq]
  rw [hn, show -(p/2) = -p/2 by ring]
  exact rpow_sum_le_product p (1+w.1^2) (1+w.2^2) (1+(w.1^2+w.2^2))
    (by linarith) (by positivity) (by positivity) (by linarith [sq_nonneg w.2])
      (by linarith [sq_nonneg w.1])

private theorem integrable_height_envelope (c : ℝ) (hc : 2 < c) :
    IntegrableOn (fun t : ℝ => t^(c-3)*(1+t^2)^(-c/2)) (Ioi 0) := by
  let f := fun t : ℝ => t^(c-3)*(1+t^2)^(-c/2)
  have hf : ContinuousOn f (Ioi 0) := by
    unfold f
    exact (continuousOn_id.rpow_const (fun _ hx => Or.inl (ne_of_gt hx))).mul
      ((cont_rpow_of_positive (by fun_prop) (by intro x; positivity) _).continuousOn)
  have hm : Measurable (fun t => (Ioi (0 : ℝ)).indicator f t) := by
    classical
    exact hf.measurable_piecewise continuousOn_const measurableSet_Ioi
  have hf₀ : AEStronglyMeasurable f ((volume : Measure ℝ).restrict (Ioi 0)) := by
    exact hm.stronglyMeasurable.aestronglyMeasurable.congr
      (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht using indicator_of_mem ht f)
  have hsmall : IntegrableOn f (Ioc 0 1) := by
    have ht : IntegrableOn (fun t : ℝ => t^(c-3)) (Ioc 0 1) :=
      (intervalIntegral.intervalIntegrable_rpow' (a := (0 : ℝ)) (b := (1 : ℝ))
        (by linarith : -1 < c-3)).1
    refine ht.mono' (hf₀.mono_measure (Measure.restrict_mono Ioc_subset_Ioi_self le_rfl)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    unfold f
    rw [Real.norm_of_nonneg
      (mul_nonneg (Real.rpow_nonneg ht.1.le _) (Real.rpow_nonneg (by positivity) _))]
    apply mul_le_of_le_one_right (Real.rpow_nonneg ht.1.le _)
    exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith [sq_nonneg t]) (by linarith)
  have hbig : IntegrableOn f (Ioi 1) := by
    refine (integrableOn_Ioi_rpow_of_lt (a := (-3 : ℝ)) (by norm_num) zero_lt_one).mono'
      (hf₀.mono_measure (Measure.restrict_mono (Ioi_subset_Ioi (by norm_num)) le_rfl)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have htp : 0 < t := zero_lt_one.trans ht
    unfold f
    rw [Real.norm_of_nonneg (by positivity)]
    calc
      _ ≤ t^(c-3)*(t^2)^(-c/2) := by
        apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg htp.le _)
        exact Real.rpow_le_rpow_of_nonpos (sq_pos_of_pos htp) (by linarith) (by linarith)
      _ = _ := by
        rw [← Real.rpow_natCast_mul htp.le, ← Real.rpow_add htp]
        congr 1
        push_cast
        ring
  rw [← Ioc_union_Ioi_eq_Ioi zero_le_one]
  exact hsmall.union hbig

noncomputable def upperHeightVolume : Measure UpperHeight :=
  (volume : Measure ℝ).comap (Subtype.val : UpperHeight → ℝ)

noncomputable def upperCoordinateVolume : Measure UpperPoint :=
  (volume : Measure ℂ).prod upperHeightVolume

noncomputable def upperVolumeDensity (p : UpperPoint) : ℝ≥0∞ := ENNReal.ofReal (p.2.val⁻¹^3)

noncomputable def upperCandidateVolume : Measure UpperPoint :=
  upperCoordinateVolume.withDensity upperVolumeDensity

noncomputable def upperCandidateGroup (κ : Measure SpinRotation) : Measure LorentzSpin :=
  Measure.map upperDecomp.symm (upperCandidateVolume.prod κ)

instance upperHeightVolume_sigmaFinite : SigmaFinite upperHeightVolume := by
  have hm : Measurable (fun t : UpperHeight => t.val) := measurable_subtype_coe
  have hh : Measure.map (fun t : UpperHeight => t.val) upperHeightVolume =
      (volume : Measure ℝ).restrict (Ioi 0) :=
    map_comap_subtype_coe (measurableSet_Ioi (a := (0 : ℝ))) volume
  apply SigmaFinite.of_map upperHeightVolume hm.aemeasurable
  rw [hh]
  infer_instance

instance upperCandidateVolume_sigmaFinite : SigmaFinite upperCandidateVolume := by
  have h : SigmaFinite upperCoordinateVolume := by unfold upperCoordinateVolume; infer_instance
  unfold upperCandidateVolume upperVolumeDensity
  infer_instance

instance upperCandidateGroup_sigmaFinite (κ : Measure SpinRotation) [SigmaFinite κ] :
    SigmaFinite (upperCandidateGroup κ) :=
  upperDecomp.symm.sigmaFinite_map

private noncomputable def upperCosh (p : UpperPoint) : ℝ :=
  (p.2.val^2 + Complex.normSq p.1 + 1)/(2*p.2.val)

theorem upperCosh_ge_one (p : UpperPoint) : 1 ≤ upperCosh p := by
  unfold upperCosh
  apply (le_div_iff₀ (mul_pos (by norm_num) p.2.prop)).mpr
  nlinarith [sq_nonneg (p.2.val-1),Complex.normSq_nonneg p.1]

private theorem upper_radial_weight_le (c : ℝ) (hc : 0 ≤ c) (p : UpperPoint) :
    p.2.val⁻¹^3 * exp (-c*arcosh (upperCosh p)) ≤
      2^c * ((1+Complex.normSq p.1)^(-c/2) *
        (p.2.val^(c-3)*(1+p.2.val^2)^(-c/2))) := by
  let t := p.2.val
  let Q := upperCosh p
  let r := arcosh Q
  let S := t^2+Complex.normSq p.1+1
  have ht : 0 < t := p.2.prop
  have hQ : 1 ≤ Q := upperCosh_ge_one p
  have hQp : 0 < Q := zero_lt_one.trans_le hQ
  have hr : 0 ≤ r := Real.arcosh_nonneg hQ
  have hcosh : Q = cosh r := (Real.cosh_arcosh hQ).symm
  have hexp : Q ≤ Real.exp r := by
    rw [hcosh,Real.cosh_eq]
    linarith [Real.exp_le_exp.mpr (show -r ≤ r by linarith)]
  have hs : 0 < S := by unfold S; linarith [sq_nonneg t,Complex.normSq_nonneg p.1]
  have hrp : exp (-c*r) ≤ Q^(-c) := by
    rw [mul_comm,Real.exp_mul]
    exact Real.rpow_le_rpow_of_nonpos hQp hexp (neg_nonpos.mpr hc)
  have hsplit := rpow_sum_le_product c (1+t^2) (1+Complex.normSq p.1) S
    hc (by positivity) (by linarith [Complex.normSq_nonneg p.1])
    (by unfold S; linarith [Complex.normSq_nonneg p.1]) (by unfold S; linarith [sq_nonneg t])
  have hQeq : Q^(-c) = 2^c*t^c*S^(-c) := by
    change (S/(2*t))^(-c) = _
    rw [Real.div_rpow hs.le (by positivity), Real.rpow_neg (by positivity : 0 ≤ 2*t),
      div_inv_eq_mul, Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) ht.le]
    ring
  change t⁻¹^3 * exp (-c*r) ≤ _
  calc
    _ ≤ t⁻¹^3 * Q^(-c) := mul_le_mul_of_nonneg_left hrp (by positivity)
    _ = 2^c * (t^(c-3)*S^(-c)) := by
      have hti : t⁻¹^3 = t^(-3 : ℝ) := by
        rw [inv_pow, Real.rpow_neg ht.le]
        norm_num [Real.rpow_natCast]
      rw [hQeq,hti]
      rw [show t^(-3 : ℝ)*(2^c*t^c*S^(-c)) = 2^c*((t^(-3 : ℝ)*t^c)*S^(-c)) by ring,
        ← Real.rpow_add ht]
      congr 2
      ring
    _ ≤ _ := by
      calc
        _ ≤ 2^c * (t^(c-3)*((1+t^2)^(-c/2)*(1+Complex.normSq p.1)^(-c/2))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsplit (by positivity)) (by positivity)
        _ = _ := by ring

theorem upperCandidate_base_integrable (c : ℝ) (hc : 2 < c) :
    Integrable (fun p : UpperPoint => exp (-c*arcosh (upperCosh p))) upperCandidateVolume := by
  have hval : Measurable (fun p : UpperPoint => p.2.val) :=
    measurable_subtype_coe.comp measurable_snd
  have hrad : Measurable (fun p : UpperPoint => arcosh (upperCosh p)) := by
    have hQ : Measurable upperCosh := by
      exact (((hval.pow_const 2).add (Complex.continuous_normSq.measurable.comp
        measurable_fst)).add_const 1).div (hval.const_mul 2)
    unfold arcosh
    exact Real.measurable_log.comp
      (hQ.add (Real.continuous_sqrt.measurable.comp ((hQ.pow_const 2).sub measurable_const)))
  have hW : Measurable upperVolumeDensity :=
    (hval.inv.pow_const 3).ennreal_ofReal
  unfold upperCandidateVolume
  apply (integrable_withDensity_iff_integrable_smul' hW (ae_of_all _ fun _ =>
    ENNReal.ofReal_lt_top)).mpr
  have h₁ : Integrable (fun z : ℂ => (1+Complex.normSq z)^(-c/2)) := by
    simpa only [show -(c/2) = -c/2 by ring] using integrable_complex_quadratic_tail (c/2) (by linarith : 1 < c/2)
  have h₂ : Integrable (fun t : UpperHeight => t.val^(c-3)*(1+t.val^2)^(-c/2)) upperHeightVolume :=
    (integrableOn_iff_comap_subtypeVal measurableSet_Ioi).mp (integrable_height_envelope c hc)
  have he := (Integrable.mul_prod h₁ h₂).const_mul (2^c)
  have hf : Measurable (fun p : UpperPoint =>
      (upperVolumeDensity p).toReal • exp (-c*arcosh (upperCosh p))) :=
    hW.ennreal_toReal.mul (hrad.const_mul (-c)).exp
  refine he.mono' hf.aestronglyMeasurable (ae_of_all _ fun p => ?_)
  change ‖(upperVolumeDensity p).toReal * exp (-c*arcosh (upperCosh p))‖ ≤ _
  rw [Real.norm_of_nonneg (by positivity),upperVolumeDensity,
    ENNReal.toReal_ofReal (pow_nonneg (inv_nonneg.mpr p.2.prop.le) _)]
  exact upper_radial_weight_le c (by linarith) p

/-- The 3-dimensional upper-half-space density yields finite rapidity
moments in the range needed by the five-star bound. The fiber
only needs finite volume for this statement. -/
theorem upperCandidate_origin_integrable (κ : Measure SpinRotation) [IsFiniteMeasure κ]
    (c : ℝ) (hc : 2 < c) :
    Integrable (fun g : LorentzSpin => exp (-c*lorentzRapidity g)) (upperCandidateGroup κ) := by
  unfold upperCandidateGroup
  apply (upperDecomp.symm.measurableEmbedding.integrable_map_iff).mpr
  have hi := (upperCandidate_base_integrable c hc).comp_fst κ
  refine hi.congr (ae_of_all _ fun p => ?_)
  change exp (-c*arcosh (upperCosh p.1)) = exp (-c*lorentzRapidity (upperDecomp.symm p))
  let g := upperDecomp.symm p
  have hp : upperPoint g = p.1 := congrArg Prod.fst (upperDecomp.apply_symm_apply p)
  rw [lorentzRapidity_upper]
  change exp (-c*arcosh (upperCosh p.1)) = exp (-c*arcosh (upperCosh (upperPoint g)))
  rw [hp]

theorem coherentDaughter_upperCandidate_uniform (κ : Measure SpinRotation) [IsFiniteMeasure κ]
    [Measure.IsMulLeftInvariant (upperCandidateGroup κ)] (data : DaughterData)
    {a : ℝ} (ha : 4/5 < a) (ha' : a < 1) :
    Integrable (coherentDaughterIntegrand data)
      (Measure.pi fun _ : Fin 4 => upperCandidateGroup κ) ∧
      ‖coherentDaughterAmplitude (upperCandidateGroup κ) data‖ ≤ physicalWedgeRadialConstant a^10 *
        (∫ g, exp (-(5*a/2) * lorentzRapidity g) ∂upperCandidateGroup κ)^4 := by
  have h := upperCandidate_origin_integrable κ (5*a/2) (by linarith)
  exact ⟨(coherentDaughter_uniform _ data (by linarith) ha' h).1,
    coherentDaughter_amplitude_le_explicit _ data (by linarith) ha' h⟩

end SpinSummability.GrowingCut
