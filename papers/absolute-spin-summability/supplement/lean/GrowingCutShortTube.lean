import GrowingCutShortBivectorGap
import GrowingCutHaar

/-!
# Haar volume of a bounded-rapidity tube at the standard pole

The upper-half-space chart turns the two small off-diagonal entries
into two disks: one in the horizontal base coordinate and one in
the compact rotation. The height and its density stay bounded.
-/
namespace SpinSummability.GrowingCut
open Complex Matrix MeasureTheory Set Metric
open scoped Matrix ENNReal

/-- The squared off-diagonal entry has uniform distribution on (0,1)
under normalized compact Haar. -/
theorem spinRotationHaar_offDiagonal_sq_map :
    Measure.map (fun k : SpinRotation => ‖k.val 0 1‖ ^ 2) spinRotationHaar =
      volume.restrict (Ioo (0 : ℝ) 1) := by
  have hz : spinorSize ((0,1) : Spinor) = 1 := by simp [spinorSize]
  have he (k : SpinRotation) :
      ‖k.val 0 1‖ ^ 2 = spinRayPole ((1 : SpinRotation) • (k • spinorRay ((0,1) : Spinor))) := by
    rw [← spinRotate_pole_framed 1 k hz]
    simp [spinRotate_eq]
  simp_rw [he]
  exact spinRotation_haar_pole_framed spinRotationHaar 1 (spinorRay ((0,1) : Spinor))

theorem spinRotationHaar_offDiagonal_disk_le (s : ℝ) (hs : 0 ≤ s) :
    spinRotationHaar {k : SpinRotation | ‖k.val 0 1‖ ≤ s} ≤ ENNReal.ofReal (s ^ 2) := by
  let f (k : SpinRotation) := ‖k.val 0 1‖ ^ 2
  have hm : Measurable f := by
    have h : Continuous (fun k : SpinRotation => k.val 0 1) :=
      (continuous_apply 1).comp ((continuous_apply 0).comp continuous_subtype_val)
    exact (h.norm.pow _).measurable
  have hset : {k : SpinRotation | ‖k.val 0 1‖ ≤ s} = f ⁻¹' Iic (s ^ 2) := by
    ext k
    exact (sq_le_sq₀ (norm_nonneg _) hs).symm
  rw [hset, ← Measure.map_apply hm measurableSet_Iic]
  change Measure.map (fun k : SpinRotation => ‖k.val 0 1‖ ^ 2) spinRotationHaar _ ≤ _
  rw [spinRotationHaar_offDiagonal_sq_map, Measure.restrict_apply measurableSet_Iic]
  calc
    _ ≤ volume (Ioc (0 : ℝ) (s ^ 2)) :=
      measure_mono (fun x hx => ⟨hx.2.1,hx.1⟩)
    _ = _ := by rw [Real.volume_Ioc, sub_zero]

noncomputable def shortTubeEntrySize (R : ℝ) : ℝ := Real.sqrt (2 * Real.cosh R)

theorem shortTubeEntrySize_pos (R : ℝ) : 0 < shortTubeEntrySize R :=
  Real.sqrt_pos.2 (by positivity [Real.cosh_pos R])

theorem shortTubeEntrySize_sq (R : ℝ) : shortTubeEntrySize R ^ 2 = 2 * Real.cosh R :=
  Real.sq_sqrt (by positivity [Real.cosh_pos R])

private theorem leftGram_diag_re (g : LorentzSpin) (i : Fin 2) :
    (leftGram g i i).re = ‖g.val i 0‖ ^ 2 + ‖g.val i 1‖ ^ 2 := by
  simp only [leftGram, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply,
    Complex.star_def, Complex.mul_conj, ← Complex.sq_norm, Complex.add_re, Complex.ofReal_re]

private theorem upperHeightInv_le (g : LorentzSpin) {R : ℝ} (hg : lorentzRapidity g ≤ R) :
    (upperHeight g).val⁻¹ ≤ 2 * shortTubeEntrySize R ^ 2 := by
  change ((leftGram g 1 1).re⁻¹)⁻¹ ≤ _
  rw [inv_inv, leftGram_diag_re]
  have h₀ := pow_le_pow_left₀ (norm_nonneg _) (lorentzSpin_entry_norm_le_of_rapidity g hg 1 0) 2
  have h₁ := pow_le_pow_left₀ (norm_nonneg _) (lorentzSpin_entry_norm_le_of_rapidity g hg 1 1) 2
  unfold shortTubeEntrySize
  linarith

private theorem upperHeight_le (g : LorentzSpin) {R : ℝ} (hg : lorentzRapidity g ≤ R) :
    (upperHeight g).val ≤ 2 * shortTubeEntrySize R ^ 2 := by
  have h := congrArg (fun A : SpinMatrix => (A 0 0).re) (leftGram_eq_upperGram g)
  change (leftGram g 0 0).re =
    (↑((upperHeight g).val + normSq (upperHorizontal g) / (upperHeight g).val) : ℂ).re at h
  rw [Complex.ofReal_re, leftGram_diag_re] at h
  have h₀ := pow_le_pow_left₀ (norm_nonneg _) (lorentzSpin_entry_norm_le_of_rapidity g hg 0 0) 2
  have h₁ := pow_le_pow_left₀ (norm_nonneg _) (lorentzSpin_entry_norm_le_of_rapidity g hg 0 1) 2
  unfold shortTubeEntrySize
  linarith [div_nonneg (normSq_nonneg (upperHorizontal g)) (upperHeight g).prop.le]

private theorem upperHorizontalTube_le (g : LorentzSpin) {R ε : ℝ}
    (hg : lorentzRapidity g ≤ R) (hε : 0 ≤ ε) (hδ : poleBivectorMismatch g 1 ≤ ε) :
    ‖upperHorizontal g‖ ≤ (4 * shortTubeEntrySize R ^ 4) * ε := by
  let B := shortTubeEntrySize R
  have hB := (shortTubeEntrySize_pos R).le
  have hbound := poleBivectorMismatch_controls_offDiagonal g hg
  have h₀ : ‖g.val 0 1‖ ≤ B * ε := hbound.1.trans (mul_le_mul_of_nonneg_left hδ hB)
  have h₁ : ‖g.val 1 0‖ ≤ B * ε := hbound.2.trans (mul_le_mul_of_nonneg_left hδ hB)
  have hGram : ‖leftGram g 0 1‖ ≤ 2 * B ^ 2 * ε := by
    simp only [leftGram, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply]
    refine (norm_add_le _ _).trans ?_
    simp only [norm_mul, norm_star]
    calc
      _ ≤ B * (B * ε) + (B * ε) * B :=
        add_le_add
          (mul_le_mul (lorentzSpin_entry_norm_le_of_rapidity g hg 0 0) h₁ (norm_nonneg _) hB)
          (mul_le_mul h₀ (lorentzSpin_entry_norm_le_of_rapidity g hg 1 1) (norm_nonneg _) (by positivity))
      _ = _ := by ring
  unfold upperHorizontal
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (upperHeight g).prop.le]
  calc
    _ ≤ (2 * B ^ 2 * ε) * (2 * B ^ 2) :=
      mul_le_mul hGram (upperHeight_le g hg) (upperHeight g).prop.le (by positivity)
    _ = _ := by ring

private theorem upperFiberTube_le (g : LorentzSpin) {R ε : ℝ}
    (hg : lorentzRapidity g ≤ R) (hδ : poleBivectorMismatch g 1 ≤ ε) :
    ‖(upperFiber g).val 0 1‖ ≤ (2 * shortTubeEntrySize R ^ 2) * ε := by
  let B := shortTubeEntrySize R
  let t : ℝ := (upperHeight g).val
  let k := upperFiber g
  have hB := (shortTubeEntrySize_pos R).le
  have hbound := poleBivectorMismatch_controls_offDiagonal g hg
  have hb : ‖g.val 1 0‖ ≤ B * ε := hbound.2.trans (mul_le_mul_of_nonneg_left hδ hB)
  have ht : 0 < t := (upperHeight g).prop
  have hs : 0 < Real.sqrt t := Real.sqrt_pos.2 ht
  have heq := congrArg (fun a : LorentzSpin => a.val 1 0) (upperFrame_upperFiber g)
  have hentry : (↑(Real.sqrt t) : ℂ)⁻¹ * k.val 1 0 = g.val 1 0 := by
    change ((upperFrame (upperPoint g).1 (upperPoint g).2).val * k.val) 1 0 = _ at heq
    rw [Matrix.mul_apply, Fin.sum_univ_two] at heq
    change 0 * k.val 0 0 + (↑(Real.sqrt t) : ℂ)⁻¹ * k.val 1 0 = _ at heq
    simpa using heq
  have hnorm := congrArg norm hentry
  rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hs.le,
    spinRotation_lower_left, norm_neg, Complex.norm_conj] at hnorm
  have hk : ‖k.val 0 1‖ = Real.sqrt t * ‖g.val 1 0‖ := by
    rw [← hnorm, ← mul_assoc, mul_inv_cancel₀ hs.ne', one_mul]
  have hsB : Real.sqrt t ≤ 2 * B := by
    have h := upperHeight_le g hg
    have he : t ≤ (2 * B) ^ 2 := by
      change t ≤ 2 * B ^ 2 at h
      nlinarith [sq_nonneg B]
    exact (Real.sqrt_le_sqrt he).trans_eq (Real.sqrt_sq (by positivity))
  rw [hk]
  exact (mul_le_mul hsB hb (norm_nonneg _) (by positivity)).trans_eq (by ring)

def boundedPoleTube (R ε : ℝ) : Set LorentzSpin :=
  {g | lorentzRapidity g ≤ R ∧ poleBivectorMismatch g 1 ≤ ε}

private def upperTubeHeightBand (T : ℝ) : Set UpperHeight :=
  {t | t.val ≤ T ∧ t.val⁻¹ ≤ T}

private theorem upperTubeHeightBand_measurable (T : ℝ) : MeasurableSet (upperTubeHeightBand T) :=
  (measurable_subtype_coe measurableSet_Iic).inter (measurable_subtype_coe.inv measurableSet_Iic)

private theorem upperTubeHeightBand_le (T : ℝ) :
    upperHeightVolume (upperTubeHeightBand T) ≤ ENNReal.ofReal T := by
  have hsub : upperTubeHeightBand T ⊆ (Subtype.val : UpperHeight → ℝ) ⁻¹' Ioc 0 T :=
    fun t ht => ⟨t.prop, ht.1⟩
  refine (measure_mono hsub).trans_eq ?_
  rw [← Measure.map_apply measurable_subtype_coe measurableSet_Ioc]
  have he : Measure.map (fun t : UpperHeight => t.val) upperHeightVolume =
      (volume : Measure ℝ).restrict (Ioi 0) :=
    map_comap_subtype_coe (measurableSet_Ioi (a := (0 : ℝ))) volume
  rw [he, Measure.restrict_apply measurableSet_Ioc,
    inter_eq_left.mpr (fun _ ht => ht.1), Real.volume_Ioc, sub_zero]

private theorem complex_disk_volume_le (s : ℝ) (hs : 0 ≤ s) :
    (volume : Measure ℂ) (closedBall 0 s) ≤ ENNReal.ofReal (4 * s ^ 2) := by
  let Q := Icc (-s) s ×ˢ Icc (-s) s
  have hsub : closedBall (0 : ℂ) s ⊆ Complex.measurableEquivRealProd ⁻¹' Q := by
    intro w hw
    have h := mem_closedBall_zero_iff.mp hw
    change w.re ∈ Icc (-s) s ∧ w.im ∈ Icc (-s) s
    exact ⟨abs_le.mp ((Complex.abs_re_le_norm _).trans h),
      abs_le.mp ((Complex.abs_im_le_norm _).trans h)⟩
  refine (measure_mono hsub).trans_eq ?_
  have hQ : MeasurableSet Q := measurableSet_Icc.prod measurableSet_Icc
  rw [Complex.volume_preserving_equiv_real_prod.measure_preimage hQ.nullMeasurableSet,
    show Q = Icc (-s) s ×ˢ Icc (-s) s from rfl]
  change ((volume : Measure ℝ).prod (volume : Measure ℝ)) _ = _
  rw [Measure.prod_prod, Real.volume_Icc, ← ENNReal.ofReal_mul (by linarith : 0 ≤ s - -s)]
  congr 1
  ring

private theorem upperCandidateVolume_disk_band_le (s T : ℝ) (hs : 0 ≤ s) (hT : 0 ≤ T) :
    upperCandidateVolume (closedBall (0 : ℂ) s ×ˢ upperTubeHeightBand T) ≤
      ENNReal.ofReal (4 * s ^ 2 * T ^ 4) := by
  let A : Set UpperPoint := closedBall (0 : ℂ) s ×ˢ upperTubeHeightBand T
  have hA : MeasurableSet A := measurableSet_closedBall.prod (upperTubeHeightBand_measurable T)
  unfold upperCandidateVolume
  rw [withDensity_apply _ hA]
  have he : ∀ᵐ p ∂(upperCoordinateVolume.restrict A),
      upperVolumeDensity p ≤ ENNReal.ofReal (T ^ 3) := by
    filter_upwards [ae_restrict_mem hA] with p hp
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (inv_nonneg.mpr p.2.prop.le) hp.2.2 _)
  apply (lintegral_mono_ae he).trans
  rw [lintegral_const, Measure.restrict_apply_univ]
  change ENNReal.ofReal (T ^ 3) *
      upperCoordinateVolume (closedBall (0 : ℂ) s ×ˢ upperTubeHeightBand T) ≤ _
  rw [upperCoordinateVolume, Measure.prod_prod]
  have hh := upperTubeHeightBand_le T
  calc
    _ ≤ ENNReal.ofReal (T ^ 3) * (ENNReal.ofReal (4 * s ^ 2) * ENNReal.ofReal T) :=
      mul_le_mul_right (mul_le_mul' (complex_disk_volume_le s hs) hh) _
    _ = _ := by
      repeat rw [← ENNReal.ofReal_mul (by positivity)]
      congr 1
      ring

/-- Four-dimensional Haar-volume bound for the geometric matching
tube at the standard pole. -/
theorem lorentzChartHaar_boundedPoleTube_le (R ε : ℝ) (hε : 0 ≤ ε) :
    let B := shortTubeEntrySize R
    let T := 2 * B ^ 2
    lorentzChartHaar (boundedPoleTube R ε) ≤
      ENNReal.ofReal (4 * (4 * B ^ 4) ^ 2 * T ^ 6 * ε ^ 4) := by
  let B := shortTubeEntrySize R
  let T := 2 * B ^ 2
  let s := 4 * B ^ 4 * ε
  let A : Set UpperPoint := closedBall (0 : ℂ) s ×ˢ upperTubeHeightBand T
  let K : Set SpinRotation := {k | ‖k.val 0 1‖ ≤ T * ε}
  have hB := (shortTubeEntrySize_pos R).le
  have hT : 0 ≤ T := by dsimp [T]; positivity
  have hs : 0 ≤ s := by dsimp [s]; positivity
  have hsub : boundedPoleTube R ε ⊆ upperDecomp.symm '' (A ×ˢ K) := by
    intro g hg
    refine ⟨upperDecomp g, ?_, upperDecomp.symm_apply_apply g⟩
    refine ⟨⟨?_, upperHeight_le g hg.1, upperHeightInv_le g hg.1⟩,
      upperFiberTube_le g hg.1 hg.2⟩
    exact mem_closedBall_zero_iff.mpr (upperHorizontalTube_le g hg.1 hε hg.2)
  apply (measure_mono hsub).trans
  unfold lorentzChartHaar upperCandidateGroup
  rw [upperDecomp.symm.map_apply, Set.preimage_image_eq _ upperDecomp.symm.injective,
    Measure.prod_prod]
  refine (mul_le_mul' (upperCandidateVolume_disk_band_le s T hs hT)
    (spinRotationHaar_offDiagonal_disk_le (T * ε) (mul_nonneg hT hε))).trans_eq ?_
  rw [← ENNReal.ofReal_mul (by positivity)]
  congr 1
  dsimp [s]
  ring

/-- The chart Haar measure is right invariant under the compact
subgroup, directly from its product description. -/
theorem lorentzChartHaar_map_mul_right_rotation (k : SpinRotation) :
    Measure.map (fun g : LorentzSpin => g * includeSpinRotation k) lorentzChartHaar =
      lorentzChartHaar := by
  let f : UpperPoint × SpinRotation → UpperPoint × SpinRotation := Prod.map id (· * k)
  have hf : Measurable f := measurable_id.prodMap (measurable_mul_const k)
  have he : (fun g : LorentzSpin => g * includeSpinRotation k) ∘ upperDecomp.symm =
      (upperDecomp.symm : UpperPoint × SpinRotation → LorentzSpin) ∘ f := by
    funext p
    change (upperFrame p.1.1 p.1.2 * includeSpinRotation p.2) * includeSpinRotation k =
      upperFrame p.1.1 p.1.2 * includeSpinRotation (p.2 * k)
    rw [map_mul, mul_assoc]
  have hmap : Measure.map f (upperCandidateVolume.prod spinRotationHaar) =
      upperCandidateVolume.prod spinRotationHaar := by
    unfold f
    rw [← Measure.map_prod_map _ _ measurable_id (measurable_mul_const k),
      Measure.map_id, map_mul_right_eq_self]
  unfold lorentzChartHaar upperCandidateGroup
  rw [Measure.map_map (measurable_mul_const _) upperDecomp.symm.measurable, he,
    ← Measure.map_map upperDecomp.symm.measurable hf, hmap]

private theorem compact_conj_sqSize (k : SpinRotation) (A : SpinMatrix) :
    spinMatrixSqSize (k.val * A * k.valᴴ) = spinMatrixSqSize A := by
  have hk : k.valᴴ * k.val = 1 := Matrix.mem_unitaryGroup_iff'.mp k.prop.1
  apply Complex.ofReal_injective
  rw [← trace_mul_conjTranspose_sqSize, ← trace_mul_conjTranspose_sqSize,
    Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  have he : k.val * A * k.valᴴ * (k.val * (Aᴴ * k.valᴴ)) =
      k.val * (A * (k.valᴴ * k.val) * Aᴴ) * k.valᴴ := by noncomm_ring
  rw [he, hk, mul_one, Matrix.trace_mul_comm, ← mul_assoc, hk, one_mul]

private theorem includeRotation_inv_val (k : SpinRotation) :
    ((includeSpinRotation k)⁻¹ : LorentzSpin).val = k.valᴴ := by
  rw [← map_inv]
  rfl

theorem framedPoleMismatch_eq_standard (g : LorentzSpin) (k l : SpinRotation) :
    poleBivectorMismatch (includeSpinRotation k) (includeSpinRotation l * g) =
      poleBivectorMismatch (includeSpinRotation l * g * includeSpinRotation k⁻¹) 1 := by
  let K := includeSpinRotation k
  let L := includeSpinRotation l
  have hK : (includeSpinRotation k)⁻¹ = includeSpinRotation k⁻¹ := (map_inv _ _).symm
  have h₁ := poleBivector_mul (L * g) K⁻¹
  have h₂ := poleBivector_mul K K⁻¹
  simp only [mul_inv_cancel, poleBivector_one, inv_inv] at h₂
  simp only [inv_inv] at h₁
  change poleBivectorMismatch K (L*g) = poleBivectorMismatch (L*g*includeSpinRotation k⁻¹) 1
  rw [← hK]
  unfold poleBivectorMismatch
  rw [poleBivector_one, h₁, h₂, ← Matrix.sub_mul, ← Matrix.mul_sub]
  rw [show K.val = k.val from rfl, show (K⁻¹ : LorentzSpin).val = k.valᴴ from includeRotation_inv_val k,
    compact_conj_sqSize, ← neg_sub (poleBivector K) (poleBivector (L*g))]
  simp only [spinMatrixSqSize, Matrix.neg_apply, norm_neg]

theorem boundedPoleTube_measurable (R ε : ℝ) : MeasurableSet (boundedPoleTube R ε) := by
  have hc : Continuous (fun g : LorentzSpin => poleBivector g) := by
    have ha : Continuous (fun g : LorentzSpin => g.val) := continuous_subtype_val
    have hb := ha.comp (continuous_inv : Continuous (fun g : LorentzSpin => g⁻¹))
    exact (hb.mul continuous_const).mul ha
  have hd : Continuous (fun g : LorentzSpin => poleBivector g - poleBivector 1) :=
    hc.sub continuous_const
  have hsum : Continuous (fun g : LorentzSpin => spinMatrixSqSize (poleBivector g - poleBivector 1)) := by
    unfold spinMatrixSqSize
    exact continuous_finset_sum _ fun i _ => continuous_finset_sum _ fun j _ =>
      (((continuous_apply j).comp ((continuous_apply i).comp hd)).norm.pow _)
  have h : Measurable (fun g : LorentzSpin => poleBivectorMismatch g 1) :=
    (Real.continuous_sqrt.comp hsum).measurable
  exact (lorentzRapidity_measurable measurableSet_Iic).inter (h measurableSet_Iic)

/-- The same volume bound holds uniformly for the two unit endpoint
frames of an actual coherent short wedge. -/
theorem lorentzChartHaar_framedPoleTube_le (R ε : ℝ) (hε : 0 ≤ ε) (k l : SpinRotation) :
    let B := shortTubeEntrySize R
    let T := 2 * B ^ 2
    lorentzChartHaar {g : LorentzSpin | lorentzRapidity g ≤ R ∧
      poleBivectorMismatch (includeSpinRotation k) (includeSpinRotation l * g) ≤ ε} ≤
      ENNReal.ofReal (4 * (4 * B ^ 4) ^ 2 * T ^ 6 * ε ^ 4) := by
  let f (g : LorentzSpin) := includeSpinRotation l * g * includeSpinRotation k⁻¹
  have hf : Measurable f := (measurable_const_mul _).mul_const _
  have hset : {g : LorentzSpin | lorentzRapidity g ≤ R ∧
      poleBivectorMismatch (includeSpinRotation k) (includeSpinRotation l * g) ≤ ε} =
      f ⁻¹' boundedPoleTube R ε := by
    ext g
    change (_ ∧ _) ↔ (_ ∧ _)
    rw [framedPoleMismatch_eq_standard g k l]
    change lorentzRapidity g ≤ R ∧ poleBivectorMismatch (f g) 1 ≤ ε ↔
      lorentzRapidity (f g) ≤ R ∧ poleBivectorMismatch (f g) 1 ≤ ε
    rw [show lorentzRapidity (f g) = lorentzRapidity g from
      lorentzRapidity_K_biinvariant g l k⁻¹]
  have hm : Measure.map f lorentzChartHaar = lorentzChartHaar := by
    change Measure.map ((fun g : LorentzSpin => g * includeSpinRotation k⁻¹) ∘
      (fun g : LorentzSpin => includeSpinRotation l * g)) lorentzChartHaar = _
    rw [← Measure.map_map (measurable_mul_const _) (measurable_const_mul _),
      map_mul_left_eq_self, lorentzChartHaar_map_mul_right_rotation]
  rw [hset, ← Measure.map_apply hf (boundedPoleTube_measurable R ε), hm]
  exact lorentzChartHaar_boundedPoleTube_le R ε hε

end SpinSummability.GrowingCut
