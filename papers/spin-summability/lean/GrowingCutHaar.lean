import GrowingCutUpperLeftInvariant
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.Topology.Instances.Matrix

/-! Genuine compact Haar probability and the comparison of the explicit
Lorentz chart measure with topological Haar measure. -/
namespace SpinSummability.GrowingCut

open Matrix Complex Set MeasureTheory TopologicalSpace
open scoped ENNReal

private abbrev SpinMatrix := Matrix (Fin 2) (Fin 2) ℂ

local instance : MeasurableSpace SpinMatrix :=
  inferInstanceAs (MeasurableSpace (Fin 2 → Fin 2 → ℂ))

local instance : BorelSpace SpinMatrix :=
  inferInstanceAs (BorelSpace (Fin 2 → Fin 2 → ℂ))

local instance : SecondCountableTopology SpinMatrix :=
  inferInstanceAs (SecondCountableTopology (Fin 2 → Fin 2 → ℂ))

local instance : LocallyCompactSpace SpinMatrix :=
  inferInstanceAs (LocallyCompactSpace (Fin 2 → Fin 2 → ℂ))

instance spinRotation_borel : BorelSpace SpinRotation :=
  Subtype.borelSpace _

instance lorentzSpin_borel : BorelSpace LorentzSpin :=
  Subtype.borelSpace _

instance lorentzSpin_secondCountable : SecondCountableTopology LorentzSpin :=
  Subtype.secondCountableTopology {A : SpinMatrix | A.det = 1}

instance spinRotation_secondCountable : SecondCountableTopology SpinRotation :=
  Subtype.secondCountableTopology (Matrix.specialUnitaryGroup (Fin 2) ℂ : Set SpinMatrix)

instance lorentzSpin_locallyCompact : LocallyCompactSpace LorentzSpin :=
  (isClosed_eq (continuous_id.matrix_det : Continuous (fun A : SpinMatrix => A.det))
    continuous_const).locallyCompactSpace

instance spinRotation_topologicalGroup : IsTopologicalGroup SpinRotation where
  continuous_mul := by
    have hm : Continuous (fun w : SpinRotation × SpinRotation => w.1.val * w.2.val) :=
      (continuous_subtype_val.comp continuous_fst).mul (continuous_subtype_val.comp continuous_snd)
    exact hm.subtype_mk _
  continuous_inv := by
    have hi : Continuous (fun w : SpinRotation => w.valᴴ) :=
      (continuous_subtype_val : Continuous (fun w : SpinRotation => w.val)).matrix_conjTranspose
    exact hi.subtype_mk _

private theorem isClosed_spinRotation_matrices :
    IsClosed (Matrix.specialUnitaryGroup (Fin 2) ℂ : Set SpinMatrix) := by
  have h : (Matrix.specialUnitaryGroup (Fin 2) ℂ : Set SpinMatrix) =
      {A | A * Aᴴ = 1} ∩ {A | A.det = 1} := by
    ext A
    change A ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ ↔ A*Aᴴ = 1 ∧ A.det = 1
    rw [Matrix.mem_specialUnitaryGroup_iff,Matrix.mem_unitaryGroup_iff]
    rfl
  rw [h]
  exact (isClosed_eq (continuous_id.mul continuous_id.matrix_conjTranspose) continuous_const).inter
    (isClosed_eq (continuous_id.matrix_det : Continuous (fun A : SpinMatrix => A.det)) continuous_const)

private theorem spinRotation_entry_norm_le (g : SpinRotation) (i j : Fin 2) :
    ‖g.val i j‖ ≤ 1 := by
  have h₀ : ‖g.val 0 0‖ ≤ 1 := by
    have h := spinRotation_unit g
    rw [← Complex.sq_norm, ← Complex.sq_norm] at h
    nlinarith [norm_nonneg (g.val 0 0), sq_nonneg ‖g.val 0 1‖]
  have h₁ : ‖g.val 0 1‖ ≤ 1 := by
    have h := spinRotation_unit g
    rw [← Complex.sq_norm, ← Complex.sq_norm] at h
    nlinarith [norm_nonneg (g.val 0 1), sq_nonneg ‖g.val 0 0‖]
  fin_cases i <;> fin_cases j
  · exact h₀
  · exact h₁
  · change ‖g.val 1 0‖ ≤ 1
    rw [spinRotation_lower_left,norm_neg,Complex.norm_conj]
    exact h₁
  · change ‖g.val 1 1‖ ≤ 1
    rw [spinRotation_lower_right,Complex.norm_conj]
    exact h₀

private theorem isCompact_spinRotation_matrices :
    IsCompact (Matrix.specialUnitaryGroup (Fin 2) ℂ : Set SpinMatrix) := by
  let S : Set SpinMatrix := Set.pi univ fun _ : Fin 2 =>
    Set.pi univ fun _ : Fin 2 => Metric.closedBall (0 : ℂ) 1
  have hS : IsCompact S := isCompact_univ_pi fun _ =>
    isCompact_univ_pi fun _ => isCompact_closedBall (0 : ℂ) 1
  apply hS.of_isClosed_subset isClosed_spinRotation_matrices
  intro A hA
  apply Set.mem_pi.2
  intro i _
  apply Set.mem_pi.2
  intro j _
  simpa only [Metric.mem_closedBall,dist_zero_right] using spinRotation_entry_norm_le ⟨A,hA⟩ i j

instance spinRotation_compact : CompactSpace SpinRotation :=
  isCompact_iff_compactSpace.mp isCompact_spinRotation_matrices

/-- The compact rotation Haar measure has total mass one. -/
noncomputable def spinRotationHaar : Measure SpinRotation :=
  Measure.haarMeasure (⊤ : PositiveCompacts SpinRotation)

instance spinRotationHaar_isHaar : Measure.IsHaarMeasure spinRotationHaar := by
  unfold spinRotationHaar
  infer_instance

instance spinRotationHaar_probability : IsProbabilityMeasure spinRotationHaar := by
  constructor
  simpa only [spinRotationHaar,PositiveCompacts.coe_top] using
    (Measure.haarMeasure_self (K₀ := (⊤ : PositiveCompacts SpinRotation)))

instance spinRotationHaar_rightInvariant : Measure.IsMulRightInvariant spinRotationHaar where
  map_mul_right_eq_self k := by
    let μ := Measure.map (· * k : SpinRotation → SpinRotation) spinRotationHaar
    have hp : IsProbabilityMeasure μ :=
      Measure.isProbabilityMeasure_map (measurable_mul_const k).aemeasurable
    have hi : Measure.IsMulLeftInvariant μ := by
      unfold μ
      infer_instance
    have h := Measure.haarMeasure_unique μ (⊤ : PositiveCompacts SpinRotation)
    rw [PositiveCompacts.coe_top,measure_univ,one_smul] at h
    exact h

def spinRotationDual (k : SpinRotation) : SpinRotation := spinRotationTranspose k⁻¹

theorem spinRotationDual_val (k : SpinRotation) :
    (spinRotationDual k).val = k.val.map (starRingEnd ℂ) := by
  unfold spinRotationDual
  rw [spinRotationTranspose_val]
  rfl

def spinRotationDualHom : SpinRotation →* SpinRotation where
  toFun := spinRotationDual
  map_one' := by
    apply Subtype.ext
    rw [spinRotationDual_val]
    exact Matrix.map_one _ (map_zero _) (map_one _)
  map_mul' g h := by
    apply Subtype.ext
    change (spinRotationDual (g*h)).val = (spinRotationDual g).val * (spinRotationDual h).val
    simp only [spinRotationDual_val]
    exact Matrix.map_mul (f := starRingEnd ℂ)

theorem spinRotationDual_involutive : Function.Involutive spinRotationDual := by
  intro g
  apply Subtype.ext
  rw [spinRotationDual_val,spinRotationDual_val]
  ext i j
  change starRingEnd ℂ (starRingEnd ℂ (g.val i j)) = _
  simp

theorem spinRotationDual_measurable : Measurable spinRotationDual := by
  have hm : Measurable (fun g : SpinRotation => g.val.map (starRingEnd ℂ)) := by
    refine measurable_pi_lambda _ fun i => measurable_pi_lambda _ fun j => ?_
    exact Complex.continuous_conj.measurable.comp (spinRotation_entry_measurable i j)
  have hval : Measurable (fun g : SpinRotation => (spinRotationDual g).val) := by
    simpa only [spinRotationDual_val] using hm
  exact (measurable_comap_iff (g := fun k : SpinRotation => k.val)).2 hval

/-- The endpoint convention in the wedge uses inverse transpose.
This dual action preserves the normalized compact Haar measure. -/
theorem spinRotationDual_haar :
    Measure.map spinRotationDual spinRotationHaar = spinRotationHaar := by
  let μ := Measure.map spinRotationDual spinRotationHaar
  have hp : IsProbabilityMeasure μ :=
    Measure.isProbabilityMeasure_map spinRotationDual_measurable.aemeasurable
  have hi : Measure.IsMulLeftInvariant μ :=
    isMulLeftInvariant_map spinRotationDualHom.toMulHom
      spinRotationDual_measurable spinRotationDual_involutive.surjective
  have h := Measure.haarMeasure_unique μ (⊤ : PositiveCompacts SpinRotation)
  rw [PositiveCompacts.coe_top,measure_univ,one_smul] at h
  exact h

theorem coherentLorentzWedge_relative_split (n : ℕ) (ρ : ℝ) (g h : LorentzSpin)
    (k l : SpinRotation) (outgoing incoming : Spinor) :
    coherentLorentzWedge n ρ ((g * includeSpinRotation k)⁻¹ * (h * includeSpinRotation l))
      outgoing incoming =
      coherentLorentzWedge n ρ (g⁻¹*h) (spinRotate (spinRotationDual l) outgoing)
        (spinRotate (spinRotationDual k) incoming) := by
  have he : (g * includeSpinRotation k)⁻¹ * (h * includeSpinRotation l) =
      includeSpinRotation k⁻¹ * (g⁻¹*h) * includeSpinRotation l := by
    simp only [_root_.mul_inv_rev,map_inv,_root_.mul_assoc]
  rw [he]
  exact coherentLorentzWedge_frames n ρ (g⁻¹*h) k⁻¹ l outgoing incoming

theorem relativeRapidity_right_compact (g h : LorentzSpin) (k l : SpinRotation) :
    relativeRapidity (g * includeSpinRotation k) (h * includeSpinRotation l) =
      relativeRapidity g h := by
  unfold relativeRapidity
  have he : (g * includeSpinRotation k)⁻¹ * (h * includeSpinRotation l) =
      includeSpinRotation k⁻¹ * (g⁻¹*h) * includeSpinRotation l := by
    simp only [_root_.mul_inv_rev,map_inv,_root_.mul_assoc]
  rw [he,lorentzRapidity_K_biinvariant]

theorem spinRotate_haar_dual_long_endpoint (axis : SpinRotation) {z : Spinor}
    (hz : spinorSize z = 1) (n : ℕ) {q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1/2) :
    Integrable (fun g : SpinRotation =>
      endpointBound n (‖(spinRotate axis (spinRotate (spinRotationDual g) z)).1‖^2) q)
      spinRotationHaar ∧
      (∫ g : SpinRotation,
        endpointBound n (‖(spinRotate axis (spinRotate (spinRotationDual g) z)).1‖^2) q
          ∂spinRotationHaar) ≤ 8 / ((n : ℝ)+2) := by
  let f := fun g : SpinRotation => endpointBound n (‖(spinRotate axis (spinRotate g z)).1‖^2) q
  obtain ⟨hi,hb⟩ := spinRotate_haar_long_endpoint spinRotationHaar axis hz n hq hq'
  have hi' : Integrable f (Measure.map spinRotationDual spinRotationHaar) := by
    rw [spinRotationDual_haar]
    exact hi
  refine ⟨(integrable_map_measure hi'.aestronglyMeasurable
    spinRotationDual_measurable.aemeasurable).mp hi', ?_⟩
  change (∫ g, f (spinRotationDual g) ∂spinRotationHaar) ≤ _
  rw [← integral_map spinRotationDual_measurable.aemeasurable hi'.aestronglyMeasurable,
    spinRotationDual_haar]
  exact hb

/-- The explicit half-space Lorentz measure with normalized compact fiber. -/
noncomputable def lorentzChartHaar : Measure LorentzSpin := upperCandidateGroup spinRotationHaar

instance lorentzChartHaar_sigmaFinite : SigmaFinite lorentzChartHaar := by
  unfold lorentzChartHaar
  infer_instance

instance lorentzChartHaar_leftInvariant : Measure.IsMulLeftInvariant lorentzChartHaar := by
  unfold lorentzChartHaar
  infer_instance

theorem lorentzChartHaar_nonzero : lorentzChartHaar ≠ 0 :=
  upperCandidateGroup_nonzero _ (IsProbabilityMeasure.ne_zero spinRotationHaar)

private theorem scalar_ne_top_of_sigmaFinite_ne_zero {X : Type*} [MeasurableSpace X]
    {μ ν : Measure X} [SigmaFinite μ] (hμ : μ ≠ 0) {c : ℝ≥0∞}
    (he : μ = c • ν) : c ≠ ∞ := by
  intro htop
  apply hμ
  rw [← Measure.measure_univ_eq_zero, ← iUnion_spanningSets μ]
  apply measure_iUnion_null
  intro i
  have hm := congrArg (fun m : Measure X => m (spanningSets μ i)) he
  change μ (spanningSets μ i) = (c • ν) (spanningSets μ i) at hm
  rw [htop, Measure.smul_apply, smul_eq_mul] at hm
  by_cases hv : ν (spanningSets μ i) = 0
  · simpa [hv] using hm
  · rw [ENNReal.top_mul hv] at hm
    exact False.elim ((measure_spanningSets_lt_top μ i).ne hm)

theorem lorentzChartHaar_normalization (K : PositiveCompacts LorentzSpin) :
    let c := lorentzChartHaar K
    c ≠ 0 ∧ c ≠ ∞ ∧ lorentzChartHaar = c • Measure.haarMeasure K := by
  intro c
  have he : lorentzChartHaar = c • Measure.haarMeasure K :=
    Measure.haarMeasure_unique lorentzChartHaar K
  have h0 : c ≠ 0 := by
    intro h
    exact lorentzChartHaar_nonzero (by simpa [h] using he)
  exact ⟨h0,scalar_ne_top_of_sigmaFinite_ne_zero lorentzChartHaar_nonzero he,he⟩

instance lorentzChartHaar_isHaar : Measure.IsHaarMeasure lorentzChartHaar := by
  let K : PositiveCompacts LorentzSpin := Classical.choice inferInstance
  obtain ⟨h0,hf,he⟩ := lorentzChartHaar_normalization K
  rw [he]
  exact Measure.IsHaarMeasure.smul (Measure.haarMeasure K) h0 hf

theorem lorentzHaar_origin_integrable (K : PositiveCompacts LorentzSpin)
    (c : ℝ) (hc : 2 < c) :
    Integrable (fun g : LorentzSpin => Real.exp (-c*lorentzRapidity g)) (Measure.haarMeasure K) := by
  obtain ⟨h0,hf,he⟩ := lorentzChartHaar_normalization K
  have h : Integrable (fun g : LorentzSpin => Real.exp (-c*lorentzRapidity g)) lorentzChartHaar :=
    upperCandidate_origin_integrable spinRotationHaar c hc
  rw [he] at h
  exact (integrable_smul_measure h0 hf).mp h

/-- The entire fixed-label daughter is absolutely integrable for any
normalization of the Lorentz Haar measure. The bound is uniform in the
labels and coherent unit spinors, but does not yet consume sector gains. -/
theorem coherentDaughter_haar_uniform (K : PositiveCompacts LorentzSpin)
    (data : DaughterData) {a : ℝ} (ha : 4/5 < a) (ha' : a < 1) :
    Integrable (coherentDaughterIntegrand data)
      (Measure.pi fun _ : Fin 4 => Measure.haarMeasure K) ∧
      ‖coherentDaughterAmplitude (Measure.haarMeasure K) data‖ ≤ physicalWedgeRadialConstant a^10 *
        (∫ g, Real.exp (-(5*a/2) * lorentzRapidity g) ∂Measure.haarMeasure K)^4 := by
  have h := lorentzHaar_origin_integrable K (5*a/2) (by linarith)
  exact ⟨(coherentDaughter_uniform _ data (by linarith) ha' h).1,
    coherentDaughter_amplitude_le_explicit _ data (by linarith) ha' h⟩

theorem lorentzAnyHaar_origin_integrable (μ : Measure LorentzSpin)
    [Measure.IsHaarMeasure μ] (c : ℝ) (hc : 2 < c) :
    Integrable (fun g : LorentzSpin => Real.exp (-c*lorentzRapidity g)) μ := by
  let K : PositiveCompacts LorentzSpin := Classical.choice inferInstance
  rw [Measure.haarMeasure_unique μ K]
  exact (lorentzHaar_origin_integrable K c hc).smul_measure K.isCompact.measure_ne_top

theorem coherentDaughter_anyHaar_uniform (μ : Measure LorentzSpin)
    [Measure.IsHaarMeasure μ] (data : DaughterData) {a : ℝ} (ha : 4/5 < a) (ha' : a < 1) :
    Integrable (coherentDaughterIntegrand data)
      (Measure.pi fun _ : Fin 4 => μ) ∧
      ‖coherentDaughterAmplitude μ data‖ ≤ physicalWedgeRadialConstant a^10 *
        (∫ g, Real.exp (-(5*a/2) * lorentzRapidity g) ∂μ)^4 := by
  have h := lorentzAnyHaar_origin_integrable μ (5*a/2) (by linarith)
  exact ⟨(coherentDaughter_uniform _ data (by linarith) ha' h).1,
    coherentDaughter_amplitude_le_explicit _ data (by linarith) ha' h⟩

end SpinSummability.GrowingCut
