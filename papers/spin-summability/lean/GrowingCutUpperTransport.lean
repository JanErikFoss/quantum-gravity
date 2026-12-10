import GrowingCutUpperJacobian

/-! Transport of the verified real half-space density and generator actions
to the complex coordinates used by the Lorentz decomposition. -/
namespace SpinSummability.GrowingCut

open MeasureTheory Set Complex
open scoped ENNReal

private noncomputable def ambientPair : (ℝ × ℂ) ≃ᵐ ℝ × (Fin 2 → ℝ) :=
  (MeasurableEquiv.refl ℝ).prodCongr
    (Complex.measurableEquivRealProd.trans (MeasurableEquiv.piFinTwo fun _ => ℝ).symm)

private noncomputable def ambientUpperChart : (ℂ × ℝ) ≃ᵐ UpperEuclid :=
  MeasurableEquiv.prodComm.trans (ambientPair.trans
    ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).symm.trans
      (MeasurableEquiv.toLp 2 (Fin 3 → ℝ))))

private theorem ambientPair_volumePreserving : MeasurePreserving ambientPair := by
  let e := Complex.measurableEquivRealProd.trans (MeasurableEquiv.piFinTwo fun _ => ℝ).symm
  have he : MeasurePreserving e :=
    ((volume_preserving_piFinTwo fun _ => ℝ).symm _).comp
      Complex.volume_preserving_equiv_real_prod
  refine ⟨ambientPair.measurable,?_⟩
  change Measure.map (Prod.map (id : ℝ → ℝ) e) (volume.prod volume) = volume.prod volume
  rw [← Measure.map_prod_map _ _ measurable_id e.measurable,Measure.map_id,he.map_eq]

private theorem ambientUpperChart_volumePreserving : MeasurePreserving ambientUpperChart := by
  exact ((PiLp.volume_preserving_toLp (Fin 3)).comp
    ((volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).symm _)).comp
      (ambientPair_volumePreserving.comp Measure.measurePreserving_swap)

private theorem ambientUpperChart_apply (z : ℂ) (t : ℝ) :
    ambientUpperChart (z,t) = WithLp.toLp 2 ![t,z.re,z.im] := by
  ext i
  fin_cases i <;> rfl

private def upperEmbedAmbient (p : UpperPoint) : ℂ × ℝ := (p.1,p.2.val)

noncomputable def upperChartEmbed : UpperPoint → UpperEuclid :=
  ambientUpperChart ∘ upperEmbedAmbient

private theorem upperEmbedAmbient_measurableEmbedding : MeasurableEmbedding upperEmbedAmbient :=
  MeasurableEmbedding.id.prodMap (MeasurableEmbedding.subtype_coe measurableSet_Ioi)

theorem upperChartEmbed_measurableEmbedding : MeasurableEmbedding upperChartEmbed :=
  ambientUpperChart.measurableEmbedding.comp upperEmbedAmbient_measurableEmbedding

theorem upperChartEmbed_apply (p : UpperPoint) :
    upperChartEmbed p = WithLp.toLp 2 ![p.2.val,p.1.re,p.1.im] :=
  ambientUpperChart_apply p.1 p.2.val

theorem upperChartEmbed_height (p : UpperPoint) : upperChartEmbed p 0 = p.2.val := by
  rw [upperChartEmbed_apply]
  rfl

theorem upperChartEmbed_norm_sq (p : UpperPoint) : ‖upperChartEmbed p‖^2 =
    p.2.val^2+normSq p.1 := by
  rw [EuclideanSpace.norm_sq_eq,upperChartEmbed_apply]
  simp [Fin.sum_univ_three,Complex.normSq_apply,sq,Real.norm_eq_abs,abs_mul_abs_self,add_assoc]

private theorem upperEmbedAmbient_volume_map :
    Measure.map upperEmbedAmbient upperCoordinateVolume =
      (volume : Measure (ℂ × ℝ)).restrict (univ ×ˢ Ioi 0) := by
  change Measure.map (Prod.map (id : ℂ → ℂ) (fun t : UpperHeight => t.val))
    ((volume : Measure ℂ).prod upperHeightVolume) = _
  have ht : Measure.map (fun t : UpperHeight => t.val) upperHeightVolume =
      (volume : Measure ℝ).restrict (Ioi 0) :=
    map_comap_subtype_coe (measurableSet_Ioi (a := (0 : ℝ))) volume
  rw [← Measure.map_prod_map _ _ measurable_id measurable_subtype_coe,Measure.map_id,ht,
    Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]

private theorem ambientUpperChart_preimage :
    ambientUpperChart ⁻¹' euclidUpperSet = (univ : Set ℂ) ×ˢ Ioi 0 := by
  ext p
  simp only [mem_preimage,mem_prod,mem_univ,true_and,mem_Ioi]
  change (0 < ambientUpperChart (p.1,p.2) 0) ↔ _
  rw [ambientUpperChart_apply]
  rfl

private theorem upperChartEmbed_coordinateVolume_map :
    Measure.map upperChartEmbed upperCoordinateVolume = volume.restrict euclidUpperSet := by
  unfold upperChartEmbed
  rw [← Measure.map_map ambientUpperChart.measurable upperEmbedAmbient_measurableEmbedding.measurable,
    upperEmbedAmbient_volume_map, ← ambientUpperChart_preimage]
  exact (ambientUpperChart_volumePreserving.restrict_preimage_emb
    ambientUpperChart.measurableEmbedding euclidUpperSet).map_eq

private theorem map_withDensity_comp {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {f : X → Y} (hf : Measurable f) (μ : Measure X) {w : Y → ℝ≥0∞} (hw : Measurable w) :
    Measure.map f (μ.withDensity (w ∘ f)) = (Measure.map f μ).withDensity w := by
  ext s hs
  rw [Measure.map_apply hf hs,withDensity_apply _ (hf hs),withDensity_apply _ hs,
    ← lintegral_indicator (hf hs), ← lintegral_indicator hs]
  rw [lintegral_map (hw.indicator hs) hf]
  apply lintegral_congr
  intro x
  by_cases hx : f x ∈ s
  · rw [indicator_of_mem hx, indicator_of_mem (show x ∈ f ⁻¹' s from hx)]
    rfl
  · rw [indicator_of_notMem hx,indicator_of_notMem (show x ∉ f ⁻¹' s from hx)]

private theorem euclidUpperDensity_measurable : Measurable euclidUpperDensity := by
  unfold euclidUpperDensity
  exact ((show Continuous (fun x : UpperEuclid => x 0) by fun_prop).measurable.inv.pow_const 3).ennreal_ofReal

/-- The real weighted volume is exactly the base measure of the complex
Lorentz chart, not just an equivalent measure class. -/
theorem upperChartEmbed_candidate_map :
    Measure.map upperChartEmbed upperCandidateVolume = euclidUpperVolume := by
  have he : upperVolumeDensity = euclidUpperDensity ∘ upperChartEmbed := by
    funext p
    simp [upperVolumeDensity,euclidUpperDensity,upperChartEmbed_height]
  unfold upperCandidateVolume euclidUpperVolume
  rw [he,map_withDensity_comp upperChartEmbed_measurableEmbedding.measurable _
    euclidUpperDensity_measurable,upperChartEmbed_coordinateVolume_map]

private theorem upperCandidate_map_of_euclid {f : UpperPoint → UpperPoint}
    {F : UpperEuclid → UpperEuclid} (hf : Measurable f) (hF : Measurable F)
    (h : ∀ p, upperChartEmbed (f p) = F (upperChartEmbed p))
    (hp : Measure.map F euclidUpperVolume = euclidUpperVolume) :
    Measure.map f upperCandidateVolume = upperCandidateVolume := by
  have hm : Measure.map upperChartEmbed (Measure.map f upperCandidateVolume) =
      Measure.map upperChartEmbed upperCandidateVolume := by
    rw [Measure.map_map upperChartEmbed_measurableEmbedding.measurable hf,upperChartEmbed_candidate_map]
    have he : upperChartEmbed ∘ f = F ∘ upperChartEmbed := funext h
    rw [he,← Measure.map_map hF upperChartEmbed_measurableEmbedding.measurable,
      upperChartEmbed_candidate_map,hp]
  have h' := congrArg (Measure.comap upperChartEmbed) hm
  simpa only [upperChartEmbed_measurableEmbedding.comap_map] using h'

theorem upperCandidate_base_frame_invariant (z : ℂ) (t : UpperHeight) :
    Measure.map (upperBaseAction (upperFrame z t)) upperCandidateVolume = upperCandidateVolume := by
  let v : UpperEuclid := WithLp.toLp 2 ![(0:ℝ),z.re,z.im]
  have hv : v 0 = 0 := rfl
  let F := euclidUpperSimilarity v t.val
  have hF : Measurable F := by unfold F euclidUpperSimilarity; fun_prop
  refine upperCandidate_map_of_euclid (upperBaseAction_measurable _) hF (fun p => ?_)
    (euclidUpperVolume_similarity v t.val t.prop hv)
  rw [upperBaseAction_frame,upperChartEmbed_apply,upperChartEmbed_apply]
  ext i
  fin_cases i <;>
    simp [F,euclidUpperSimilarity,v,upperHeightMul,Complex.mul_re,Complex.mul_im,add_comm]

theorem upperCandidate_base_weyl_invariant :
    Measure.map (upperBaseAction (includeSpinRotation upperWeyl)) upperCandidateVolume =
      upperCandidateVolume := by
  let F : UpperEuclid → UpperEuclid := euclidUpperReflect ∘ euclidUpperInversion
  have hi : Measurable euclidUpperInversion := by
    change Measurable (fun x => euclidUpperInversion x)
    simp_rw [euclidUpperInversion_apply]
    exact (measurable_id.norm.inv.pow_const 2).smul measurable_id
  have hF : Measurable F := euclidUpperReflect.continuous.measurable.comp hi
  refine upperCandidate_map_of_euclid (upperBaseAction_measurable _) hF (fun p => ?_)
    euclidUpperVolume_weyl
  let d := p.2.val^2+normSq p.1
  have hnorm : ‖upperChartEmbed p‖^2 = d := upperChartEmbed_norm_sq p
  rw [upperBaseAction_weyl]
  change upperChartEmbed (upperWeylPoint p) = euclidUpperReflect (euclidUpperInversion (upperChartEmbed p))
  have hz : (upperWeylPoint p).1 =
      -(starRingEnd ℂ p.1) * (↑(d⁻¹) : ℂ) := by
    change -(starRingEnd ℂ p.1)/(d : ℂ) = _
    rw [Complex.ofReal_inv,div_eq_mul_inv]
  have ht : (upperWeylPoint p).2.val = p.2.val/d := rfl
  rw [euclidUpperInversion_apply,inv_pow,hnorm,upperChartEmbed_apply,upperChartEmbed_apply]
  ext i
  have hd : 0 < d := add_pos_of_pos_of_nonneg (sq_pos_of_pos p.2.prop) (normSq_nonneg _)
  fin_cases i <;>
    simp [euclidUpperReflect_apply,hz,ht,div_eq_mul_inv,Complex.mul_re,Complex.mul_im,mul_comm] <;>
    left <;> field_simp [hd.ne']

end SpinSummability.GrowingCut
