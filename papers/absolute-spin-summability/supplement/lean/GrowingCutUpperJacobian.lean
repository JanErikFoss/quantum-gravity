import GrowingCutUpperIntegral
import Mathlib.Geometry.Euclidean.Inversion.Calculus

/-! The half-space density is preserved by Euclidean inversion and by
similarities that fix the boundary plane. This is the local Jacobian
part of the Haar-invariance argument. -/
namespace SpinSummability.GrowingCut

open Set MeasureTheory
open scoped ENNReal

abbrev UpperEuclid := EuclideanSpace ℝ (Fin 3)

def euclidUpperSet : Set UpperEuclid := {x | 0 < x 0}

private theorem euclidUpperSet_measurable : MeasurableSet euclidUpperSet :=
  (isOpen_lt continuous_const (show Continuous (fun x : UpperEuclid => x 0) by fun_prop)).measurableSet

noncomputable def euclidUpperDensity (x : UpperEuclid) : ℝ≥0∞ :=
  ENNReal.ofReal ((x 0)⁻¹^3)

noncomputable def euclidUpperVolume : Measure UpperEuclid :=
  (volume.restrict euclidUpperSet).withDensity euclidUpperDensity

private theorem map_weighted_restrict_eq
    (S : Set UpperEuclid) (hS : MeasurableSet S) (w : UpperEuclid → ℝ≥0∞)
    {f : UpperEuclid → UpperEuclid} {D : UpperEuclid → UpperEuclid →L[ℝ] UpperEuclid}
    (hf : Measurable f) (hmap : MapsTo f S S) (hsurj : SurjOn f S S)
    (hinj : InjOn f S) (hD : ∀ x ∈ S, HasFDerivAt f (D x) x)
    (hw : ∀ x ∈ S, ENNReal.ofReal |(D x).toLinearMap.det| * w (f x) = w x) :
    Measure.map f ((volume.restrict S).withDensity w) = (volume.restrict S).withDensity w := by
  ext s hs
  have hpre : MeasurableSet (f ⁻¹' s) := hf hs
  rw [Measure.map_apply hf hs, withDensity_apply _ hpre, withDensity_apply _ hs,
    Measure.restrict_restrict hpre, Measure.restrict_restrict hs]
  have himage : f '' (f ⁻¹' s ∩ S) = s ∩ S := by
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨hx.1,hmap hx.2⟩
    · intro hy
      obtain ⟨x,hx,hxy⟩ := hsurj hy.2
      refine ⟨x,⟨?_,hx⟩,hxy⟩
      change f x ∈ s
      rw [hxy]
      exact hy.1
  rw [← himage]
  have ha := hpre.inter hS
  rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul volume ha
    (fun x hx => (hD x hx.2).hasFDerivWithinAt)
    (hinj.mono (inter_subset_right : f ⁻¹' s ∩ S ⊆ S)) w]
  exact setLIntegral_congr_fun ha (fun x hx => (hw x hx.2).symm)

noncomputable def euclidUpperInversion : UpperEuclid → UpperEuclid :=
  EuclideanGeometry.inversion 0 1

theorem euclidUpperInversion_apply (x : UpperEuclid) :
    euclidUpperInversion x = (‖x‖⁻¹)^2 • x := by
  simp [euclidUpperInversion, EuclideanGeometry.inversion,dist_eq_norm]

private theorem euclidUpperInversion_measurable : Measurable euclidUpperInversion := by
  change Measurable (fun x => euclidUpperInversion x)
  simp_rw [euclidUpperInversion_apply]
  exact (measurable_id.norm.inv.pow_const 2).smul measurable_id

private theorem euclidUpperInversion_mem {x : UpperEuclid} (hx : x ∈ euclidUpperSet) :
    euclidUpperInversion x ∈ euclidUpperSet := by
  have hx' : x ≠ 0 := by
    intro h
    simp [euclidUpperSet,h] at hx
  change 0 < (euclidUpperInversion x) 0
  rw [euclidUpperInversion_apply, PiLp.smul_apply, smul_eq_mul]
  exact mul_pos (sq_pos_of_pos (inv_pos.mpr (norm_pos_iff.mpr hx'))) hx

private noncomputable def upperInversionDerivative (x : UpperEuclid) :
    UpperEuclid →L[ℝ] UpperEuclid :=
  (‖x‖⁻¹)^2 • (((ℝ ∙ x)ᗮ.reflection) : UpperEuclid →L[ℝ] UpperEuclid)

private theorem det_abs_involutive (R : UpperEuclid →ₗ[ℝ] UpperEuclid)
    (hi : Function.Involutive R) : |LinearMap.det R| = 1 := by
  have hInv : R.comp R = LinearMap.id := LinearMap.ext hi
  have h : (LinearMap.det R)^2 = 1 := by
    rw [sq, ← LinearMap.det_comp,hInv,LinearMap.det_id]
  rcases sq_eq_one_iff.mp h with hh | hh <;> simp [hh]

private theorem det_abs_reflection (K : Submodule ℝ UpperEuclid) :
    |LinearMap.det ((K.reflection : UpperEuclid →L[ℝ] UpperEuclid).toLinearMap)| = 1 :=
  det_abs_involutive _ (Submodule.reflection_involutive K)

private theorem upperInversionDerivative_det (x : UpperEuclid) :
    |(upperInversionDerivative x).toLinearMap.det| = ((‖x‖⁻¹)^2)^3 := by
  change |LinearMap.det (((‖x‖⁻¹)^2) •
    (((ℝ ∙ x)ᗮ.reflection : UpperEuclid →L[ℝ] UpperEuclid).toLinearMap))| = _
  rw [LinearMap.det_smul, finrank_euclideanSpace_fin,abs_mul,det_abs_reflection,mul_one,
    abs_of_nonneg (by positivity)]

private theorem upperInversion_density_change (x : UpperEuclid) (hx : x ∈ euclidUpperSet) :
    ENNReal.ofReal |(upperInversionDerivative x).toLinearMap.det| *
      euclidUpperDensity (euclidUpperInversion x) = euclidUpperDensity x := by
  have hxt : 0 < x 0 := hx
  have hnorm : 0 < ‖x‖ := norm_pos_iff.mpr (by
    intro h
    simp [h] at hxt)
  rw [upperInversionDerivative_det,euclidUpperDensity,euclidUpperDensity,
    euclidUpperInversion_apply,PiLp.smul_apply,smul_eq_mul,
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [mul_inv_rev,mul_pow]
  field_simp [hnorm.ne',hxt.ne']

theorem euclidUpperVolume_inversion :
    Measure.map euclidUpperInversion euclidUpperVolume = euclidUpperVolume := by
  have hi : Function.Involutive euclidUpperInversion :=
    EuclideanGeometry.inversion_involutive (0 : UpperEuclid) one_ne_zero
  unfold euclidUpperVolume
  refine map_weighted_restrict_eq euclidUpperSet euclidUpperSet_measurable _
    euclidUpperInversion_measurable (fun _ hx => euclidUpperInversion_mem hx)
    (fun x hx => ⟨euclidUpperInversion x,euclidUpperInversion_mem hx,hi x⟩)
    hi.injective.injOn (fun x hx => ?_) upperInversion_density_change
  have hx' : x ≠ 0 := by
    intro h
    simp [euclidUpperSet,h] at hx
  simpa [euclidUpperInversion,upperInversionDerivative,dist_eq_norm] using
    (EuclideanGeometry.hasFDerivAt_inversion (R := (1 : ℝ)) hx')

noncomputable def euclidUpperSimilarity (v : UpperEuclid) (t : ℝ) (x : UpperEuclid) : UpperEuclid := v + t • x

theorem euclidUpperVolume_similarity (v : UpperEuclid) (t : ℝ) (ht : 0 < t) (hv : v 0 = 0) :
    Measure.map (euclidUpperSimilarity v t) euclidUpperVolume = euclidUpperVolume := by
  let f := euclidUpperSimilarity v t
  let D : UpperEuclid →L[ℝ] UpperEuclid := t • ContinuousLinearMap.id ℝ UpperEuclid
  have hheight (x : UpperEuclid) : f x 0 = t * x 0 := by
    simp [f,euclidUpperSimilarity,hv,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
  have hf : Measurable f := by unfold f euclidUpperSimilarity; fun_prop
  have hmap : MapsTo f euclidUpperSet euclidUpperSet := fun x hx =>
    show 0 < f x 0 by rw [hheight]; exact mul_pos ht hx
  have hsurj : SurjOn f euclidUpperSet euclidUpperSet := by
    intro y hy
    let x := t⁻¹ • (y-v)
    have hx : x ∈ euclidUpperSet := by
      change 0 < x 0
      simp only [x,PiLp.smul_apply,PiLp.sub_apply,smul_eq_mul,hv,sub_zero]
      exact mul_pos (inv_pos.mpr ht) hy
    refine ⟨x,hx,?_⟩
    unfold f euclidUpperSimilarity x
    rw [smul_smul,mul_inv_cancel₀ ht.ne',one_smul]
    abel
  have hinj : Function.Injective f := by
    intro x y h
    have hh : t • x = t • y := add_left_cancel h
    exact (smul_right_injective UpperEuclid ht.ne') hh
  have hD (x : UpperEuclid) : HasFDerivAt f D x := by
    exact ((hasFDerivAt_id x).const_smul t).const_add v
  have hdet : |D.toLinearMap.det| = t^3 := by
    change |LinearMap.det (t • (LinearMap.id : UpperEuclid →ₗ[ℝ] UpperEuclid))| = _
    rw [LinearMap.det_smul,finrank_euclideanSpace_fin,LinearMap.det_id,mul_one,
      abs_of_nonneg (pow_nonneg ht.le _)]
  unfold euclidUpperVolume
  refine map_weighted_restrict_eq euclidUpperSet euclidUpperSet_measurable _ hf hmap hsurj
    hinj.injOn (fun x _ => hD x) (fun x hx => ?_)
  rw [hdet,euclidUpperDensity,euclidUpperDensity,hheight,
    ← ENNReal.ofReal_mul (pow_nonneg ht.le _)]
  congr 1
  have hx₀ : 0 < x 0 := hx
  rw [mul_inv_rev,mul_pow]
  field_simp [ht.ne',hx₀.ne']

noncomputable def euclidUpperReflect : UpperEuclid ≃ₗᵢ[ℝ] UpperEuclid :=
  LinearIsometryEquiv.piLpCongrRight 2 (fun i : Fin 3 =>
    if i = 1 then (LinearIsometryEquiv.neg ℝ : ℝ ≃ₗᵢ[ℝ] ℝ)
    else LinearIsometryEquiv.refl ℝ ℝ)

theorem euclidUpperReflect_apply (x : UpperEuclid) (i : Fin 3) :
    euclidUpperReflect x i = if i = 1 then -(x i) else x i := by
  unfold euclidUpperReflect
  rw [LinearIsometryEquiv.piLpCongrRight_apply]
  by_cases h : i = 1 <;> simp [h]

private theorem euclidUpperReflect_involutive : Function.Involutive euclidUpperReflect := by
  intro x
  ext i
  by_cases h : i = 1 <;> simp [euclidUpperReflect_apply,h]

theorem euclidUpperVolume_reflect :
    Measure.map euclidUpperReflect euclidUpperVolume = euclidUpperVolume := by
  let L : UpperEuclid →L[ℝ] UpperEuclid := euclidUpperReflect
  have hL0 (x : UpperEuclid) : euclidUpperReflect x 0 = x 0 := by
    simp [euclidUpperReflect_apply]
  have hmap : MapsTo euclidUpperReflect euclidUpperSet euclidUpperSet :=
    fun x hx => show 0 < euclidUpperReflect x 0 by rwa [hL0]
  unfold euclidUpperVolume
  refine map_weighted_restrict_eq euclidUpperSet euclidUpperSet_measurable _ L.continuous.measurable
    hmap (fun x hx => ⟨euclidUpperReflect x,hmap hx,euclidUpperReflect_involutive x⟩)
    euclidUpperReflect_involutive.injective.injOn (fun x _ => L.hasFDerivAt) (fun x _ => ?_)
  rw [det_abs_involutive L.toLinearMap euclidUpperReflect_involutive,ENNReal.ofReal_one,one_mul]
  unfold euclidUpperDensity
  rw [hL0]

theorem euclidUpperVolume_weyl :
    Measure.map (euclidUpperReflect ∘ euclidUpperInversion) euclidUpperVolume = euclidUpperVolume := by
  have hL : Measurable euclidUpperReflect :=
    euclidUpperReflect.continuous.measurable
  rw [← Measure.map_map hL euclidUpperInversion_measurable,
    euclidUpperVolume_inversion,euclidUpperVolume_reflect]

noncomputable def upperBaseAction (g : LorentzSpin) (p : UpperPoint) : UpperPoint :=
  upperPoint (g * upperFrame p.1 p.2)

noncomputable def upperFiberAction (g : LorentzSpin) (p : UpperPoint) : SpinRotation :=
  upperFiber (g * upperFrame p.1 p.2)

theorem upperBaseAction_measurable (g : LorentzSpin) : Measurable (upperBaseAction g) := by
  unfold upperBaseAction
  exact upperPoint_measurable.comp (upperFrame_measurable.const_mul g)

private theorem upperFiberAction_measurable (g : LorentzSpin) : Measurable (upperFiberAction g) := by
  have hf : Measurable upperFiber := measurable_snd.comp upperDecomp.measurable
  unfold upperFiberAction
  exact hf.comp (upperFrame_measurable.const_mul g)

theorem upperDecomp_left (g : LorentzSpin) (p : UpperPoint × SpinRotation) :
    upperDecomp (g * upperDecomp.symm p) =
      (upperBaseAction g p.1, upperFiberAction g p.1 * p.2) := by
  obtain ⟨⟨z,t⟩,k⟩ := p
  let h := g * upperFrame z t
  have hh := upperFrame_upperFiber h
  have he : g * upperDecomp.symm ((z,t),k) =
      upperFrame (upperHorizontal h) (upperHeight h) *
        includeSpinRotation (upperFiber h * k) := by
    change g * (upperFrame z t * includeSpinRotation k) = _
    rw [← _root_.mul_assoc]
    change h * includeSpinRotation k = _
    rw [map_mul,← _root_.mul_assoc, hh]
  rw [he]
  apply Prod.ext
  · exact upperPoint_frame_mul_rotation _ _ _
  · exact upperFiber_frame_mul_rotation _ _ _

theorem upperBaseAction_frame (z : ℂ) (t : UpperHeight) (p : UpperPoint) :
    upperBaseAction (upperFrame z t) p =
      (z+(t.val : ℂ)*p.1,upperHeightMul t p.2) := by
  unfold upperBaseAction
  rw [upperFrame_mul]
  have hp := upperPoint_frame_mul_rotation (z+(t.val : ℂ)*p.1) (upperHeightMul t p.2) 1
  simpa using hp

theorem upperBaseAction_weyl (p : UpperPoint) :
    upperBaseAction (includeSpinRotation upperWeyl) p = upperWeylPoint p := by
  unfold upperBaseAction
  rw [upperPoint_weyl_left]
  have hp := upperPoint_frame_mul_rotation p.1 p.2 1
  have he : upperPoint (upperFrame p.1 p.2) = p := by simpa using hp
  rw [he]

theorem upperBaseAction_mul (g h : LorentzSpin) (p : UpperPoint) :
    upperBaseAction (g*h) p = upperBaseAction g (upperBaseAction h p) := by
  let q := h * upperFrame p.1 p.2
  obtain ⟨k,hk⟩ := upperFrame_factor q
  change upperPoint ((g*h)*upperFrame p.1 p.2) =
    upperPoint (g * upperFrame (upperHorizontal q) (upperHeight q))
  rw [_root_.mul_assoc]
  change upperPoint (g*q) = _
  conv_lhs => rw [hk,← _root_.mul_assoc,upperPoint_mul_rotation]

/-- A base-measure preserving left action lifts to the candidate Lorentz
measure. Mathlib's skew-product theorem integrates the compact fiber
using its own left Haar invariance. -/
theorem upperCandidateGroup_left_of_base (κ : Measure SpinRotation)
    [IsFiniteMeasure κ] [Measure.IsMulLeftInvariant κ] (g : LorentzSpin)
    (hbase : Measure.map (upperBaseAction g) upperCandidateVolume = upperCandidateVolume) :
    Measure.map (g * ·) (upperCandidateGroup κ) = upperCandidateGroup κ := by
  let F : UpperPoint × SpinRotation → UpperPoint × SpinRotation :=
    fun p => (upperBaseAction g p.1,upperFiberAction g p.1 * p.2)
  have hbase' : MeasurePreserving (upperBaseAction g) upperCandidateVolume upperCandidateVolume :=
    ⟨upperBaseAction_measurable g,hbase⟩
  have hfiber : Measurable (Function.uncurry fun p : UpperPoint =>
      (upperFiberAction g p * · : SpinRotation → SpinRotation)) :=
    ((upperFiberAction_measurable g).comp measurable_fst).mul measurable_snd
  have hF : MeasurePreserving F (upperCandidateVolume.prod κ) (upperCandidateVolume.prod κ) :=
    hbase'.skew_product hfiber (ae_of_all _ fun p => map_mul_left_eq_self κ (upperFiberAction g p))
  have hm : Measurable (g * · : LorentzSpin → LorentzSpin) := measurable_const_mul g
  unfold upperCandidateGroup
  rw [Measure.map_map hm upperDecomp.symm.measurable]
  have hEq : (g * · : LorentzSpin → LorentzSpin) ∘ upperDecomp.symm =
      upperDecomp.symm ∘ F := by
    funext p
    exact ((upperDecomp.symm_apply_eq).2 (upperDecomp_left g p).symm).symm
  rw [hEq,← Measure.map_map upperDecomp.symm.measurable hF.measurable,hF.map_eq]

end SpinSummability.GrowingCut
