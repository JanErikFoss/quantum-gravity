import GrowingCutUpperHalf

/-! Concrete generators of the full Lorentz spin group. Horizontal
translations and one Weyl rotation suffice. -/
namespace SpinSummability.GrowingCut

open Matrix
open scoped Matrix

noncomputable def lorentzTranslation (z : ℂ) : LorentzSpin := upperFrame z ⟨1,zero_lt_one⟩

noncomputable def lorentzWeyl : LorentzSpin := includeSpinRotation upperWeyl

private noncomputable def lorentzDiagonal (s : ℂ) (hs : s ≠ 0) : LorentzSpin :=
  ⟨!![s,0;0,s⁻¹],by rw [Matrix.det_fin_two_of,mul_zero,sub_zero,mul_inv_cancel₀ hs]⟩

theorem lorentzTranslation_val (z : ℂ) : (lorentzTranslation z).val = !![1,z;0,1] := by
  unfold lorentzTranslation upperFrame
  simp [Real.sqrt_one]

theorem lorentzWeyl_val : lorentzWeyl.val = !![0,1;-1,0] := by
  simp [lorentzWeyl,includeSpinRotation,upperWeyl,spinRotationOf]

theorem lorentzWeyl_inv_val : lorentzWeyl⁻¹.val = !![0,-1;1,0] := by
  rw [Matrix.SpecialLinearGroup.coe_inv,lorentzWeyl_val,Matrix.adjugate_fin_two_of]
  simp

private theorem lorentzDiagonal_times_weyl (s : ℂ) (hs : s ≠ 0) :
    lorentzDiagonal s hs * lorentzWeyl =
      lorentzTranslation s * lorentzWeyl * lorentzTranslation s⁻¹ *
      lorentzWeyl⁻¹ * lorentzTranslation s := by
  apply Subtype.ext
  change ((!![s,0;0,s⁻¹] : Matrix (Fin 2) (Fin 2) ℂ) * lorentzWeyl.val) =
    (lorentzTranslation s).val * lorentzWeyl.val * (lorentzTranslation s⁻¹).val *
      (lorentzWeyl⁻¹ : LorentzSpin).val * (lorentzTranslation s).val
  rw [lorentzWeyl_val,lorentzWeyl_inv_val,lorentzTranslation_val,lorentzTranslation_val]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply,Fin.sum_univ_two,hs]

/-- On the big cell the lower-left entry determines the diagonal in the
usual two-by-two Bruhat factorization. -/
private theorem lorentz_big_cell (g : LorentzSpin) (hc : g.val 1 0 ≠ 0) :
    g = lorentzTranslation (g.val 0 0 / g.val 1 0) * lorentzWeyl *
      lorentzDiagonal (-g.val 1 0) (neg_ne_zero.mpr hc) *
      lorentzTranslation (g.val 1 1 / g.val 1 0) := by
  let a := g.val 0 0
  let b := g.val 0 1
  let c := g.val 1 0
  let d := g.val 1 1
  have hdet : a*d-b*c = 1 := by
    have h : g.val.det = 1 := g.prop
    rw [Matrix.det_fin_two] at h
    exact h
  apply Subtype.ext
  change g.val = (lorentzTranslation (a/c)).val * lorentzWeyl.val *
    !![-c,0;0,(-c)⁻¹] * (lorentzTranslation (d/c)).val
  rw [lorentzTranslation_val,lorentzWeyl_val,lorentzTranslation_val]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply,Fin.sum_univ_two,← mul_div_assoc]
  · exact (div_mul_cancel₀ a hc).symm
  · change b = (a/c*c)*d/c+-c⁻¹
    rw [div_mul_cancel₀ a hc, ← sub_eq_add_neg, ← one_div, ← sub_div]
    exact (eq_div_iff hc).mpr (by linear_combination -hdet)
  · rfl
  · change d = c*d/c
    rw [mul_comm c d]
    exact (mul_div_cancel_right₀ d hc).symm

private theorem lorentz_small_cell (g : LorentzSpin) (hc : g.val 1 0 = 0) :
    ∃ (s : ℂ) (hs : s ≠ 0) (z : ℂ), g = lorentzTranslation z * lorentzDiagonal s hs := by
  let a := g.val 0 0
  let b := g.val 0 1
  let d := g.val 1 1
  have hdet : a*d = 1 := by
    have h : g.val.det = 1 := g.prop
    rw [Matrix.det_fin_two,hc,mul_zero,sub_zero] at h
    exact h
  have ha : a ≠ 0 := by
    intro h
    rw [h,zero_mul] at hdet
    exact zero_ne_one hdet
  have hd : d = a⁻¹ := (inv_eq_of_mul_eq_one_right hdet).symm
  refine ⟨a,ha,b*a,?_⟩
  apply Subtype.ext
  change g.val = (lorentzTranslation (b*a)).val * !![a,0;0,a⁻¹]
  rw [lorentzTranslation_val]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Fin.sum_univ_two]
  · rfl
  · change b = (b*a)*a⁻¹
    rw [_root_.mul_assoc,mul_inv_cancel₀ ha,mul_one]
  · exact hc
  · exact hd

/-- Any subgroup containing horizontal translations and the Weyl element
contains every determinant-one complex matrix. -/
theorem lorentz_mem_of_translations_weyl (H : Subgroup LorentzSpin)
    (hN : ∀ z : ℂ, lorentzTranslation z ∈ H) (hJ : lorentzWeyl ∈ H) (g : LorentzSpin) :
    g ∈ H := by
  have hD (s : ℂ) (hs : s ≠ 0) : lorentzDiagonal s hs ∈ H := by
    have hDJ : lorentzDiagonal s hs * lorentzWeyl ∈ H := by
      rw [lorentzDiagonal_times_weyl]
      exact H.mul_mem
        (H.mul_mem (H.mul_mem (H.mul_mem (hN s) hJ) (hN s⁻¹)) (H.inv_mem hJ)) (hN s)
    have h := H.mul_mem hDJ (H.inv_mem hJ)
    rwa [_root_.mul_assoc,mul_inv_cancel,mul_one] at h
  by_cases hc : g.val 1 0 = 0
  · obtain ⟨s,hs,z,hg⟩ := lorentz_small_cell g hc
    rw [hg]
    exact H.mul_mem (hN z) (hD s hs)
  · rw [lorentz_big_cell g hc]
    exact H.mul_mem (H.mul_mem (H.mul_mem (hN _) hJ) (hD _ _)) (hN _)

end SpinSummability.GrowingCut
