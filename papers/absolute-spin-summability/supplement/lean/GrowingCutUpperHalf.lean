import GrowingCutCartan

/-! Upper-half-space coordinates of the Lorentz group, extracted from its
positive Hermitian Gram matrix. The compact fiber is the actual SU(2). -/
namespace SpinSummability.GrowingCut

open Matrix Complex MeasureTheory
open scoped Matrix

abbrev UpperHeight := {t : ℝ // 0 < t}
abbrev UpperPoint := ℂ × UpperHeight

noncomputable def upperFrame (z : ℂ) (t : UpperHeight) : LorentzSpin := by
  let s : ℂ := (Real.sqrt t.val : ℂ)
  have hs : s ≠ 0 := by
    dsimp [s]
    exact_mod_cast (Real.sqrt_pos.2 t.prop).ne'
  refine ⟨!![s,z/s;0,s⁻¹], ?_⟩
  rw [Matrix.det_fin_two_of, mul_zero, sub_zero, mul_inv_cancel₀ hs]

noncomputable def leftGram (g : LorentzSpin) : Matrix (Fin 2) (Fin 2) ℂ :=
  g.val * g.valᴴ

private theorem leftGram_lower (g : LorentzSpin) :
    leftGram g 1 1 = ((normSq (g.val 1 0) + normSq (g.val 1 1)) : ℝ) := by
  simp only [leftGram, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply,
    ← starRingEnd_apply, Complex.mul_conj, Complex.ofReal_add]

private theorem leftGram_lower_pos (g : LorentzSpin) : 0 < (leftGram g 1 1).re := by
  rw [leftGram_lower, Complex.ofReal_re]
  apply lt_of_le_of_ne (add_nonneg (normSq_nonneg _) (normSq_nonneg _))
  intro h
  have hz := (add_eq_zero_iff_of_nonneg (normSq_nonneg (g.val 1 0))
    (normSq_nonneg (g.val 1 1))).mp h.symm
  have hc : g.val 1 0 = 0 := normSq_eq_zero.mp hz.1
  have hd : g.val 1 1 = 0 := normSq_eq_zero.mp hz.2
  have hg : g.val.det = 1 := g.prop
  rw [Matrix.det_fin_two, hc,hd,mul_zero,mul_zero,sub_zero] at hg
  exact zero_ne_one hg

private theorem leftGram_lower_real (g : LorentzSpin) :
    ((leftGram g 1 1).re : ℂ) = leftGram g 1 1 := by
  rw [leftGram_lower, Complex.ofReal_re]

private theorem leftGram_upper_real (g : LorentzSpin) :
    ((leftGram g 0 0).re : ℂ) = leftGram g 0 0 := by
  simp only [leftGram, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply,
    ← starRingEnd_apply, Complex.mul_conj, ← Complex.ofReal_add, Complex.ofReal_re]

private theorem leftGram_off (g : LorentzSpin) :
    leftGram g 1 0 = starRingEnd ℂ (leftGram g 0 1) := by
  have h := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℂ => A 1 0)
    (Matrix.isHermitian_mul_conjTranspose_self g.val).eq
  exact h.symm

private theorem leftGram_det (g : LorentzSpin) : (leftGram g).det = 1 := by
  have hg : g.val.det = 1 := g.prop
  simp [leftGram, Matrix.det_mul, Matrix.det_conjTranspose, hg]

noncomputable def upperHeight (g : LorentzSpin) : UpperHeight :=
  ⟨(leftGram g 1 1).re⁻¹, inv_pos.mpr (leftGram_lower_pos g)⟩

noncomputable def upperHorizontal (g : LorentzSpin) : ℂ :=
  leftGram g 0 1 * (upperHeight g).val

noncomputable def upperPoint (g : LorentzSpin) : UpperPoint :=
  (upperHorizontal g, upperHeight g)

/-- Matrix expression for the upper-half-space point in the hyperboloid
represented by a positive Hermitian matrix of determinant one. -/
noncomputable def upperGram (z : ℂ) (t : UpperHeight) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(↑(t.val+normSq z/t.val) : ℂ),z/t.val;
    starRingEnd ℂ z/t.val, (↑t.val : ℂ)⁻¹]

theorem leftGram_upperFrame (z : ℂ) (t : UpperHeight) :
    leftGram (upperFrame z t) = upperGram z t := by
  let s : ℝ := Real.sqrt t.val
  have hs : 0 < s := Real.sqrt_pos.2 t.prop
  have ht : t.val ≠ 0 := t.prop.ne'
  have hsc : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  have htC : (t.val : ℂ) ≠ 0 := by exact_mod_cast ht
  have hsq : s*s = t.val := Real.mul_self_sqrt t.prop.le
  have hsqC : (s : ℂ)*(s : ℂ) = t.val := by exact_mod_cast hsq
  have hconj : starRingEnd ℂ (z/s) = (starRingEnd ℂ z)/s := by
    simp only [div_eq_mul_inv,map_mul,map_inv₀,Complex.conj_ofReal]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [leftGram, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply,
      ← starRingEnd_apply]
  · change (s : ℂ) * starRingEnd ℂ (s : ℂ) + (z/s) * starRingEnd ℂ (z/s) = _
    change _ = (↑(t.val+normSq z/t.val) : ℂ)
    rw [hconj, Complex.conj_ofReal, hsqC, div_mul_div_comm, hsqC, Complex.mul_conj]
    push_cast
    rfl
  · change (s : ℂ) * starRingEnd ℂ 0 + (z/s) * starRingEnd ℂ ((s : ℂ)⁻¹) = z/t.val
    rw [map_zero, mul_zero, zero_add, map_inv₀, Complex.conj_ofReal, div_eq_mul_inv,
      _root_.mul_assoc, ← _root_.mul_inv_rev, hsqC, ← div_eq_mul_inv]
  · change 0 * starRingEnd ℂ (s : ℂ) + (s : ℂ)⁻¹ * starRingEnd ℂ (z/s) =
      starRingEnd ℂ z/t.val
    rw [zero_mul, zero_add, hconj, mul_comm, inv_eq_one_div,
      div_mul_div_comm, mul_one, hsqC]
  · change 0 * starRingEnd ℂ 0 + (s : ℂ)⁻¹ * starRingEnd ℂ ((s : ℂ)⁻¹) = (t.val : ℂ)⁻¹
    rw [zero_mul, zero_add, map_inv₀, Complex.conj_ofReal, ← _root_.mul_inv_rev, hsqC]

theorem leftGram_eq_upperGram (g : LorentzSpin) :
    leftGram g = upperGram (upperHorizontal g) (upperHeight g) := by
  let G := leftGram g
  let d := (G 1 1).re
  let b := G 0 1
  have hd : 0 < d := leftGram_lower_pos g
  have hdc : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  have hb : G 1 0 = starRingEnd ℂ b := leftGram_off g
  have hD : G 1 1 = (d : ℂ) := (leftGram_lower_real g).symm
  have hdet : G 0 0 * (d : ℂ) - b * starRingEnd ℂ b = 1 := by
    have h : G.det = 1 := leftGram_det g
    rw [Matrix.det_fin_two,hb,hD] at h
    exact h
  have htop : G 0 0 = (↑((1+normSq b)/d) : ℂ) := by
    push_cast
    apply (eq_div_iff hdc).mpr
    rw [← Complex.mul_conj]
    linear_combination hdet
  have ht : (upperHeight g).val = d⁻¹ := rfl
  have hz : upperHorizontal g = b * (↑d : ℂ)⁻¹ := by
    unfold upperHorizontal
    rw [ht,Complex.ofReal_inv]
  ext i j
  fin_cases i <;> fin_cases j
  · change G 0 0 = (↑((upperHeight g).val+normSq (upperHorizontal g)/(upperHeight g).val) : ℂ)
    rw [ht,hz,htop, normSq_mul, map_inv₀, Complex.normSq_ofReal]
    congr 1
    field_simp
  · change b = upperHorizontal g / ((upperHeight g).val : ℂ)
    rw [ht,hz,Complex.ofReal_inv,mul_div_cancel_right₀ b (inv_ne_zero hdc)]
  · change G 1 0 = starRingEnd ℂ (upperHorizontal g) / ((upperHeight g).val : ℂ)
    rw [ht,hz,Complex.ofReal_inv,hb,map_mul,map_inv₀,Complex.conj_ofReal,
      mul_div_cancel_right₀ _ (inv_ne_zero hdc)]
  · change G 1 1 = ((upperHeight g).val : ℂ)⁻¹
    rw [ht,Complex.ofReal_inv,inv_inv,hD]

private theorem leftGram_mul_rotation (g : LorentzSpin) (k : SpinRotation) :
    leftGram (g * includeSpinRotation k) = leftGram g := by
  have hk : k.val*k.valᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp k.prop.1
  change (g.val*k.val)*(g.val*k.val)ᴴ = _
  rw [Matrix.conjTranspose_mul]
  calc
    _ = g.val*(k.val*k.valᴴ)*g.valᴴ := by noncomm_ring
    _ = _ := by rw [hk,mul_one]; rfl

/-- Algebraic existence of Iwasawa coordinates, with the upper factor
determined by the Gram matrix and the remaining factor in SU(2). -/
theorem upperFrame_factor (g : LorentzSpin) :
    ∃ k : SpinRotation, g = upperFrame (upperHorizontal g) (upperHeight g) * includeSpinRotation k := by
  let B := upperFrame (upperHorizontal g) (upperHeight g)
  let k := B⁻¹*g
  have hB : leftGram B = leftGram g :=
    (leftGram_upperFrame _ _).trans (leftGram_eq_upperGram g).symm
  have hleft : (B⁻¹ : LorentzSpin).val*B.val = 1 := by
    exact congrArg Subtype.val (inv_mul_cancel B)
  have hk : k.val*k.valᴴ = 1 := by
    change ((B⁻¹ : LorentzSpin).val*g.val)*((B⁻¹ : LorentzSpin).val*g.val)ᴴ = _
    rw [Matrix.conjTranspose_mul]
    calc
      _ = (B⁻¹ : LorentzSpin).val * leftGram g * (B⁻¹ : LorentzSpin).valᴴ := by
        unfold leftGram
        noncomm_ring
      _ = 1 := by
        rw [← hB]
        unfold leftGram
        rw [← Matrix.mul_assoc, hleft, one_mul, ← Matrix.conjTranspose_mul, hleft, Matrix.conjTranspose_one]
  let K : SpinRotation := ⟨k.val,Matrix.mem_specialUnitaryGroup_iff.mpr
    ⟨Matrix.mem_unitaryGroup_iff.mpr hk,k.prop⟩⟩
  refine ⟨K, ?_⟩
  change g = B*(B⁻¹*g)
  rw [← _root_.mul_assoc, mul_inv_cancel,one_mul]

private theorem upperPoint_frame (z : ℂ) (t : UpperHeight) :
    upperPoint (upperFrame z t) = (z,t) := by
  have h₁ : (leftGram (upperFrame z t) 1 1).re = t.val⁻¹ := by
    rw [leftGram_upperFrame]
    change (((t.val : ℂ)⁻¹).re) = _
    rw [← Complex.ofReal_inv, Complex.ofReal_re]
  have ht : upperHeight (upperFrame z t) = t := by
    apply Subtype.ext
    change (leftGram (upperFrame z t) 1 1).re⁻¹ = t.val
    rw [h₁,inv_inv]
  unfold upperPoint
  rw [ht]
  congr 1
  unfold upperHorizontal
  rw [ht,leftGram_upperFrame]
  change z/(t.val : ℂ)*t.val = z
  exact div_mul_cancel₀ _ (by exact_mod_cast t.prop.ne')

theorem upperPoint_mul_rotation (g : LorentzSpin) (k : SpinRotation) :
    upperPoint (g * includeSpinRotation k) = upperPoint g := by
  apply Prod.ext
  · unfold upperPoint upperHorizontal
    change leftGram (g * includeSpinRotation k) 0 1 *
      (↑((leftGram (g * includeSpinRotation k) 1 1).re⁻¹) : ℂ) =
      leftGram g 0 1 * (↑((leftGram g 1 1).re⁻¹) : ℂ)
    rw [leftGram_mul_rotation]
  · apply Subtype.ext
    unfold upperPoint upperHeight
    change (leftGram (g * includeSpinRotation k) 1 1).re⁻¹ = (leftGram g 1 1).re⁻¹
    rw [leftGram_mul_rotation]

theorem upperPoint_frame_mul_rotation (z : ℂ) (t : UpperHeight) (k : SpinRotation) :
    upperPoint (upperFrame z t * includeSpinRotation k) = (z,t) := by
  rw [upperPoint_mul_rotation,upperPoint_frame]

/-- The physical rapidity in the upper-half-space coordinates. -/
theorem lorentzRapidity_upper (g : LorentzSpin) :
    lorentzRapidity g =
      Real.arcosh (((upperHeight g).val^2 + normSq (upperHorizontal g) + 1) /
        (2*(upperHeight g).val)) := by
  unfold lorentzRapidity
  rw [Matrix.trace_mul_comm, ← leftGram, leftGram_eq_upperGram]
  congr 1
  simp only [upperGram, Matrix.trace, Matrix.diag, Fin.sum_univ_two]
  change ((↑((upperHeight g).val+normSq (upperHorizontal g)/(upperHeight g).val) : ℂ) +
      (↑(upperHeight g).val : ℂ)⁻¹).re / 2 = _
  rw [Complex.add_re, ← Complex.ofReal_inv, Complex.ofReal_re, Complex.ofReal_re]
  field_simp [(upperHeight g).prop.ne']

noncomputable def upperFiber (g : LorentzSpin) : SpinRotation := by
  let B := upperFrame (upperHorizontal g) (upperHeight g)
  refine ⟨(B⁻¹*g).val, ?_⟩
  obtain ⟨k,hk⟩ := upperFrame_factor g
  have he : B⁻¹*g = includeSpinRotation k := by
    rw [hk]
    change B⁻¹*(B * includeSpinRotation k) = _
    rw [← _root_.mul_assoc,inv_mul_cancel,one_mul]
  rw [he]
  exact k.prop

private theorem includeSpinRotation_injective : Function.Injective includeSpinRotation :=
  fun _ _ h => Subtype.ext (congrArg (fun g : LorentzSpin => g.val) h)

theorem upperFrame_upperFiber (g : LorentzSpin) :
    upperFrame (upperHorizontal g) (upperHeight g) * includeSpinRotation (upperFiber g) = g := by
  change upperFrame (upperHorizontal g) (upperHeight g) *
    ((upperFrame (upperHorizontal g) (upperHeight g))⁻¹*g) = g
  rw [← _root_.mul_assoc,mul_inv_cancel,one_mul]

theorem upperFiber_frame_mul_rotation (z : ℂ) (t : UpperHeight) (k : SpinRotation) :
    upperFiber (upperFrame z t * includeSpinRotation k) = k := by
  let g := upperFrame z t * includeSpinRotation k
  have he : upperPoint g = (z,t) := upperPoint_frame_mul_rotation z t k
  have hz : upperHorizontal g = z := congrArg Prod.fst he
  have ht : upperHeight g = t := congrArg Prod.snd he
  have hf := upperFrame_upperFiber g
  rw [hz,ht] at hf
  exact includeSpinRotation_injective (mul_left_cancel hf)

theorem upperFrame_measurable : Measurable (fun p : UpperPoint => upperFrame p.1 p.2) := by
  refine Measurable.subtype_mk ?_
  refine measurable_pi_lambda _ fun i => measurable_pi_lambda _ fun j => ?_
  have ht : Measurable (fun p : UpperPoint => p.2.val) := measurable_subtype_coe.comp measurable_snd
  have hs : Measurable (fun p : UpperPoint => (↑(Real.sqrt p.2.val) : ℂ)) :=
    Complex.continuous_ofReal.measurable.comp (Real.continuous_sqrt.measurable.comp ht)
  fin_cases i <;> fin_cases j
  · exact hs
  · exact measurable_fst.div hs
  · exact measurable_const
  · exact hs.inv

theorem leftGram_entry_measurable (i j : Fin 2) : Measurable (fun g : LorentzSpin => leftGram g i j) := by
  simp only [leftGram, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply]
  exact ((lorentzSpin_entry_measurable i 0).mul
    (Complex.continuous_conj.measurable.comp (lorentzSpin_entry_measurable j 0))).add
    ((lorentzSpin_entry_measurable i 1).mul
    (Complex.continuous_conj.measurable.comp (lorentzSpin_entry_measurable j 1)))

theorem upperHeight_measurable : Measurable upperHeight := by
  unfold upperHeight
  exact ((Complex.continuous_re.measurable.comp (leftGram_entry_measurable 1 1)).inv).subtype_mk

theorem upperHorizontal_measurable : Measurable upperHorizontal := by
  unfold upperHorizontal
  exact (leftGram_entry_measurable 0 1).mul
    (Complex.continuous_ofReal.measurable.comp (measurable_subtype_coe.comp upperHeight_measurable))

theorem upperPoint_measurable : Measurable upperPoint :=
  upperHorizontal_measurable.prodMk upperHeight_measurable

local instance : MeasurableSpace (Matrix (Fin 2) (Fin 2) ℂ) :=
  inferInstanceAs (MeasurableSpace (Fin 2 → Fin 2 → ℂ))

private theorem upperFiber_measurable : Measurable upperFiber := by
  have hb : Measurable (fun g => upperFrame (upperHorizontal g) (upperHeight g)) :=
    upperFrame_measurable.comp upperPoint_measurable
  have hv : Measurable (fun g : LorentzSpin => g.val) := measurable_subtype_coe
  unfold upperFiber
  exact (hv.comp (hb.inv.mul measurable_id)).subtype_mk

private theorem includeSpinRotation_measurable : Measurable includeSpinRotation := by
  have hv : Measurable (fun k : SpinRotation => k.val) := measurable_subtype_coe
  exact hv.subtype_mk

/-- The whole Lorentz group, including the compact fiber, is measurably
equivalent to upper-half-space coordinates and a spin rotation. This
does not identify the measures on those coordinates. -/
noncomputable def upperDecomp : LorentzSpin ≃ᵐ UpperPoint × SpinRotation where
  toFun g := (upperPoint g, upperFiber g)
  invFun p := upperFrame p.1.1 p.1.2 * includeSpinRotation p.2
  left_inv := upperFrame_upperFiber
  right_inv p := by
    apply Prod.ext
    · exact upperPoint_frame_mul_rotation p.1.1 p.1.2 p.2
    · exact upperFiber_frame_mul_rotation p.1.1 p.1.2 p.2
  measurable_toFun := upperPoint_measurable.prodMk upperFiber_measurable
  measurable_invFun := (upperFrame_measurable.comp measurable_fst).mul
    (includeSpinRotation_measurable.comp measurable_snd)

def upperHeightMul (t s : UpperHeight) : UpperHeight :=
  ⟨t.val*s.val, mul_pos t.prop s.prop⟩

/-- The solvable upper-triangular part acts by horizontal translations
and simultaneous height and horizontal dilations. -/
theorem upperFrame_mul (z w : ℂ) (t s : UpperHeight) :
    upperFrame z t * upperFrame w s =
      upperFrame (z+(t.val : ℂ)*w) (upperHeightMul t s) := by
  let a : ℝ := Real.sqrt t.val
  let b : ℝ := Real.sqrt s.val
  have ha : (a : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 t.prop).ne'
  have hb : (b : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 s.prop).ne'
  have ht : (a : ℂ)*(a : ℂ) = t.val := by
    exact_mod_cast Real.mul_self_sqrt t.prop.le
  have hs : (↑(Real.sqrt (upperHeightMul t s).val) : ℂ) = (a : ℂ)*(b : ℂ) := by
    change (↑(Real.sqrt (t.val*s.val)) : ℂ) = _
    rw [Real.sqrt_mul t.prop.le, Complex.ofReal_mul]
  apply Subtype.ext
  change (!![(a : ℂ), z/a; 0, (a : ℂ)⁻¹] : Matrix (Fin 2) (Fin 2) ℂ) *
      !![(b : ℂ), w/b; 0, (b : ℂ)⁻¹] =
      !![(↑(Real.sqrt (upperHeightMul t s).val) : ℂ),
        (z+(t.val : ℂ)*w)/(↑(Real.sqrt (upperHeightMul t s).val) : ℂ);
        0, (↑(Real.sqrt (upperHeightMul t s).val) : ℂ)⁻¹]
  rw [hs]
  ext i j
  fin_cases i <;> fin_cases j <;> simp only [Matrix.mul_apply,Fin.sum_univ_two]
  · simp
  · change (a : ℂ)*(w/b)+(z/a)*(b : ℂ)⁻¹ =
      (z+(t.val : ℂ)*w)/((a : ℂ)*(b : ℂ))
    rw [← ht]
    field_simp
    exact add_comm _ _
  · simp
  · change (0 : ℂ)*(w/b)+(a : ℂ)⁻¹*(b : ℂ)⁻¹ = ((a : ℂ)*(b : ℂ))⁻¹
    rw [zero_mul,zero_add,_root_.mul_inv_rev,mul_comm]

theorem upperPoint_frame_left (z : ℂ) (t : UpperHeight) (g : LorentzSpin) :
    upperPoint (upperFrame z t * g) =
      (z + (t.val : ℂ)*upperHorizontal g,upperHeightMul t (upperHeight g)) := by
  obtain ⟨k,hk⟩ := upperFrame_factor g
  conv_lhs => rw [hk,← _root_.mul_assoc, upperFrame_mul,upperPoint_frame_mul_rotation]

def upperWeyl : SpinRotation := spinRotationOf 0 1 (by simp)

private theorem upperWeyl_gram (g : LorentzSpin) :
    leftGram (includeSpinRotation upperWeyl * g) =
      !![leftGram g 1 1, -leftGram g 1 0; -leftGram g 0 1,leftGram g 0 0] := by
  let J : Matrix (Fin 2) (Fin 2) ℂ := !![0,1;-1,0]
  have hk : (upperWeyl : SpinRotation).val = J := by simp [upperWeyl,spinRotationOf,J]
  have hJ : Jᴴ = !![0,-1;1,0] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [J,Matrix.conjTranspose_apply]
  change ((upperWeyl : SpinRotation).val*g.val)*((upperWeyl : SpinRotation).val*g.val)ᴴ = _
  rw [hk,Matrix.conjTranspose_mul]
  calc
    _ = J * leftGram g * Jᴴ := by unfold leftGram; noncomm_ring
    _ = _ := by
      rw [hJ]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [J,Matrix.mul_apply,Matrix.vecMul,dotProduct,Fin.sum_univ_two]

noncomputable def upperWeylPoint (p : UpperPoint) : UpperPoint :=
  let d := p.2.val^2 + normSq p.1
  (-starRingEnd ℂ p.1 / (d : ℂ),
    ⟨p.2.val/d, div_pos p.2.prop (add_pos_of_pos_of_nonneg (sq_pos_of_pos p.2.prop)
      (normSq_nonneg _))⟩)

/-- The other generator is upper-half-space inversion followed by a
horizontal reflection. Its density change can be checked in dimension 3. -/
theorem upperPoint_weyl_left (g : LorentzSpin) :
    upperPoint (includeSpinRotation upperWeyl * g) = upperWeylPoint (upperPoint g) := by
  let t := upperHeight g
  let z := upperHorizontal g
  let d := t.val^2 + normSq z
  have hd : 0 < d := add_pos_of_pos_of_nonneg (sq_pos_of_pos t.prop) (normSq_nonneg _)
  have ht : (t.val : ℂ) ≠ 0 := by exact_mod_cast t.prop.ne'
  have hdC : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  have hG := upperWeyl_gram g
  rw [leftGram_eq_upperGram g] at hG
  have h₀ : leftGram (includeSpinRotation upperWeyl * g) 0 1 =
      -(starRingEnd ℂ z / (t.val : ℂ)) :=
    congrArg (fun A : Matrix (Fin 2) (Fin 2) ℂ => A 0 1) hG
  have h₁ : (leftGram (includeSpinRotation upperWeyl * g) 1 1).re =
      t.val + normSq z/t.val := by
    have h := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℂ => (A 1 1).re) hG
    exact h.trans (Complex.ofReal_re _)
  have hheight : (upperHeight (includeSpinRotation upperWeyl * g)).val = t.val/d := by
    change ((leftGram (includeSpinRotation upperWeyl * g) 1 1).re)⁻¹ = _
    rw [h₁,show t.val+normSq z/t.val = d/t.val by unfold d; field_simp, inv_div]
  apply Prod.ext
  · change (leftGram (includeSpinRotation upperWeyl * g) 0 1) *
      ((upperHeight (includeSpinRotation upperWeyl * g)).val : ℂ) =
      -(starRingEnd ℂ z)/(d : ℂ)
    rw [h₀,hheight,Complex.ofReal_div]
    field_simp
  · apply Subtype.ext
    exact hheight

end SpinSummability.GrowingCut
