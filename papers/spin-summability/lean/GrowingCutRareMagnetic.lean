import GrowingCutMagneticConcentration

/-! A mean-sensitive Chernoff estimate for the same physical magnetic band.
Unlike the all-directions Hoeffding bound, the scale counts rare excitations. -/
namespace SpinSummability.GrowingCut
open Set
open scoped Matrix RealInnerProductSpace

private theorem exp_sub_one_sub_le_sq (x : ℝ) (hx : |x| ≤ 1) :
    Real.exp x - 1 - x ≤ x^2 := by
  have h := Complex.norm_exp_sub_one_sub_id_le (x := (x : ℂ)) (by
    simpa only [Complex.norm_real, Real.norm_eq_abs] using hx)
  rw [← Complex.ofReal_exp, ← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_sub,
    Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs] at h
  exact (le_abs_self _).trans h

private theorem centeredCoin_mgf_rare_one (p x : ℝ) (hp : 0 ≤ p) (hx : |x| ≤ 1) :
    p * Real.exp (x*(1-p)) + (1-p) * Real.exp (-x*p) ≤ Real.exp (p*x^2) := by
  have he : p * Real.exp x + (1-p) ≤ Real.exp (p*(Real.exp x-1)) := by
    have hh := Real.add_one_le_exp (p*(Real.exp x-1))
    linarith
  calc
    _ = Real.exp (-x*p) * (p * Real.exp x + (1-p)) := by
      rw [show x*(1-p) = (-x*p)+x by ring, Real.exp_add]
      ring
    _ ≤ Real.exp (-x*p) * Real.exp (p*(Real.exp x-1)) :=
      mul_le_mul_of_nonneg_left he (Real.exp_pos _).le
    _ = Real.exp (p*(Real.exp x-1-x)) := by rw [← Real.exp_add]; congr 1; ring
    _ ≤ _ := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (exp_sub_one_sub_le_sq x hx) hp)

theorem centeredMagneticCoin_mgf_rare (p t : ℝ) (hp : p ∈ Icc (0 : ℝ) 1)
    (ht : |t| ≤ 1/2) :
    p * Real.exp (t*(2*(1-p))) + (1-p) * Real.exp (t*(-2*p)) ≤
      Real.exp (4*(min p (1-p))*t^2) := by
  have ht' : |2*t| ≤ 1 := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith
  by_cases h : p ≤ 1-p
  · rw [min_eq_left h]
    convert centeredCoin_mgf_rare_one p (2*t) hp.1 ht' using 1 <;> ring_nf
  · rw [min_eq_right (le_of_not_ge h)]
    have ht'' : |-(2*t)| ≤ 1 := by simpa using ht'
    have he := centeredCoin_mgf_rare_one (1-p) (-(2*t)) (sub_nonneg.mpr hp.2) ht''
    convert he using 1 <;> ring_nf

section Tensor
variable {ι : Type*} [Fintype ι] [DecidableEq ι] (n : ι → ℕ)

noncomputable def rareMagneticMean (s : Finset ι) (p : ι → ℝ) : ℝ :=
  ∑ i ∈ s, (n i : ℝ) * min (p i) (1-p i)

theorem partialMagnetic_mgf_rare (s : Finset ι) (p : ι → ℝ) (t : ℝ)
    (hp : ∀ i, p i ∈ Icc (0 : ℝ) 1) (ht : |t| ≤ 1/2) :
    (∑ a : CoherentMagneticTuple n, tensorPoleMass n p a *
      Real.exp (t*(partialMagneticValue n s a - partialMagneticMean n s p))) ≤
      Real.exp (4 * rareMagneticMean n s p * t^2) := by
  convert partialMagnetic_mgf_of_coins n s p (fun i => 4*min (p i) (1-p i)*t^2) t hp
    (fun i => centeredMagneticCoin_mgf_rare (p i) t (hp i) ht) using 1
  unfold rareMagneticMean
  rw [Finset.mul_sum, Finset.sum_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- One signed tilt suffices to bound the entire band. The tilt is
chosen by the sign of the mean, and is allowed to use a smaller scale
than the total number of trials. -/
theorem partialMagneticBand_rare_le (s : Finset ι) (p : ι → ℝ) (B t : ℝ)
    (hp : ∀ i, p i ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) (1/2)) :
    (∑ a ∈ Finset.univ.filter (fun a : CoherentMagneticTuple n =>
      |partialMagneticValue n s a| ≤ B), tensorPoleMass n p a) ≤
        Real.exp (4 * rareMagneticMean n s p * t^2 -
          t * (|partialMagneticMean n s p| - B)) := by
  let m := partialMagneticMean n s p
  let u := if 0 ≤ m then -t else t
  let W := Finset.univ.filter (fun a : CoherentMagneticTuple n => |partialMagneticValue n s a| ≤ B)
  let E (a : CoherentMagneticTuple n) := Real.exp (u*(partialMagneticValue n s a-m))
  let C := Real.exp (-t*(|m|-B))
  have hu : |u| ≤ 1/2 := by
    by_cases h : 0 ≤ m <;> simpa only [u, h, if_true, if_false, abs_neg, abs_of_nonneg ht.1] using ht.2
  have hu₂ : u^2 = t^2 := by by_cases h : 0 ≤ m <;> simp [u, h]
  have hterm (a : CoherentMagneticTuple n) (ha : a ∈ W) : tensorPoleMass n p a ≤
      C * (tensorPoleMass n p a * E a) := by
    have hB := abs_le.mp (Finset.mem_filter.mp ha).2
    have he : t*(|m|-B) ≤ u*(partialMagneticValue n s a-m) := by
      by_cases hm : 0 ≤ m
      · simp only [u, if_pos hm, abs_of_nonneg hm]
        nlinarith [mul_le_mul_of_nonneg_left hB.2 ht.1]
      · simp only [u, if_neg hm, abs_of_neg (lt_of_not_ge hm)]
        nlinarith [mul_le_mul_of_nonneg_left hB.1 ht.1]
    have hCE : 1 ≤ C * E a := by
      unfold C E
      rw [← Real.exp_add, ← Real.exp_zero]
      exact Real.exp_le_exp.mpr (by linarith)
    calc
      _ ≤ (C * E a) * tensorPoleMass n p a := le_mul_of_one_le_left (tensorPoleMass_nonneg n p hp a) hCE
      _ = _ := by ring
  change (∑ a ∈ W, tensorPoleMass n p a) ≤ _
  calc
    _ ≤ ∑ a ∈ W, C * (tensorPoleMass n p a * E a) := Finset.sum_le_sum hterm
    _ ≤ C * ∑ a, tensorPoleMass n p a * E a := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.subset_univ W) (fun i _ _ => mul_nonneg (tensorPoleMass_nonneg n p hp i)
          (Real.exp_pos _).le)) (Real.exp_pos _).le
    _ ≤ C * Real.exp (4 * rareMagneticMean n s p * u^2) :=
      mul_le_mul_of_nonneg_left (partialMagnetic_mgf_rare n s p u hp hu) (Real.exp_pos _).le
    _ = _ := by
      unfold C
      rw [← Real.exp_add, hu₂]
      congr 1
      ring

/-- The signed-tilt bound applies to the actual invariant projector
in any compactly rotated axis. -/
theorem physicalInvariantProjector_rare_le (s : Finset ι) (z : ι → Spinor)
    (hz : ∀ i, spinorSize (z i) = 1) (g : SpinRotation) (t : ℝ)
    (ht : t ∈ Icc (0 : ℝ) (1/2)) :
    let p (i : ι) := ‖(spinRotate g (z i)).1‖^2
    let B := ∑ i ∈ Finset.univ \ s, (n i : ℝ)
    (magneticTensorNorm n (physicalInvariantProjector n *ᵥ
      tensorLegKet n (fun i => magneticKet (n i) (z i))))^2 ≤
        Real.exp (4 * rareMagneticMean n s p * t^2 -
          t * (|partialMagneticMean n s p| - B)) := by
  intro p B
  refine (physicalInvariantProjector_coherent_binomial_band n z hz g s).trans ?_
  exact partialMagneticBand_rare_le n s p B t
    (fun i => spinor_pole_mem _ ((spinRotate_size _ _).trans (hz i))) ht

/-- A quantitative rejection threshold with no division by the
mean, valid even if there are no rare excitations. -/
theorem physicalInvariantProjector_rare_exp_le (s : Finset ι) (z : ι → Spinor)
    (hz : ∀ i, spinorSize (z i) = 1) (g : SpinRotation) {M L : ℝ} (hM : 0 ≤ M) (hL : 0 < L)
    (hmean : rareMagneticMean n s (fun i => ‖(spinRotate g (z i)).1‖^2) ≤ M)
    (hgap : 4*(Real.sqrt (M*L) + L) ≤
      |partialMagneticMean n s (fun i => ‖(spinRotate g (z i)).1‖^2)| -
        ∑ i ∈ Finset.univ \ s, (n i : ℝ)) :
    (magneticTensorNorm n (physicalInvariantProjector n *ᵥ
      tensorLegKet n (fun i => magneticKet (n i) (z i))))^2 ≤ Real.exp (-L) := by
  let R := Real.sqrt (M*L)
  let Q := R+L
  have hR : 0 ≤ R := Real.sqrt_nonneg _
  have hR₂ : R^2 = M*L := Real.sq_sqrt (mul_nonneg hM hL.le)
  have hQ : 0 < Q := add_pos_of_nonneg_of_pos hR hL
  let t := L/(2*Q)
  have ht : 0 ≤ t := div_nonneg hL.le (by positivity)
  have hhalf : t ≤ 1/2 := by
    apply (div_le_iff₀ (by positivity : 0 < 2*Q)).2
    change L ≤ 1/2 * (2*(R+L))
    linarith
  have hvar : 4*M*t^2 ≤ L := by
    have hRQ : R^2 ≤ Q^2 := pow_le_pow_left₀ hR (by dsimp [Q]; linarith) 2
    have hm := mul_le_mul_of_nonneg_left hRQ hL.le
    rw [hR₂] at hm
    have hqt : 4*M*t^2 = (L*(M*L))/Q^2 := by
      dsimp [t]
      field_simp
      ring
    rw [hqt]
    exact (div_le_iff₀ (by positivity : 0 < Q^2)).2 hm
  have htQ : t*(4*Q) = 2*L := by dsimp only [t]; field_simp; ring
  refine (physicalInvariantProjector_rare_le n s z hz g t ⟨ht,hhalf⟩).trans ?_
  apply Real.exp_le_exp.mpr
  have hp := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmean (by norm_num : 0 ≤ (4:ℝ)))
    (sq_nonneg t)
  have hg := mul_le_mul_of_nonneg_left hgap ht
  change t*(4*Q) ≤ _ at hg
  rw [htQ] at hg
  linarith

end Tensor

/-- Given the first-axis closure ball, the invariant projector
suppresses rays outside a spectator-dependent deficit band. -/
theorem physicalInvariantProjector_deficit_rejection (n : Fin 4 → ℕ) (z : Fin 4 → Spinor)
    (hz : ∀ i, spinorSize (z i) = 1) {τ L : ℝ}
    (ha : 0 < n 0) (hL : 0 < L) (hτ : τ ≤ (n 0 : ℝ)/2)
    (hclose : ‖(n 0 : ℝ) • spinorBloch (z 0) +
      ((n 1 : ℝ) • spinorBloch (z 1) + (n 2 : ℝ) • spinorBloch (z 2))‖ ≤ τ)
    (hgap : let a := (n 0 : ℝ)
      let c := (n 2 : ℝ)
      let r := ‖(n 1 : ℝ) • spinorBloch (z 1) + c • spinorBloch (z 2)‖
      (n 3 : ℝ) + τ^2/a + 4*(Real.sqrt ((c + τ^2/(2*a))*L) + L) ≤ |a-r|) :
    (magneticTensorNorm n (physicalInvariantProjector n *ᵥ
      tensorLegKet n (fun i => magneticKet (n i) (z i))))^2 ≤ Real.exp (-L) := by
  let a := (n 0 : ℝ)
  let b := (n 1 : ℝ)
  let c := (n 2 : ℝ)
  let u (i : Fin 4) := spinorBloch (z i)
  let v := b • u 1 + c • u 2
  let r := ‖v‖
  have ha' : 0 < a := by change (0 : ℝ) < (n 0 : ℝ); exact_mod_cast ha
  have hb : 0 ≤ b := Nat.cast_nonneg _
  have hc : 0 ≤ c := Nat.cast_nonneg _
  have hu (i : Fin 4) : ‖u i‖ = 1 := spinorBloch_norm_of_unit _ (hz i)
  have hrad : ‖a • u 0‖ = a := by
    rw [norm_smul, hu, mul_one, Real.norm_eq_abs, abs_of_pos ha']
  have hr : a/2 ≤ r := by
    have he := norm_sub_le (a • u 0 + v) v
    rw [add_sub_cancel_right, hrad] at he
    exact (by change a/2 ≤ ‖v‖; change ‖a • u 0 + v‖ ≤ τ at hclose; linarith)
  have hr' : 0 < r := by linarith
  have hrc : b-c ≤ r := by
    have h := norm_sub_le v (c • u 2)
    change ‖(b • u 1 + c • u 2) - c • u 2‖ ≤ _ at h
    rw [add_sub_cancel_right, norm_smul, norm_smul, hu, hu, mul_one, mul_one,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hb, abs_of_nonneg hc] at h
    linarith
  let x : BlochSpace := r⁻¹ • v
  have hx : ‖x‖ = 1 := by
    rw [show ‖x‖ = ‖r⁻¹‖ * r from norm_smul _ _, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr hr'.le), inv_mul_cancel₀ hr'.ne']
  have hrv : r • x = v := by simp [x, smul_smul, hr'.ne']
  obtain ⟨g,hg⟩ := magneticAxis_align x hx
  let p (i : Fin 4) := ‖(spinRotate g (z i)).1‖^2
  have hps (i : Fin 4) : p i ∈ Icc 0 1 := spinor_pole_mem _
    ((spinRotate_size _ _).trans (hz i))
  have hp (i : Fin 4) : 2*p i - 1 = -⟪x, u i⟫ := hg _ (hz i)
  have hvinner : ⟪x, v⟫ = r := by
    rw [← hrv, real_inner_smul_right, real_inner_self_eq_norm_sq, hx]
    ring
  have hbc : 2*(b*p 1+c*p 2) = b+c-r := by
    have hh : b*⟪x, u 1⟫ + c*⟪x, u 2⟫ = r := by
      simpa only [v, inner_add_right, real_inner_smul_right] using hvinner
    have h₁ := congrArg (b * ·) (hp 1)
    have h₂ := congrArg (c * ·) (hp 2)
    dsimp only at h₁ h₂
    linarith
  let D := 2*a*(1-p 0)
  have hD : 0 ≤ D := by
    dsimp [D]
    exact mul_nonneg (by positivity) (sub_nonneg.mpr (hps 0).2)
  have hDn : r * (2*D) ≤ τ^2 := by
    have he : ‖a • u 0 + v‖ ^ 2 = (a-r)^2 + r*(2*D) := by
      rw [← hrv, norm_add_sq_real, hrad, norm_smul, hx, mul_one, Real.norm_eq_abs,
        abs_of_pos hr', real_inner_smul_left, real_inner_smul_right, real_inner_comm x (u 0)]
      have hh := congrArg (fun y : ℝ => 2*a*r*y) (hp 0)
      dsimp only at hh
      unfold D
      linarith
    have hh := pow_le_pow_left₀ (norm_nonneg _) hclose 2
    change ‖a • u 0 + v‖^2 ≤ τ^2 at hh
    rw [he] at hh
    linarith [sq_nonneg (a-r)]
  have hD' : D ≤ τ^2/a := by
    apply (le_div_iff₀ ha').2
    have hmul := mul_le_mul_of_nonneg_right hr hD
    linarith
  let S : Finset (Fin 4) := {0,1,2}
  have hsum (f : Fin 4 → ℝ) : ∑ i ∈ S, f i = f 0 + f 1 + f 2 := by
    unfold S
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    ring
  have hrest : (Finset.univ : Finset (Fin 4)) \ S = {3} := by decide
  have hrare : rareMagneticMean n S p ≤ c + τ^2/(2*a) := by
    unfold rareMagneticMean
    rw [hsum]
    change a * min (p 0) (1-p 0) + b * min (p 1) (1-p 1) + c * min (p 2) (1-p 2) ≤ _
    have h₀ := mul_le_mul_of_nonneg_left (min_le_right (p 0) (1-p 0)) ha'.le
    have h₁ := mul_le_mul_of_nonneg_left (min_le_left (p 1) (1-p 1)) hb
    have h₂ := mul_le_mul_of_nonneg_left (min_le_left (p 2) (1-p 2)) hc
    have hh : τ^2/(2*a) = (τ^2/a)/2 := by ring
    rw [hh]
    dsimp [D] at hD'
    linarith
  have hm : partialMagneticMean n S p = a-r-D := by
    unfold partialMagneticMean magneticMean
    rw [hsum]
    change a*(2*p 0-1)+b*(2*p 1-1)+c*(2*p 2-1) = _
    dsimp [D]
    linarith
  apply physicalInvariantProjector_rare_exp_le n S z hz g
    (M := c + τ^2/(2*a)) (by positivity) hL hrare
  change _ ≤ |partialMagneticMean n S p| - _
  rw [hm, hrest, Finset.sum_singleton]
  change (n 3 : ℝ) + τ^2/a + 4*(Real.sqrt ((c+τ^2/(2*a))*L)+L) ≤ |a-r| at hgap
  have h := abs_add_le (a-r-D) D
  rw [sub_add_cancel, abs_of_nonneg hD] at h
  linarith

end SpinSummability.GrowingCut
