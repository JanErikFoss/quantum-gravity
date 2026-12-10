import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic

/-! The projective radial integral in the axis-aligned monomial basis.
The complex phase is an explicit argument, so the comparison can be
used once the principal-series action supplies that phase. -/
namespace SpinSummability.GrowingCut

open Real Set MeasureTheory intervalIntegral

noncomputable def boostDenominator (r x : ℝ) : ℝ := 1-x+exp (-2*r)*x

theorem boostDenominator_pos (r : ℝ) {x : ℝ} (hx : x ∈ Icc 0 1) :
    0 < boostDenominator r x := by
  unfold boostDenominator
  rcases eq_or_lt_of_le hx.1 with h | h
  · simp [← h]
  · exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr hx.2) (mul_pos (exp_pos _) h)

/-- The scalar radial density before the overall spin- and boost-dependent
normalization. The exponents are those of the lowest-spin diagonal entry. -/
noncomputable def projectiveDensity (n t : ℕ) (r x : ℝ) : ℝ :=
  x^t * (1-x)^(n-t) * (boostDenominator r x)^(-1-(n : ℝ)/2)

theorem projectiveDensity_nonneg (n t : ℕ) (r : ℝ) {x : ℝ} (hx : x ∈ Icc 0 1) :
    0 ≤ projectiveDensity n t r x := by
  unfold projectiveDensity
  exact mul_nonneg (mul_nonneg (pow_nonneg hx.1 _) (pow_nonneg (sub_nonneg.mpr hx.2) _))
    (rpow_nonneg (boostDenominator_pos r hx).le _)

/-- Dropping the principal-series phase bounds the norm of the diagonal
projective integral by the positive envelope on the unit interval. -/
theorem projective_diagonal_norm_le (n t : ℕ) (r : ℝ) (phase : ℝ → ℂ)
    (hphase : ∀ x ∈ Icc 0 1, ‖phase x‖ = 1) :
    ‖∫ x in (0 : ℝ)..1, (projectiveDensity n t r x : ℂ) * phase x‖ ≤
      ∫ x in (0 : ℝ)..1, projectiveDensity n t r x := by
  refine (intervalIntegral.norm_integral_le_integral_norm (by norm_num : (0 : ℝ) ≤ 1)).trans ?_
  apply le_of_eq
  apply integral_congr
  intro x hx
  rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hx
  change ‖(projectiveDensity n t r x : ℂ) * phase x‖ = projectiveDensity n t r x
  rw [norm_mul, hphase x hx, mul_one, Complex.norm_real,
    Real.norm_of_nonneg (projectiveDensity_nonneg n t r hx)]

/-- Away from the endpoint, discarding the positive boost term in the
denominator gives the beta-integral majorant used for the off-middle
magnetic modes. The right-hand exponent is integrable when $2t<n$. -/
theorem projectiveDensity_le_beta (n t : ℕ) (ht : t ≤ n) (r : ℝ) {x : ℝ}
    (hx : x ∈ Ioo 0 1) :
    projectiveDensity n t r x ≤ x^t * (1-x)^((n : ℝ)/2-t-1) := by
  have hx' : 0 < 1-x := sub_pos.mpr hx.2
  have hden : 1-x ≤ boostDenominator r x := by
    unfold boostDenominator
    exact le_add_of_nonneg_right (mul_nonneg (exp_nonneg _) hx.1.le)
  have he : (1-x)^(n-t) * (1-x)^(-1-(n : ℝ)/2) =
      (1-x)^((n : ℝ)/2-t-1) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hx', Nat.cast_sub ht]
    congr 1
    ring
  unfold projectiveDensity
  calc
    _ ≤ x^t * (1-x)^(n-t) * (1-x)^(-1-(n : ℝ)/2) :=
      mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos hx' hden (by have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n; linarith))
        (mul_nonneg (pow_nonneg hx.1.le _) (pow_nonneg hx'.le _))
    _ = _ := by rw [mul_assoc, he]

/-- At the middle magnetic mode the boost denominator retains one inverse
power, cutting off the endpoint divergence of the beta majorant. -/
theorem middle_projectiveDensity_le (m : ℕ) (r : ℝ) {x : ℝ}
    (hx : x ∈ Icc 0 1) :
    projectiveDensity (2*m) m r x ≤ (boostDenominator r x)⁻¹ := by
  let D := boostDenominator r x
  have hD : 0 < D := boostDenominator_pos r hx
  have htail : 1-x ≤ D := by
    unfold D boostDenominator
    exact le_add_of_nonneg_right (mul_nonneg (exp_nonneg _) hx.1)
  have hxpow : x^m ≤ 1 := pow_le_one₀ hx.1 hx.2
  have hpow : x^m * (1-x)^m ≤ D^m := by
    calc
      _ ≤ 1 * D^m := mul_le_mul hxpow
        (pow_le_pow_left₀ (sub_nonneg.mpr hx.2) htail _)
        (pow_nonneg (sub_nonneg.mpr hx.2) _) (by norm_num)
      _ = _ := one_mul _
  unfold projectiveDensity
  rw [show 2*m-m = m by omega, show -1-((2*m : ℕ) : ℝ)/2 = -1-(m : ℝ) by
    push_cast; ring]
  change x^m * (1-x)^m * D^(-1-(m : ℝ)) ≤ D⁻¹
  rw [Real.rpow_sub_natCast hD.ne', Real.rpow_neg_one]
  calc
    _ ≤ D^m * (D⁻¹ / D^m) := mul_le_mul_of_nonneg_right hpow (by positivity)
    _ = _ := by field_simp

theorem inverse_boostDenominator_integral {r : ℝ} (hr : 0 < r) :
    (∫ x in (0 : ℝ)..1, (boostDenominator r x)⁻¹) = 2*r/(1-exp (-2*r)) := by
  let q := exp (-2*r)
  have hq : 0 < q := exp_pos _
  have hq' : q < 1 := by dsimp [q]; exact exp_lt_one_iff.mpr (by linarith)
  have hsub := mul_integral_comp_sub_mul
    (a := (0 : ℝ)) (b := 1) (c := 1-q) (d := 1) (f := fun x => x⁻¹)
  simp only [mul_zero, mul_one, sub_zero, sub_sub_cancel] at hsub
  have he : (fun x => (boostDenominator r x)⁻¹) = fun x => (1-(1-q)*x)⁻¹ := by
    funext x
    congr 1
    unfold boostDenominator q
    ring
  rw [he]
  change (∫ x in (0 : ℝ)..1, (1-(1-q)*x)⁻¹) = 2*r/(1-q)
  apply (eq_div_iff (sub_ne_zero.mpr hq'.ne')).mpr
  rw [mul_comm, hsub, integral_inv_of_pos hq (by norm_num), one_div, log_inv]
  dsimp only [q]
  rw [log_exp]
  ring

/-- The positive middle-mode projective density is integrable for any fixed
positive rapidity. Its upper bound keeps the logarithmic endpoint term. -/
theorem middle_projective_integral_le (m : ℕ) {r : ℝ} (hr : 0 < r) :
    (∫ x in (0 : ℝ)..1, projectiveDensity (2*m) m r x) ≤ 2*r/(1-exp (-2*r)) := by
  have hD : Continuous (boostDenominator r) := by
    unfold boostDenominator
    fun_prop
  have hnz : ∀ x ∈ Icc (0 : ℝ) 1, boostDenominator r x ≠ 0 :=
    fun _ hx => (boostDenominator_pos r hx).ne'
  have hcont : ContinuousOn (projectiveDensity (2*m) m r) (Icc 0 1) := by
    unfold projectiveDensity
    apply ContinuousOn.mul
    · exact (show Continuous (fun x : ℝ => x^m * (1-x)^(2*m-m)) by
        fun_prop).continuousOn
    · exact hD.continuousOn.rpow_const (fun x hx => Or.inl (hnz x hx))
  have hInv := hD.continuousOn.inv₀ hnz
  rw [← inverse_boostDenominator_integral hr]
  exact integral_mono_on (by norm_num)
    (hcont.intervalIntegrable_of_Icc (by norm_num))
    (hInv.intervalIntegrable_of_Icc (by norm_num))
    (fun _ hx => middle_projectiveDensity_le m r hx)

/-- The reciprocal beta normalization of the middle magnetic mode is
bounded by 12 to the power of the half-spin label. -/
theorem middle_normalization_le (m : ℕ) :
    (2*m+1)*(2*m).choose m ≤ 12^m := by
  have hlinear (j : ℕ) : 2*j+1 ≤ 3^j := by
    induction j with
    | zero => decide
    | succ j ih =>
      rw [pow_succ]
      omega
  calc
    _ ≤ 3^m * 2^(2*m) := Nat.mul_le_mul (hlinear m) (Nat.choose_le_two_pow _ _)
    _ = 12^m := by rw [pow_mul, ← mul_pow]; norm_num

/-- The middle-mode diagonal pairing, including its normalization and the
rapidity prefactor. The phase remains supplied by the representation. -/
noncomputable def middleProjectiveDiagonal (m : ℕ) (r : ℝ) (phase : ℝ → ℂ) : ℂ :=
  (↑(((2*m+1)*(2*m).choose m : ℕ) : ℝ) : ℂ) *
   (↑(exp (-((m : ℝ)+1)*r)) : ℂ) *
   (∫ x in (0 : ℝ)..1, (projectiveDensity (2*m) m r x : ℂ) * phase x)

theorem middleProjectiveDiagonal_le (m : ℕ) {r : ℝ} (hr : 0 < r) (phase : ℝ → ℂ)
    (hphase : ∀ x ∈ Icc 0 1, ‖phase x‖ = 1) :
    ‖middleProjectiveDiagonal m r phase‖ ≤
      12^(m : ℕ) * exp (-((m : ℝ)+1)*r) * (2*r/(1-exp (-2*r))) := by
  have hrad := (projective_diagonal_norm_le (2*m) m r phase hphase).trans
    (middle_projective_integral_le m hr)
  have hnormal : (((2*m+1)*(2*m).choose m : ℕ) : ℝ) ≤ (12 : ℝ)^m := by
    exact_mod_cast middle_normalization_le m
  have hq : exp (-2*r) < 1 := exp_lt_one_iff.mpr (by linarith)
  unfold middleProjectiveDiagonal
  simp only [norm_mul, Complex.norm_real]
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (exp_nonneg _)]
  exact mul_le_mul (mul_le_mul_of_nonneg_right hnormal (exp_nonneg _)) hrad
    (norm_nonneg _) (by positivity)

end SpinSummability.GrowingCut
