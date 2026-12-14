import GrowingCutSpinor
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-! The change of projective chart under an axis boost and its Jacobian. -/
namespace SpinSummability.GrowingCut

open Real Set MeasureTheory intervalIntegral

noncomputable def boostRadialMap (r x : ℝ) : ℝ :=
  exp (-2*r)*x / boostDenominator r x

noncomputable def boostRadialJacobian (r x : ℝ) : ℝ :=
  exp (-2*r) / boostDenominator r x ^ 2

@[simp] theorem boostRadialMap_zero (r : ℝ) : boostRadialMap r 0 = 0 := by
  simp [boostRadialMap]

@[simp] theorem boostRadialMap_one (r : ℝ) : boostRadialMap r 1 = 1 := by
  simp [boostRadialMap, boostDenominator, exp_ne_zero]

theorem boostRadialMap_mem (r : ℝ) {x : ℝ} (hx : x ∈ Icc 0 1) :
    boostRadialMap r x ∈ Icc 0 1 := by
  have hd := boostDenominator_pos r hx
  unfold boostRadialMap
  refine ⟨div_nonneg (mul_nonneg (exp_nonneg _) hx.1) hd.le, (div_le_one hd).mpr ?_⟩
  unfold boostDenominator
  linarith [hx.2]

theorem boostRadialMap_complement (r : ℝ) {x : ℝ} (hx : x ∈ Icc 0 1) :
    1-boostRadialMap r x = (1-x)/boostDenominator r x := by
  unfold boostRadialMap
  field_simp [(boostDenominator_pos r hx).ne']
  unfold boostDenominator
  ring

theorem boostDenominator_inverse (r : ℝ) {x : ℝ} (hx : x ∈ Icc 0 1) :
    boostDenominator (-r) (boostRadialMap r x) = (boostDenominator r x)⁻¹ := by
  change 1-boostRadialMap r x + exp (-2*(-r))*boostRadialMap r x =
    (boostDenominator r x)⁻¹
  rw [boostRadialMap_complement r hx, boostRadialMap, show -2*(-r) = -(-2*r) by ring,
    exp_neg]
  have hd := (boostDenominator_pos r hx).ne'
  have he := exp_ne_zero (-2*r)
  field_simp [hd, he]
  ring

theorem boostRadialMap_hasDerivAt (r : ℝ) {x : ℝ} (hx : x ∈ Icc 0 1) :
    HasDerivAt (boostRadialMap r) (boostRadialJacobian r x) x := by
  have hd := boostDenominator_pos r hx
  have hnum : HasDerivAt (fun t : ℝ => exp (-2*r)*t) (exp (-2*r)) x := by
    simpa using (hasDerivAt_id x).const_mul (exp (-2*r))
  have hden : HasDerivAt (boostDenominator r) (-1+exp (-2*r)) x := by
    have hsub := (hasDerivAt_const x (1 : ℝ)).fun_sub (hasDerivAt_id x)
    change HasDerivAt (fun y : ℝ => 1-y+exp (-2*r)*y) (-1+exp (-2*r)) x
    simpa only [zero_sub,id_eq] using hsub.fun_add hnum
  have h := hnum.div hden hd.ne'
  convert h using 1
  unfold boostRadialJacobian
  congr 1
  unfold boostDenominator
  ring

/-- The normalized azimuth is unchanged by an axis boost. This is the
required one-dimensional Jacobian for the projective area term in that chart. -/
theorem boostRadial_substitution {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (r : ℝ) {g : ℝ → E} (hg : ContinuousOn g (Icc 0 1)) :
    (∫ x in (0 : ℝ)..1, boostRadialJacobian r x • g (boostRadialMap r x)) =
      ∫ y in (0 : ℝ)..1, g y := by
  have hab : (0 : ℝ) ≤ 1 := by norm_num
  have hh : ∀ x ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (boostRadialMap r) (boostRadialJacobian r x) x := by
    simpa only [uIcc_of_le hab] using (fun x hx => boostRadialMap_hasDerivAt r (x := x) hx)
  have hcont : ContinuousOn (boostRadialJacobian r) (uIcc (0 : ℝ) 1) := by
    rw [uIcc_of_le hab]
    unfold boostRadialJacobian
    have hd : Continuous (boostDenominator r) := by unfold boostDenominator; fun_prop
    exact continuousOn_const.div (hd.continuousOn.pow 2)
      (fun _ hx => pow_ne_zero _ (boostDenominator_pos r hx).ne')
  have hg' : ContinuousOn g (boostRadialMap r '' uIcc (0 : ℝ) 1) := by
    rw [uIcc_of_le hab]
    exact hg.mono (Set.image_subset_iff.mpr (fun _ hx => boostRadialMap_mem r hx))
  simpa only [boostRadialMap_zero, boostRadialMap_one] using
    intervalIntegral.integral_comp_smul_deriv' hh hcont hg'

/-- The positive part of the magnetic diagonal integrand, including the
boost-dependent monomial prefactor but excluding its spin normalization. -/
noncomputable def axisPositiveDensity (n t : ℕ) (r x : ℝ) : ℝ :=
  exp (-((t : ℝ)+1)*r) * projectiveDensity n t r x

theorem axisPositiveDensity_substitution (n t : ℕ) (ht : t ≤ n) (r : ℝ)
    {x : ℝ} (hx : x ∈ Icc 0 1) :
    axisPositiveDensity n t (-r) (boostRadialMap r x) * boostRadialJacobian r x =
      axisPositiveDensity n t r x := by
  let d := boostDenominator r x
  let q := exp (-2*r)
  have hd : 0 < d := boostDenominator_pos r hx
  have hpow : d^(n+2) = d^t*d^(n-t)*d^2 := by
    rw [← pow_add, Nat.add_sub_cancel' ht, pow_add]
  have hscale :
      exp (-((t : ℝ)+1)*(-r)) * q^t * q = exp (-((t : ℝ)+1)*r) := by
    unfold q
    rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  have hp :
      d⁻¹^(-1-(n : ℝ)/2) = d^(-1-(n : ℝ)/2) * d^(n+2) := by
    rw [← Real.rpow_neg_eq_inv_rpow, ← Real.rpow_natCast, ← Real.rpow_add hd]
    congr 1
    push_cast
    ring
  unfold axisPositiveDensity projectiveDensity
  rw [boostDenominator_inverse r hx, boostRadialMap_complement r hx]
  change exp (-((t : ℝ)+1)*(-r)) *
      ((q*x/d)^t * ((1-x)/d)^(n-t) * d⁻¹^(-1-(n : ℝ)/2)) * (q/d^2) = _
  rw [hp,hpow,div_pow,div_pow,mul_pow]
  calc
    _ = (exp (-((t : ℝ)+1)*(-r)) * q^t * q) *
        (x^t * (1-x)^(n-t) * d^(-1-(n : ℝ)/2)) := by field_simp
    _ = _ := by rw [hscale]

/-- The gamma-zero envelope is invariant on reversing the boost. This
is enough for passing from all magnetic labels to the nearer pole. -/
theorem axisPositive_integral_inverse (n t : ℕ) (ht : t ≤ n) (r : ℝ) :
    (∫ x in (0 : ℝ)..1, axisPositiveDensity n t (-r) x) =
      ∫ x in (0 : ℝ)..1, axisPositiveDensity n t r x := by
  have hcont : ContinuousOn (axisPositiveDensity n t (-r)) (Icc (0 : ℝ) 1) := by
    unfold axisPositiveDensity projectiveDensity
    apply continuousOn_const.mul
    apply ContinuousOn.mul
    · exact (show Continuous (fun x : ℝ => x^t * (1-x)^(n-t)) by fun_prop).continuousOn
    · have hD : Continuous (boostDenominator (-r)) := by unfold boostDenominator; fun_prop
      exact hD.continuousOn.rpow_const (fun _ hx => Or.inl (boostDenominator_pos (-r) hx).ne')
  rw [← boostRadial_substitution r hcont]
  apply intervalIntegral.integral_congr
  intro x hx
  rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hx
  change boostRadialJacobian r x • axisPositiveDensity n t (-r) (boostRadialMap r x) = _
  rw [smul_eq_mul, mul_comm]
  exact axisPositiveDensity_substitution n t ht r hx

end SpinSummability.GrowingCut
