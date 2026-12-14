import GrowingCutSpinor
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Differentiating the homogeneous boost at the minimal compact type

These derivatives are for the same homogeneous functions used in the
physical wedge. The first result is pointwise on unit spinors, not a
claim about differentiation in the Hilbert norm.
-/
namespace SpinSummability.GrowingCut

open Complex Set intervalIntegral

noncomputable def boostSizeOnUnit (x r : ℝ) : ℝ :=
  Real.exp r * boostDenominator r x

@[simp] theorem boostSizeOnUnit_zero (x : ℝ) : boostSizeOnUnit x 0 = 1 := by
  simp [boostSizeOnUnit, boostDenominator]

theorem hasDerivAt_boostSizeOnUnit_zero (x : ℝ) :
    HasDerivAt (boostSizeOnUnit x) (1 - 2 * x) 0 := by
  have he : HasDerivAt (fun r : ℝ => Real.exp (-2 * r)) (-2) 0 := by
    have h := ((hasDerivAt_id (0 : ℝ)).const_mul (-2 : ℝ)).exp
    simpa using h
  have hD : HasDerivAt (fun r => boostDenominator r x) (-2 * x) 0 := by
    unfold boostDenominator
    simpa using (he.mul_const x).const_add (1 - x)
  have hh := (Real.hasDerivAt_exp (0 : ℝ)).mul hD
  unfold boostSizeOnUnit
  convert hh using 1
  simp [boostDenominator]
  ring

/-- The longitudinal infinitesimal boost multiplier on the minimal
homogeneous monomial. The variable x is the squared first-coordinate
norm on a unit spinor. -/
noncomputable def minimalBoostMultiplier (n t : ℕ) (ρ x : ℝ) : ℂ :=
  (((n : ℝ) / 2 - t : ℝ) : ℂ) +
    (((-1 - (n : ℝ) / 2 : ℝ) : ℂ) + (ρ : ℂ) * I) * (↑(1 - 2 * x) : ℂ)

theorem homogeneousMonomial_hasDerivAt_axisBoost_zero
    (n t : ℕ) (ht : t ≤ n) (ρ : ℝ) (z : Spinor) (hz : spinorSize z = 1) :
    HasDerivAt (fun r => homogeneousMonomial n t ρ (axisBoost r z))
      (minimalBoostMultiplier n t ρ (‖z.1‖ ^ 2) * homogeneousMonomial n t ρ z) 0 := by
  let x := ‖z.1‖ ^ 2
  let q : ℝ := -1 - (n : ℝ) / 2
  let d : ℝ := (n : ℝ) / 2 - t
  have hS := hasDerivAt_boostSizeOnUnit_zero x
  have hp : HasDerivAt (fun r => (boostSizeOnUnit x r : ℝ) ^ q) (q * (1 - 2 * x)) 0 := by
    simpa [mul_comm] using hS.rpow_const (p := q) (Or.inl (by simp))
  have hlog : HasDerivAt (fun r => Real.log (boostSizeOnUnit x r)) (1 - 2 * x) 0 := by
    simpa using hS.log (by simp)
  have hphase : HasDerivAt (fun r => unitPhase ρ (boostSizeOnUnit x r))
      ((↑(ρ * (1 - 2 * x)) : ℂ) * I) 0 := by
    have h := (((hlog.const_mul ρ).ofReal_comp).mul_const I).cexp
    simpa [unitPhase] using h
  have hexp : HasDerivAt (fun r : ℝ => Real.exp (d * r)) d 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_mul d).exp
  have hw := (((hp.ofReal_comp).mul hphase).mul (hexp.ofReal_comp)).mul_const
    (spinorMonomial n t z)
  simp only [homogeneousMonomial, boostedSize _ _ hz, boostedMonomial n t ht]
  change HasDerivAt (fun r => (↑((boostSizeOnUnit x r) ^ q) : ℂ) *
      unitPhase ρ (boostSizeOnUnit x r) *
      ((↑(Real.exp (d * r)) : ℂ) * spinorMonomial n t z)) _ _
  simp_rw [← mul_assoc]
  convert hw using 1
  simp only [hz, unitPhase, boostSizeOnUnit_zero, Real.one_rpow, Complex.ofReal_one,
    Real.log_one, mul_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero, Real.exp_zero,
    mul_one, one_mul, Pi.mul_apply, minimalBoostMultiplier, x, q, d]
  push_cast
  ring

/-- Mean of the coordinate x under the normalized magnetic beta weight.
The mean interpretation is not needed to obtain the pointwise splitting. -/
noncomputable def minimalBoostCenter (n t : ℕ) : ℝ :=
  ((t : ℝ) + 1) / ((n : ℝ) + 2)

theorem minimalBoostMultiplier_centered (n t : ℕ) (ρ x : ℝ) :
    minimalBoostMultiplier n t ρ x =
      ((↑(ρ * (1 - 2 * minimalBoostCenter n t)) : ℂ) * I) +
      (((n : ℂ) + 2) - 2 * (ρ : ℂ) * I) * (↑(x - minimalBoostCenter n t) : ℂ) := by
  have h : (n : ℂ) + 2 ≠ 0 := by exact_mod_cast (show (n : ℝ) + 2 ≠ 0 by positivity)
  unfold minimalBoostMultiplier minimalBoostCenter
  push_cast
  field_simp
  ring

/-- Exact one-step split in the physical homogeneous model. The residual
is a degree-one polynomial in x times the original monomial. -/
theorem homogeneousMonomial_axisBoost_first_centered
    (n t : ℕ) (ht : t ≤ n) (ρ : ℝ) (z : Spinor) (hz : spinorSize z = 1) :
    HasDerivAt (fun r => homogeneousMonomial n t ρ (axisBoost r z) -
      (r : ℂ) * ((↑(ρ * (1 - 2 * minimalBoostCenter n t)) : ℂ) * I) *
        homogeneousMonomial n t ρ z)
      ((((n : ℂ) + 2) - 2 * (ρ : ℂ) * I) *
        (↑(‖z.1‖ ^ 2 - minimalBoostCenter n t) : ℂ) * homogeneousMonomial n t ρ z) 0 := by
  have hlinear := (((hasDerivAt_id (0 : ℝ)).ofReal_comp).mul_const
    ((↑(ρ * (1 - 2 * minimalBoostCenter n t)) : ℂ) * I)).mul_const
    (homogeneousMonomial n t ρ z)
  convert (homogeneousMonomial_hasDerivAt_axisBoost_zero n t ht ρ z hz).sub hlinear using 1
  rw [minimalBoostMultiplier_centered]
  simp only [Complex.ofReal_one, one_mul]
  ring

/-- The derivative of the actual projective-chart pairing before
integration. Its radial weight is the same one as in the wedge. -/
theorem chartHomogeneous_axisBoost_pair_hasDerivAt_zero (n t : ℕ) (ht : t ≤ n)
    (ρ x θ : ℝ) (hx : x ∈ Icc 0 1) :
    HasDerivAt (fun r => star (homogeneousMonomial n t ρ (chartSpinor x θ)) *
        homogeneousMonomial n t ρ (axisBoost r (chartSpinor x θ)))
      (minimalBoostMultiplier n t ρ x * (↑(x ^ t * (1 - x) ^ (n - t)) : ℂ)) 0 := by
  let z := chartSpinor x θ
  have hz : spinorSize z = 1 := chartSpinor_size x θ hx
  have hs : ‖z.1‖ ^ 2 = x := chartSpinor_first x θ hx.1
  have hs' : ‖z.2‖ ^ 2 = 1 - x := by unfold spinorSize at hz; linarith
  have hh := (homogeneousMonomial_hasDerivAt_axisBoost_zero n t ht ρ z hz).const_mul
    (star (homogeneousMonomial n t ρ z))
  convert hh using 1
  rw [hs, ← mul_left_comm, show homogeneousMonomial n t ρ z = spinorMonomial n t z by
    simp [homogeneousMonomial, hz, unitPhase]]
  rw [normSq_monomial, hs, hs']

private theorem integral_one_sub_pow (n : ℕ) :
    (∫ x in (0 : ℝ)..1, (1 - x) ^ n) = 1 / ((n : ℝ) + 1) := by
  rw [intervalIntegral.integral_comp_sub_left (f := fun x : ℝ => x ^ n) 1]
  simp [integral_pow]

theorem poleBoost_centered_mean (n : ℕ) :
    (∫ x in (0 : ℝ)..1, (1 - x) ^ n * (x - minimalBoostCenter n 0)) = 0 := by
  let b := 1 - minimalBoostCenter n 0
  have he (x : ℝ) : (1 - x) ^ n * (x - minimalBoostCenter n 0) =
      b * (1 - x) ^ n - (1 - x) ^ (n + 1) := by
    rw [pow_succ]
    simp only [b]
    ring
  simp_rw [he]
  have hi (k : ℕ) : IntervalIntegrable (fun x : ℝ => (1 - x) ^ k) MeasureTheory.volume 0 1 :=
    (continuous_const.sub continuous_id |>.pow k).intervalIntegrable _ _
  rw [integral_sub ((hi n).const_mul _) (hi (n + 1))]
  simp only [integral_const_mul, integral_one_sub_pow, b, minimalBoostCenter, Nat.cast_zero,
    zero_add, Nat.cast_add, Nat.cast_one]
  have h₁ : (n : ℝ) + 1 ≠ 0 := by positivity
  have h₂ : (n : ℝ) + 2 ≠ 0 := by positivity
  rw [show (n : ℝ) + 1 + 1 = (n : ℝ) + 2 by ring]
  field_simp
  ring

/-- Exact variance of the pole coordinate for the normalized t=0
coherent state. The centered polynomial in the derivative therefore has
squared size of order n⁻² in the longitudinal direction. -/
theorem poleBoost_centered_variance (n : ℕ) :
    ((n : ℝ) + 1) * (∫ x in (0 : ℝ)..1,
      (1 - x) ^ n * (x - minimalBoostCenter n 0) ^ 2) =
    ((n : ℝ) + 1) / (((n : ℝ) + 2) ^ 2 * ((n : ℝ) + 3)) := by
  let b := 1 - minimalBoostCenter n 0
  have he (x : ℝ) : (1 - x) ^ n * (x - minimalBoostCenter n 0) ^ 2 =
      b ^ 2 * (1 - x) ^ n - (2 * b) * (1 - x) ^ (n + 1) + (1 - x) ^ (n + 2) := by
    simp only [pow_succ (1 - x) (n + 1), pow_succ (1 - x) n, b]
    ring
  simp_rw [he]
  have hi (k : ℕ) : IntervalIntegrable (fun x : ℝ => (1 - x) ^ k) MeasureTheory.volume 0 1 :=
    (continuous_const.sub continuous_id |>.pow k).intervalIntegrable _ _
  rw [integral_add ((hi n).const_mul _ |>.sub ((hi (n+1)).const_mul _)) (hi (n+2)),
    integral_sub ((hi n).const_mul _) ((hi (n+1)).const_mul _)]
  simp only [integral_const_mul, integral_one_sub_pow, b, minimalBoostCenter, Nat.cast_zero,
    zero_add, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
  have h₁ : (n : ℝ) + 1 ≠ 0 := by positivity
  have h₂ : (n : ℝ) + 2 ≠ 0 := by positivity
  have h₃ : (n : ℝ) + 3 ≠ 0 := by positivity
  rw [show (n : ℝ) + 1 + 1 = (n : ℝ) + 2 by ring,
    show (n : ℝ) + 2 + 1 = (n : ℝ) + 3 by ring]
  field_simp
  ring

end SpinSummability.GrowingCut
