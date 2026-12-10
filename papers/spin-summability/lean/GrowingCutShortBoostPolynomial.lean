import GrowingCutShortBoost
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

/-!
# Invariant polynomial family for the longitudinal boost

At a fixed magnetic type the axial differential operator is first order
in the normalized spinor coordinate. Polynomial multiples of the
homogeneous monomial therefore form a domain for the axial calculation.
-/
namespace SpinSummability.GrowingCut
open Complex Polynomial

/-- The real projective coordinate, unaffected by scaling a spinor. -/
noncomputable def boostCoordinate (z : Spinor) : ℝ :=
  ‖z.1‖ ^ 2 / spinorSize z

theorem boostCoordinate_axisBoost_unit (r : ℝ) (z : Spinor) (hz : spinorSize z = 1) :
    boostCoordinate (axisBoost r z) =
      Real.exp (-r) * ‖z.1‖ ^ 2 / boostSizeOnUnit (‖z.1‖ ^ 2) r := by
  unfold boostCoordinate
  rw [boostedSize _ _ hz]
  change ‖(↑(Real.exp (-r/2)) : ℂ) * z.1‖ ^ 2 / _ = _
  rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _),
    pow_two (Real.exp _), ← Real.exp_add, show -r / 2 + -r / 2 = -r by ring]
  rfl

theorem boostCoordinate_hasDerivAt_axisBoost_zero (z : Spinor) (hz : spinorSize z = 1) :
    HasDerivAt (fun r => boostCoordinate (axisBoost r z))
      (2 * ‖z.1‖ ^ 2 * (‖z.1‖ ^ 2 - 1)) 0 := by
  simp_rw [boostCoordinate_axisBoost_unit _ _ hz]
  have he : HasDerivAt (fun r : ℝ => Real.exp (-r)) (-1) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).neg.exp
  convert (he.mul_const (‖z.1‖ ^ 2)).div
    (hasDerivAt_boostSizeOnUnit_zero (‖z.1‖ ^ 2)) (by simp) using 1
  simp only [neg_zero, Real.exp_zero, one_mul, boostSizeOnUnit_zero, mul_one, one_pow, div_one]
  ring

/-- The affine multiplication part of the axial operator. -/
noncomputable def axisBoostPotential (n t : ℕ) (ρ : ℝ) : ℂ[X] :=
  C (minimalBoostMultiplier n t ρ 0) +
    C (((n : ℂ) + 2) - 2 * (ρ : ℂ) * I) * X

theorem axisBoostPotential_eval (n t : ℕ) (ρ x : ℝ) :
    (axisBoostPotential n t ρ).eval (x : ℂ) = minimalBoostMultiplier n t ρ x := by
  simp [axisBoostPotential, minimalBoostMultiplier]
  ring

/-- Coefficient of the derivative with respect to the projective
coordinate in the longitudinal generator. -/
noncomputable def axisBoostTransport : ℂ[X] := C 2 * X * (X - 1)

theorem axisBoostTransport_eval (x : ℝ) :
    axisBoostTransport.eval (x : ℂ) = (↑(2 * x * (x - 1)) : ℂ) := by
  simp [axisBoostTransport]

/-- Generator without the conventional factor of i. -/
noncomputable def axisBoostPolynomialOp (n t : ℕ) (ρ : ℝ) : ℂ[X] →ₗ[ℂ] ℂ[X] where
  toFun p := axisBoostPotential n t ρ * p + axisBoostTransport * p.derivative
  map_add' p q := by simp [mul_add]; ring
  map_smul' c p := by simp [Polynomial.smul_eq_C_mul, mul_left_comm]

/-- Physical homogeneous function times a polynomial on the projective
spinor coordinate. -/
noncomputable def homogeneousBoostPolynomial (n t : ℕ) (ρ : ℝ) (p : ℂ[X])
    (z : Spinor) : ℂ :=
  p.eval (boostCoordinate z : ℂ) * homogeneousMonomial n t ρ z

theorem homogeneousBoostPolynomial_hasDerivAt_axisBoost_zero
    (n t : ℕ) (ht : t ≤ n) (ρ : ℝ) (p : ℂ[X]) (z : Spinor) (hz : spinorSize z = 1) :
    HasDerivAt (fun r => homogeneousBoostPolynomial n t ρ p (axisBoost r z))
      (homogeneousBoostPolynomial n t ρ (axisBoostPolynomialOp n t ρ p) z) 0 := by
  let x := ‖z.1‖ ^ 2
  have hzero : boostCoordinate (axisBoost 0 z) = x := by
    simp [boostCoordinate_axisBoost_unit _ _ hz, x]
  have hp := p.hasDerivAt (x : ℂ)
  have hcomp := hp.scomp_of_eq 0
    (boostCoordinate_hasDerivAt_axisBoost_zero z hz).ofReal_comp
    (congrArg Complex.ofReal hzero.symm)
  have hmul := hcomp.mul (homogeneousMonomial_hasDerivAt_axisBoost_zero n t ht ρ z hz)
  convert hmul using 1
  have haxis : axisBoost 0 z = z := by simp [axisBoost]
  simp only [homogeneousBoostPolynomial, axisBoostPolynomialOp, LinearMap.coe_mk,
    AddHom.coe_mk, eval_add, eval_mul, Function.comp_apply, haxis, boostCoordinate, hz, div_one,
    axisBoostPotential_eval, axisBoostTransport_eval, smul_eq_mul]
  dsimp [x]
  ring

private theorem spinorSize_real_smul (c : ℝ) (z : Spinor) :
    spinorSize ((c : ℂ) • z) = c ^ 2 * spinorSize z := by
  change ‖(c : ℂ) * z.1‖ ^ 2 + ‖(c : ℂ) * z.2‖ ^ 2 = _
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs,
    spinorSize, mul_add]

private theorem axisBoost_smul (c : ℂ) (z : Spinor) (r : ℝ) :
    axisBoost r (c • z) = c • axisBoost r z := by
  ext <;> simp [axisBoost, mul_left_comm]

private theorem axisBoost_add_apply (r s : ℝ) (z : Spinor) :
    axisBoost (r + s) z = axisBoost r (axisBoost s z) := by
  have h₁ : -(r + s) / 2 = -r / 2 + -s / 2 := by ring
  have h₂ : (r + s) / 2 = r / 2 + s / 2 := by ring
  simp only [axisBoost, h₁, h₂, Real.exp_add, Complex.ofReal_mul, mul_assoc]

private theorem spinorSize_axisBoost_pos (r : ℝ) (z : Spinor) (hz : 0 < spinorSize z) :
    0 < spinorSize (axisBoost r z) := by
  change 0 < ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2 at hz
  unfold spinorSize axisBoost
  simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _), mul_pow]
  rcases lt_or_ge 0 (‖z.1‖ ^ 2) with h | h
  · exact add_pos_of_pos_of_nonneg (by positivity) (by positivity)
  · have : 0 < ‖z.2‖ ^ 2 := by linarith
    exact add_pos_of_nonneg_of_pos (by positivity) (by positivity)

private noncomputable def spinorScaleFactor (n : ℕ) (ρ c : ℝ) : ℂ :=
  (↑((c ^ 2) ^ (-1 - (n : ℝ)/2)) : ℂ) * unitPhase ρ (c ^ 2) * (c : ℂ) ^ n

private theorem homogeneousBoostPolynomial_real_smul (n t : ℕ) (ht : t ≤ n) (ρ c : ℝ)
    (hc : 0 < c) (p : ℂ[X]) (z : Spinor) (hz : 0 < spinorSize z) :
    homogeneousBoostPolynomial n t ρ p ((c : ℂ) • z) =
      spinorScaleFactor n ρ c * homogeneousBoostPolynomial n t ρ p z := by
  have hx : boostCoordinate ((c : ℂ) • z) = boostCoordinate z := by
    unfold boostCoordinate
    rw [spinorSize_real_smul]
    change ‖(c : ℂ) * z.1‖ ^ 2 / _ = _
    rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg hc.le]
    field_simp
  have hphase : unitPhase ρ (c ^ 2 * spinorSize z) =
      unitPhase ρ (c ^ 2) * unitPhase ρ (spinorSize z) := by
    unfold unitPhase
    rw [Real.log_mul (by positivity) hz.ne', ← Complex.exp_add]
    push_cast
    ring
  have hmon : spinorMonomial n t ((c : ℂ) • z) = (c : ℂ) ^ n * spinorMonomial n t z := by
    change ((c : ℂ) * z.1) ^ t * ((c : ℂ) * z.2) ^ (n - t) = _
    rw [← Nat.add_sub_of_le ht, Nat.add_sub_cancel_left]
    unfold spinorMonomial
    simp only [Nat.add_sub_cancel_left, mul_pow, pow_add]
    ring
  simp only [homogeneousBoostPolynomial, hx, homogeneousMonomial, spinorSize_real_smul,
    Real.mul_rpow (sq_nonneg c) hz.le, Complex.ofReal_mul, hphase, hmon, spinorScaleFactor]
  ring

theorem homogeneousBoostPolynomial_hasDerivAt_axisBoost_nonzero_zero
    (n t : ℕ) (ht : t ≤ n) (ρ : ℝ) (p : ℂ[X]) (z : Spinor) (hz : 0 < spinorSize z) :
    HasDerivAt (fun r => homogeneousBoostPolynomial n t ρ p (axisBoost r z))
      (homogeneousBoostPolynomial n t ρ (axisBoostPolynomialOp n t ρ p) z) 0 := by
  let c := Real.sqrt (spinorSize z)
  have hc : 0 < c := Real.sqrt_pos.2 hz
  let w : Spinor := (↑(c⁻¹) : ℂ) • z
  have hw : spinorSize w = 1 := by
    change spinorSize ((↑(c⁻¹ : ℝ) : ℂ) • z) = 1
    rw [spinorSize_real_smul, inv_pow, Real.sq_sqrt hz.le]
    exact inv_mul_cancel₀ hz.ne'
  have hwp : 0 < spinorSize w := by rw [hw]; norm_num
  have heq : (c : ℂ) • w = z := by
    calc
      (c : ℂ) • w = (↑(c * c⁻¹ : ℝ) : ℂ) • z := by
        rw [Complex.ofReal_mul, ← smul_smul]
      _ = z := by rw [mul_inv_cancel₀ hc.ne', Complex.ofReal_one, one_smul]
  simpa only [← heq, axisBoost_smul,
    homogeneousBoostPolynomial_real_smul n t ht ρ c hc _ _ hwp,
    homogeneousBoostPolynomial_real_smul n t ht ρ c hc _ _ (spinorSize_axisBoost_pos _ w hwp)]
    using (homogeneousBoostPolynomial_hasDerivAt_axisBoost_zero n t ht ρ p w hw).const_mul
      (spinorScaleFactor n ρ c)

/-- Differentiation at arbitrary rapidity stays in the same polynomial family. -/
theorem homogeneousBoostPolynomial_hasDerivAt_axisBoost
    (n t : ℕ) (ht : t ≤ n) (ρ r : ℝ) (p : ℂ[X]) (z : Spinor) (hz : 0 < spinorSize z) :
    HasDerivAt (fun s => homogeneousBoostPolynomial n t ρ p (axisBoost s z))
      (homogeneousBoostPolynomial n t ρ (axisBoostPolynomialOp n t ρ p) (axisBoost r z)) r := by
  have hh := homogeneousBoostPolynomial_hasDerivAt_axisBoost_nonzero_zero n t ht ρ p
    (axisBoost r z) (spinorSize_axisBoost_pos r z hz)
  have hs : HasDerivAt (fun s : ℝ => s - r) 1 r := (hasDerivAt_id r).sub_const r
  have h := hh.scomp_of_eq r hs (sub_self r).symm
  change HasDerivAt (fun s => homogeneousBoostPolynomial n t ρ p
    (axisBoost (s - r) (axisBoost r z))) _ r at h
  simpa only [← axisBoost_add_apply, sub_add_cancel, one_smul] using h

/-- The polynomial operator powers compute actual repeated rapidity
derivatives of the homogeneous functions. -/
theorem iteratedDeriv_homogeneousBoostPolynomial_axisBoost
    (n t : ℕ) (ht : t ≤ n) (ρ : ℝ) (p : ℂ[X]) (z : Spinor) (hz : 0 < spinorSize z) (k : ℕ) :
    iteratedDeriv k (fun r => homogeneousBoostPolynomial n t ρ p (axisBoost r z)) =
      fun r => homogeneousBoostPolynomial n t ρ
        (((axisBoostPolynomialOp n t ρ ^ k : ℂ[X] →ₗ[ℂ] ℂ[X]) p)) (axisBoost r z) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ, ih, pow_succ', Module.End.mul_apply]
    funext r
    exact (homogeneousBoostPolynomial_hasDerivAt_axisBoost n t ht ρ r _ z hz).deriv

private theorem axisBoostPotential_natDegree_le (n t : ℕ) (ρ : ℝ) :
    (axisBoostPotential n t ρ).natDegree ≤ 1 := by
  unfold axisBoostPotential
  refine natDegree_add_le_of_degree_le (by simp) ?_
  exact (natDegree_C_mul_le _ _).trans (by rw [natDegree_X])

private theorem axisBoostTransport_natDegree_le : axisBoostTransport.natDegree ≤ 2 := by
  unfold axisBoostTransport
  have h : ((X : ℂ[X]) - 1).natDegree ≤ 1 := by
    exact (natDegree_sub_le _ _).trans (by simp)
  refine natDegree_mul_le.trans ?_
  have h' : (C (2 : ℂ) * X).natDegree ≤ 1 :=
    (natDegree_C_mul_le _ _).trans (by rw [natDegree_X])
  omega

/-- One axial generator step raises the polynomial degree by at most one. -/
theorem axisBoostPolynomialOp_natDegree_le (n t : ℕ) (ρ : ℝ) (p : ℂ[X]) :
    (axisBoostPolynomialOp n t ρ p).natDegree ≤ p.natDegree + 1 := by
  change (axisBoostPotential n t ρ * p + axisBoostTransport * p.derivative).natDegree ≤ _
  apply natDegree_add_le_of_degree_le
  · have h₁ := axisBoostPotential_natDegree_le n t ρ
    have h₂ := natDegree_mul_le (p := axisBoostPotential n t ρ) (q := p)
    omega
  · by_cases hp : p.natDegree = 0
    · have hh : p.derivative = 0 := by rw [eq_C_of_natDegree_eq_zero hp, derivative_C]
      simp [hh]
    · have h₁ := axisBoostTransport_natDegree_le
      have h₂ := natDegree_mul_le (p := axisBoostTransport) (q := p.derivative)
      have h₃ := natDegree_derivative_le p
      omega

/-- All axial powers stay inside the corresponding degree window. -/
theorem axisBoostPolynomialOp_pow_natDegree_le (n t : ℕ) (ρ : ℝ) (p : ℂ[X]) (k : ℕ) :
    (((axisBoostPolynomialOp n t ρ ^ k : ℂ[X] →ₗ[ℂ] ℂ[X]) p)).natDegree ≤
      p.natDegree + k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Module.End.mul_apply]
    have h := axisBoostPolynomialOp_natDegree_le n t ρ
      ((axisBoostPolynomialOp n t ρ ^ k : ℂ[X] →ₗ[ℂ] ℂ[X]) p)
    omega

end SpinSummability.GrowingCut
