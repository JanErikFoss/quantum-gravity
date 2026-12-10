import GrowingCutOffMiddle

/-! The diagonal boost in the two-spinor homogeneous realization.
See Barrett et al., arXiv:0907.2440, Eq. (4) and Sec. 2.4. We use the
axis convention with the decaying eigenvalue on the first coordinate. -/
namespace SpinSummability.GrowingCut

open Real Complex

abbrev Spinor := ℂ × ℂ

noncomputable def spinorSize (z : Spinor) : ℝ := ‖z.1‖^2 + ‖z.2‖^2

noncomputable def axisBoost (r : ℝ) (z : Spinor) : Spinor :=
  ((↑(Real.exp (-r/2)) : ℂ)*z.1, (↑(Real.exp (r/2)) : ℂ)*z.2)

noncomputable def spinorMonomial (n t : ℕ) (z : Spinor) : ℂ :=
  z.1^t * z.2^(n-t)

noncomputable def unitPhase (ρ s : ℝ) : ℂ :=
  Complex.exp ((↑(ρ * Real.log s) : ℂ) * I)

theorem norm_unitPhase (ρ s : ℝ) : ‖unitPhase ρ s‖ = 1 := by
  unfold unitPhase
  rw [Complex.norm_exp]
  simp [Complex.mul_re]

theorem boostedSize (r : ℝ) (z : Spinor) (hz : spinorSize z = 1) :
    spinorSize (axisBoost r z) = Real.exp r * boostDenominator r (‖z.1‖^2) := by
  have hz' : ‖z.2‖ ^ 2 = 1-‖z.1‖^2 := by unfold spinorSize at hz; linarith
  have he (u : ℝ) : Real.exp (u/2)^2 = Real.exp u := by
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  unfold axisBoost spinorSize
  simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _), mul_pow]
  rw [show -r/2 = (-r)/2 by ring, he, he, hz']
  unfold boostDenominator
  have h := Real.exp_add r (-2*r)
  rw [show r + -2*r = -r by ring] at h
  rw [h]
  ring

theorem boostedMonomial (n t : ℕ) (ht : t ≤ n) (r : ℝ) (z : Spinor) :
    spinorMonomial n t (axisBoost r z) =
      (↑(Real.exp (((n : ℝ)/2-t)*r)) : ℂ)*spinorMonomial n t z := by
  unfold spinorMonomial axisBoost
  simp only [mul_pow, ← Complex.ofReal_pow]
  rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
  have h : (n-t : ℕ) * (r/2) + (t : ℝ)*(-r/2) = ((n : ℝ)/2-t)*r := by
    rw [Nat.cast_sub ht]
    ring
  calc
    _ = ((↑(Real.exp ((t : ℝ)*(-r/2))) : ℂ) *
          (↑(Real.exp ((n-t : ℕ)*(r/2))) : ℂ)) * (z.1^t * z.2^(n-t)) := by ring
    _ = _ := by rw [← Complex.ofReal_mul, ← Real.exp_add, add_comm, h]

theorem normSq_monomial (n t : ℕ) (z : Spinor) :
    star (spinorMonomial n t z) * spinorMonomial n t z =
      (↑((‖z.1‖^2)^t * (‖z.2‖^2)^(n-t)) : ℂ) := by
  rw [mul_comm]
  change spinorMonomial n t z * (starRingEnd ℂ) (spinorMonomial n t z) = _
  rw [Complex.mul_conj, ← Complex.sq_norm]
  unfold spinorMonomial
  rw [norm_mul, norm_pow, norm_pow, mul_pow, ← pow_mul, ← pow_mul,
    Nat.mul_comm t 2, Nat.mul_comm (n-t) 2, pow_mul, pow_mul]

/-- Lowest-type homogeneous section associated with a magnetic monomial.
The positive real squared norm is used for the complex-power branch. -/
noncomputable def homogeneousMonomial (n t : ℕ) (ρ : ℝ) (z : Spinor) : ℂ :=
  (↑((spinorSize z)^(-1-(n : ℝ)/2)) : ℂ) *
    unitPhase ρ (spinorSize z) * spinorMonomial n t z

theorem projectiveDiagonal_pointwise (n t : ℕ) (ht : t ≤ n) (ρ r : ℝ) (z : Spinor)
    (hz : spinorSize z = 1) :
    star (homogeneousMonomial n t ρ z) *
      homogeneousMonomial n t ρ (axisBoost r z) =
      (↑(Real.exp (-((t : ℝ)+1)*r)) : ℂ) *
        (↑(projectiveDensity n t r (‖z.1‖^2)) : ℂ) *
        unitPhase ρ (Real.exp r * boostDenominator r (‖z.1‖^2)) := by
  have hz' : ‖z.2‖^2 = 1-‖z.1‖^2 := by unfold spinorSize at hz; linarith
  have hD : 0 ≤ boostDenominator r (‖z.1‖^2) :=
    (boostDenominator_pos r ⟨sq_nonneg _,by linarith [sq_nonneg ‖z.2‖]⟩).le
  have he : (Real.exp r)^(-1-(n : ℝ)/2) *
      Real.exp (((n : ℝ)/2-t)*r) = Real.exp (-((t : ℝ)+1)*r) := by
    rw [← Real.exp_mul, ← Real.exp_add]
    congr 1
    ring
  unfold homogeneousMonomial
  rw [hz, boostedSize r z hz, boostedMonomial n t ht r z,
    Real.mul_rpow (Real.exp_nonneg r) hD]
  have h1 : unitPhase ρ 1 = 1 := by simp [unitPhase]
  simp only [Real.one_rpow, Complex.ofReal_one, h1, one_mul, Complex.ofReal_mul]
  unfold projectiveDensity
  simp only [Complex.ofReal_mul]
  calc
    _ = ((↑((Real.exp r)^(-1-(n : ℝ)/2)) : ℂ)*↑(Real.exp (((n : ℝ)/2-t)*r))) *
        (star (spinorMonomial n t z) * spinorMonomial n t z) *
        ↑((boostDenominator r (‖z.1‖^2))^(-1-(n : ℝ)/2)) *
        unitPhase ρ (Real.exp r*boostDenominator r (‖z.1‖^2)) := by ac_rfl
    _ = _ := by
      rw [← Complex.ofReal_mul, he, normSq_monomial, hz']
      simp only [Complex.ofReal_mul]
      ac_rfl


section Chart
open MeasureTheory Set intervalIntegral

/-- Unit spinor over the projective radial and azimuth coordinates.
The suffix r on the boost denotes rapidity, while θ is azimuth / 2π. -/
noncomputable def chartSpinor (x θ : ℝ) : Spinor :=
  ((↑(Real.sqrt x) : ℂ) * Complex.exp ((↑(2*Real.pi*θ) : ℂ)*I),
    (↑(Real.sqrt (1-x)) : ℂ))

theorem chartSpinor_first (x θ : ℝ) (hx : 0 ≤ x) :
    ‖(chartSpinor x θ).1‖^2 = x := by
  have he : ‖Complex.exp ((↑(2*Real.pi*θ) : ℂ)*I)‖ = 1 := by
    rw [Complex.norm_exp]
    simp [Complex.mul_re]
  change ‖(↑(Real.sqrt x) : ℂ) * Complex.exp ((↑(2*Real.pi*θ) : ℂ)*I)‖^2 = x
  rw [norm_mul, he, mul_one, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg x),
    Real.sq_sqrt hx]

theorem chartSpinor_size (x θ : ℝ) (hx : x ∈ Icc 0 1) :
    spinorSize (chartSpinor x θ) = 1 := by
  unfold spinorSize
  rw [chartSpinor_first x θ hx.1]
  change x + ‖(↑(Real.sqrt (1-x)) : ℂ)‖^2 = 1
  rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    Real.sq_sqrt (sub_nonneg.mpr hx.2)]
  ring

/-- The diagonal coefficient in the projective chart with normalized
angular measure dx dθ. -/
noncomputable def chartBoostDiagonal (n t : ℕ) (ρ r : ℝ) : ℂ :=
  (↑(((n+1)*n.choose t : ℕ) : ℝ) : ℂ) *
  ∫ x in (0 : ℝ)..1, ∫ θ in (0 : ℝ)..1,
    star (homogeneousMonomial n t ρ (chartSpinor x θ)) *
    homogeneousMonomial n t ρ (axisBoost r (chartSpinor x θ))

/-- The azimuth cancels on the diagonal. Thus the scalar beta formula
is obtained from the spinor monomial and the diagonal boost action. -/
theorem chartBoostDiagonal_eq (n t : ℕ) (ht : t ≤ n) (ρ r : ℝ) :
    chartBoostDiagonal n t ρ r = normalizedProjectiveDiagonal n t r
      (fun x => unitPhase ρ (Real.exp r * boostDenominator r x)) := by
  unfold chartBoostDiagonal normalizedProjectiveDiagonal
  rw [mul_assoc]
  apply congrArg (fun w : ℂ => (↑(((n+1)*n.choose t : ℕ) : ℝ) : ℂ) * w)
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro x hx
  rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hx
  have he (θ : ℝ) := projectiveDiagonal_pointwise n t ht ρ r (chartSpinor x θ)
    (chartSpinor_size x θ hx)
  simp_rw [he, chartSpinor_first x _ hx.1]
  simp [mul_assoc]

/-- Uniform long-boost bound for the projective-chart coefficient
when the smaller magnetic label is placed on the first coordinate. -/
theorem chartBoostDiagonal_long_le (n t : ℕ) (ht : 2*t ≤ n) (ρ : ℝ) {a r : ℝ}
    (ha : 0 ≤ a) (ha' : a < 1) (hr : Real.log 24 ≤ r) :
    ‖chartBoostDiagonal n t ρ r‖ ≤
      ((4/(1-a))*Real.exp (-a*r))*(12*Real.exp (-r))^t := by
  rw [chartBoostDiagonal_eq n t (by omega)]
  exact longProjectiveDiagonal_radial_bound n t ht ha ha' hr _ (fun x _ => norm_unitPhase _ _)

/-- The projective chart gives an identity diagonal at zero rapidity.
This verifies the binomial normalization for every magnetic label. -/
theorem chartBoostDiagonal_at_zero (n t : ℕ) (ht : t ≤ n) (ρ : ℝ) :
    chartBoostDiagonal n t ρ 0 = 1 := by
  have hsub : (t : ℝ) ≤ n := by exact_mod_cast ht
  have hb : 0 < (n : ℝ)-t+1 := by linarith
  have hd (x : ℝ) : boostDenominator 0 x = 1 := by
    unfold boostDenominator
    simp
  have hp (x : ℝ) (hx : x ∈ Icc 0 1) :
      projectiveDensity n t 0 x = x^t * (1-x)^((n : ℝ)-t+1-1) := by
    unfold projectiveDensity
    rw [hd, one_rpow, mul_one, add_sub_cancel_right, ← Nat.cast_sub ht, rpow_natCast]
  rw [chartBoostDiagonal_eq n t ht]
  unfold normalizedProjectiveDiagonal
  simp only [mul_zero, Real.exp_zero, Complex.ofReal_one, mul_one]
  simp_rw [hd, mul_one, unitPhase, Real.log_one, mul_zero, Complex.ofReal_zero,
    zero_mul, Complex.exp_zero, mul_one]
  have he :
      (∫ x in (0 : ℝ)..1, (projectiveDensity n t 0 x : ℂ)) =
        ((t.factorial : ℝ) /
          Finset.prod (Finset.range (t+1)) (fun i : ℕ => n-t+1+(i : ℝ)) : ℝ) := by
    rw [intervalIntegral.integral_ofReal, ← beta_integral_real t hb]
    congr 1
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hx
    exact hp x hx
  have hprod : (∏ i ∈ Finset.range t, (n-t+1+(i : ℝ))) = (n.choose t*t.factorial : ℕ) := by
    have h := Nat.ascFactorial_eq_factorial_mul_choose (n-t) t
    rw [Nat.ascFactorial_eq_prod_range, Nat.sub_add_cancel ht] at h
    have hc := congrArg (fun z : ℕ => (z : ℝ)) h
    push_cast [Nat.cast_sub ht] at hc
    simpa [add_assoc, mul_comm] using hc
  rw [he, Finset.prod_range_succ, hprod]
  have hnt : (n : ℝ)-t+1+t = n+1 := by ring
  rw [hnt]
  push_cast
  have hf : ((t.factorial : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero t
  have hc : ((n.choose t : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (Nat.choose_pos ht).ne'
  have hn : (n : ℂ)+1 ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero n)
  field_simp

private noncomputable def rotateFirst (w : ℂ) (z : Spinor) : Spinor :=
  (w*z.1,z.2)

private theorem homogeneous_rotateFirst (n t : ℕ) (ρ : ℝ) (w : ℂ) (hw : ‖w‖ = 1)
    (z : Spinor) :
    homogeneousMonomial n t ρ (rotateFirst w z) =
      w^t * homogeneousMonomial n t ρ z := by
  have hsize : spinorSize (rotateFirst w z) = spinorSize z := by
    unfold rotateFirst spinorSize
    simp only [norm_mul, hw, one_mul]
  unfold homogeneousMonomial
  rw [hsize]
  unfold spinorMonomial rotateFirst
  simp only [mul_pow]
  ring

private theorem axisBoost_rotateFirst (r : ℝ) (w : ℂ) (z : Spinor) :
    axisBoost r (rotateFirst w z) = rotateFirst w (axisBoost r z) := by
  ext
  · unfold axisBoost rotateFirst
    simp only
    ring
  · rfl

private noncomputable def azimuth (θ : ℝ) : ℂ :=
  Complex.exp ((↑(2*Real.pi*θ) : ℂ)*I)

private theorem azimuth_norm (θ : ℝ) : ‖azimuth θ‖ = 1 := by
  unfold azimuth
  rw [Complex.norm_exp]
  simp [Complex.mul_re]

private theorem chartSpinor_rotateFirst (x θ : ℝ) :
    chartSpinor x θ = rotateFirst (azimuth θ) (chartSpinor x 0) := by
  ext
  · unfold chartSpinor rotateFirst azimuth
    simp only [mul_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one]
    ring
  · rfl

/-- Integration over the normalized azimuth kills distinct magnetic modes.
No regularity in the radial coordinate is needed for this cancellation. -/
theorem chart_axis_off_diagonal (n t u : ℕ) (h : t ≠ u) (ρ r x : ℝ) :
    (∫ θ in (0 : ℝ)..1,
      star (homogeneousMonomial n t ρ (chartSpinor x θ)) *
        homogeneousMonomial n u ρ (axisBoost r (chartSpinor x θ))) = 0 := by
  let c : ℂ := (↑((u : ℤ)-t) : ℂ)*(2*(Real.pi : ℂ)*I)
  have hdiff : (u : ℤ)-t ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast h.symm)
  have hc : c ≠ 0 := by
    unfold c
    have hp : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    exact mul_ne_zero (by exact_mod_cast hdiff)
      (mul_ne_zero (mul_ne_zero (by norm_num) hp) Complex.I_ne_zero)
  have hzero : (∫ θ in (0 : ℝ)..1, Complex.exp (c * θ)) = 0 := by
    have h1 : Complex.exp c = 1 := Complex.exp_int_mul_two_pi_mul_I ((u : ℤ)-t)
    rw [integral_exp_mul_complex hc]
    simp only [Complex.ofReal_one, Complex.ofReal_zero, mul_one, mul_zero,
      h1, Complex.exp_zero, sub_self, zero_div]
  have heq (θ : ℝ) :
      star ((azimuth θ)^t) * (azimuth θ)^u = Complex.exp (c * θ) := by
    suffices hh : (starRingEnd ℂ) ((azimuth θ)^t) * (azimuth θ)^u =
        Complex.exp (c * θ) by exact hh
    rw [map_pow]
    unfold azimuth
    rw [← Complex.exp_conj, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add]
    congr 1
    push_cast
    simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
    unfold c
    push_cast
    ring
  let q := star (homogeneousMonomial n t ρ (chartSpinor x 0)) *
    homogeneousMonomial n u ρ (axisBoost r (chartSpinor x 0))
  have hpoint (θ : ℝ) :
      star (homogeneousMonomial n t ρ (chartSpinor x θ)) *
        homogeneousMonomial n u ρ (axisBoost r (chartSpinor x θ)) =
        q * Complex.exp (c * θ) := by
    rw [chartSpinor_rotateFirst, axisBoost_rotateFirst,
      homogeneous_rotateFirst n t ρ _ (azimuth_norm θ),
      homogeneous_rotateFirst n u ρ _ (azimuth_norm θ), star_mul, ← heq]
    unfold q
    ac_rfl
  simp_rw [hpoint]
  rw [intervalIntegral.integral_const_mul, hzero, mul_zero]

end Chart

end SpinSummability.GrowingCut
