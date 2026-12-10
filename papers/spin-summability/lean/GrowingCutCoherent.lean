import GrowingCutSpinor
import GrowingCutMobius
import GrowingCutLong

/-! Coherent magnetic components and the wedge in the boost-axis chart. -/
namespace SpinSummability.GrowingCut

open Real Set

/-- Components of the coherent symmetric tensor in the normalized
magnetic basis for doubled spin `n`. -/
noncomputable def coherentComponents (n : ℕ) (z : Spinor) (t : ℕ) : ℂ :=
  (↑(Real.sqrt (n.choose t)) : ℂ) * spinorMonomial n t z

theorem coherentComponents_weights (n : ℕ) (z : Spinor) (t : ℕ)
    (hz : spinorSize z = 1) :
    ‖coherentComponents n z t‖^2 = poleMass n t (‖z.1‖^2) := by
  have hz' : ‖z.2‖^2 = 1-‖z.1‖^2 := by unfold spinorSize at hz; linarith
  unfold coherentComponents spinorMonomial poleMass
  simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    norm_pow, mul_pow]
  rw [Real.sq_sqrt (Nat.cast_nonneg _), ← pow_mul, ← pow_mul, Nat.mul_comm t 2,
    Nat.mul_comm (n-t) 2, pow_mul, pow_mul, hz']
  ring

theorem spinor_pole_mem (z : Spinor) (hz : spinorSize z = 1) :
    ‖z.1‖^2 ∈ Icc (0 : ℝ) 1 := by
  unfold spinorSize at hz
  exact ⟨sq_nonneg _, by linarith [sq_nonneg ‖z.2‖]⟩

/-- Swapping the two coordinates reverses the diagonal axis boost. -/
theorem axisBoost_pole_exchange (r : ℝ) (z : Spinor) :
    Prod.swap (axisBoost r z) = axisBoost (-r) (Prod.swap z) := by
  unfold axisBoost
  simp [neg_neg]

/-- In the chart the two edge modes are related by reflecting the projective
radial coordinate and reversing the boost. This identity alone does not
say that a reversal preserves the modulus of a fixed mode. -/
theorem chartBoostDiagonal_pole_exchange (n t : ℕ) (ht : t ≤ n) (ρ r : ℝ) :
    chartBoostDiagonal n (n-t) ρ (-r) = chartBoostDiagonal n t ρ r := by
  have ht' : n-t ≤ n := Nat.sub_le _ _
  have hn : n-(n-t) = t := by omega
  have hchoose := Nat.choose_symm ht
  rw [chartBoostDiagonal_eq n (n-t) ht', chartBoostDiagonal_eq n t ht]
  unfold normalizedProjectiveDiagonal
  rw [hchoose, mul_assoc, mul_assoc]
  apply congrArg (fun w : ℂ => (↑(((n+1)*n.choose t : ℕ) : ℝ) : ℂ) * w)
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
  let F := fun x : ℝ => (↑(Real.exp (-(((n-t : ℕ) : ℝ)+1)*(-r))) : ℂ) *
    (↑(projectiveDensity n (n-t) (-r) x) *
      unitPhase ρ (Real.exp (-r) * boostDenominator (-r) x))
  have hf : (∫ x in (0 : ℝ)..1, F (1-x)) = ∫ x in (0 : ℝ)..1, F x := by
    rw [intervalIntegral.integral_comp_sub_left]
    norm_num
  change (∫ x in (0 : ℝ)..1, F x) = _
  rw [← hf]
  apply intervalIntegral.integral_congr
  intro x hx
  rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hx
  have hD : 0 ≤ boostDenominator r x := (boostDenominator_pos r hx).le
  have hflip : boostDenominator (-r) (1-x) = Real.exp (2*r) * boostDenominator r x := by
    unfold boostDenominator
    rw [show -2*(-r) = 2*r by ring]
    have hh := Real.exp_add (2*r) (-2*r)
    rw [show 2*r + -2*r = 0 by ring, Real.exp_zero] at hh
    linear_combination x * hh
  have hsize : Real.exp (-r)* (Real.exp (2*r)*boostDenominator r x) =
      Real.exp r*boostDenominator r x := by
    rw [← mul_assoc, ← Real.exp_add, show -r+2*r=r by ring]
  have hscale :
      Real.exp (-(((n-t : ℕ) : ℝ)+1)*(-r)) *
        (Real.exp (2*r))^(-1-(n : ℝ)/2) = Real.exp (-((t : ℝ)+1)*r) := by
    rw [← Real.exp_mul, ← Real.exp_add, Nat.cast_sub ht]
    congr 1
    ring
  dsimp only [F, projectiveDensity]
  rw [hflip, hsize, hn, show 1-(1-x)=x by ring, Real.mul_rpow (Real.exp_nonneg _) hD]
  simp only [Complex.ofReal_mul]
  calc
    _ = (↑(Real.exp (-(((n-t : ℕ) : ℝ)+1)*(-r))) : ℂ) *
          ↑((Real.exp (2*r))^(-1-(n : ℝ)/2)) *
          ↑(x^t) * ↑((1-x)^(n-t)) *
          ↑((boostDenominator r x)^(-1-(n : ℝ)/2)) *
          unitPhase ρ (Real.exp r*boostDenominator r x) := by ac_rfl
    _ = _ := by rw [← Complex.ofReal_mul, hscale]; ac_rfl

theorem chartBoostDiagonal_gammaZero (n t : ℕ) (ht : t ≤ n) (r : ℝ) :
    chartBoostDiagonal n t 0 r =
      (↑((((n+1)*n.choose t : ℕ) : ℝ) * ∫ x in (0 : ℝ)..1, axisPositiveDensity n t r x) : ℂ) := by
  have hphase (x : ℝ) : unitPhase 0 x = 1 := by simp [unitPhase]
  rw [chartBoostDiagonal_eq n t ht]
  unfold normalizedProjectiveDiagonal axisPositiveDensity
  simp only [hphase, mul_one, Complex.ofReal_mul, ← intervalIntegral.integral_ofReal]
  rw [intervalIntegral.integral_const_mul, mul_assoc]

theorem chartBoostDiagonal_gammaZero_inverse (n t : ℕ) (ht : t ≤ n) (r : ℝ) :
    chartBoostDiagonal n t 0 (-r) = chartBoostDiagonal n t 0 r := by
  rw [chartBoostDiagonal_gammaZero n t ht, chartBoostDiagonal_gammaZero n t ht,
    axisPositive_integral_inverse n t ht]

theorem chartBoostDiagonal_le_gammaZero (n t : ℕ) (ht : t ≤ n) (ρ r : ℝ) :
    ‖chartBoostDiagonal n t ρ r‖ ≤ ‖chartBoostDiagonal n t 0 r‖ := by
  let N : ℝ := ((n+1)*n.choose t : ℕ)
  have hn : 0 ≤ N := Nat.cast_nonneg _
  have hpos : 0 ≤ (∫ x in (0 : ℝ)..1, projectiveDensity n t r x) :=
    intervalIntegral.integral_nonneg (by norm_num) (fun _ hx => projectiveDensity_nonneg n t r hx)
  have hphase := projective_diagonal_norm_le n t r
    (fun x => unitPhase ρ (Real.exp r*boostDenominator r x))
    (fun x _ => norm_unitPhase _ _)
  rw [chartBoostDiagonal_eq n t ht, chartBoostDiagonal_gammaZero n t ht]
  unfold normalizedProjectiveDiagonal axisPositiveDensity
  rw [intervalIntegral.integral_const_mul]
  change ‖(↑N : ℂ) * _ * _‖ ≤ ‖(↑(N * _) : ℂ)‖
  simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg hn,
    Real.norm_of_nonneg (Real.exp_nonneg _),
    Real.norm_of_nonneg (mul_nonneg hn (mul_nonneg (Real.exp_nonneg _) hpos))]
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_left hphase (mul_nonneg hn (Real.exp_nonneg _))

/-- Coherent wedge in a frame in which the relative boost is diagonal. -/
noncomputable def coherentAxisWedge (n : ℕ) (ρ r : ℝ) (outgoing incoming : Spinor) : ℂ :=
  magneticPairing n (fun t => chartBoostDiagonal n t ρ r)
    (coherentComponents n outgoing) (coherentComponents n incoming)

/-- The long wedge splits into separate endpoint factors. The gamma-zero
comparison and chart substitution handle the magnetic modes near either pole. -/
theorem coherentAxisWedge_long_le (n : ℕ) (ρ : ℝ) {a r : ℝ}
    (ha : 0 ≤ a) (ha' : a < 1) (hr : Real.log 24 ≤ r)
    (outgoing incoming : Spinor)
    (ho : spinorSize outgoing = 1) (hi : spinorSize incoming = 1)
    :
    ‖coherentAxisWedge n ρ r outgoing incoming‖ ≤
      ((4/(1-a))*Real.exp (-a*r)) *
        endpointBound n (‖outgoing.1‖^2) (12*Real.exp (-r)) *
        endpointBound n (‖incoming.1‖^2) (12*Real.exp (-r)) := by
  have hq := longDamping_mem r hr
  apply magneticPairing_le n _ _ _
    (mul_nonneg (div_nonneg (by norm_num) (sub_nonneg.mpr ha'.le)) (Real.exp_nonneg _))
    (spinor_pole_mem outgoing ho)
    (spinor_pole_mem incoming hi) ⟨hq.1,hq.2.trans (by norm_num)⟩
  · intro t ht
    have ht' : t ≤ n := by have := Finset.mem_range.mp ht; omega
    rcases le_total t (n-t) with hlow | hhigh
    · rw [min_eq_left hlow]
      exact chartBoostDiagonal_long_le n t (by omega) ρ ha ha' hr
    · rw [min_eq_right hhigh]
      refine (chartBoostDiagonal_le_gammaZero n t ht' ρ r).trans ?_
      rw [← chartBoostDiagonal_pole_exchange n t ht',
        chartBoostDiagonal_gammaZero_inverse n (n-t) (Nat.sub_le _ _) r]
      exact chartBoostDiagonal_long_le n (n-t) (by omega) 0 ha ha' hr
  · exact fun t _ => coherentComponents_weights n outgoing t ho
  · exact fun t _ => coherentComponents_weights n incoming t hi

end SpinSummability.GrowingCut
