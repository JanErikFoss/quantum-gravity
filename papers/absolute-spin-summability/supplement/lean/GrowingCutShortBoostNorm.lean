import GrowingCutShortBoostPolynomial

/-!
# Weighted polynomial norms at the coherent pole

The t=0 state has normalized radial weight (n+1)(1−x)^n. Rescaling
x by n+2 gives uniform moments of every fixed order, so polynomials
with bounded coefficients in that rescaled coordinate have uniformly
bounded norms.
-/
namespace SpinSummability.GrowingCut
open Complex Polynomial Set MeasureTheory intervalIntegral

private theorem realBeta_nat (n m : ℕ) :
    (∫ x in (0 : ℝ)..1, x ^ m * (1 - x) ^ n) =
      (m.factorial : ℝ) / ∏ i ∈ Finset.range (m + 1), ((n : ℝ) + 1 + (i : ℝ)) := by
  rw [← beta_integral_real m (b := (n : ℝ) + 1) (by positivity)]
  apply integral_congr
  intro x hx
  dsimp
  rw [show (n : ℝ) + 1 - 1 = (n : ℝ) by ring, Real.rpow_natCast]

/-- Rescaling the pole coordinate by n+2 yields a uniform factorial
bound for each normalized moment, including n=0. -/
theorem poleBoost_scaled_moment_le (n m : ℕ) :
    ((n : ℝ) + 1) * (∫ x in (0 : ℝ)..1, (((n : ℝ) + 2) * x) ^ m * (1 - x) ^ n) ≤
    (m.factorial : ℝ) := by
  let b : ℝ := (n : ℝ) + 1
  have hb : 0 < b := by dsimp [b]; positivity
  let P : ℝ := ∏ i ∈ Finset.range m, (b + (i : ℝ) + 1)
  have hP : (b + 1) ^ m ≤ P := by
    dsimp [P]
    calc
      _ = ∏ _i ∈ Finset.range m, (b + 1) := by rw [Finset.prod_const, Finset.card_range]
      _ ≤ _ := Finset.prod_le_prod (fun _ _ => by positivity)
        (fun i _ => by linarith [Nat.cast_nonneg (α := ℝ) i])
  have hPpos : 0 < P := (pow_pos (by positivity : 0 < b + 1) _).trans_le hP
  simp_rw [mul_pow, mul_assoc ((↑n + 2 : ℝ) ^ m)]
  rw [intervalIntegral.integral_const_mul, realBeta_nat, Finset.prod_range_succ']
  change b * (((n : ℝ) + 2) ^ m * ((m.factorial : ℝ) /
    ((∏ i ∈ Finset.range m, (b + ((i + 1 : ℕ) : ℝ))) * (b + ((0 : ℕ) : ℝ))))) ≤ _
  simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, add_zero, ← add_assoc]
  change b * (((n : ℝ) + 2) ^ m * ((m.factorial : ℝ) / (P * b))) ≤ _
  have heq : (n : ℝ) + 2 = b + 1 := by dsimp [b]; ring
  rw [heq]
  calc
    _ = (m.factorial : ℝ) * ((b + 1) ^ m / P) := by field_simp
    _ ≤ (m.factorial : ℝ) * 1 :=
      mul_le_mul_of_nonneg_left ((div_le_one hPpos).2 hP) (by positivity)
    _ = _ := mul_one _

/-- A polynomial whose kth coefficient costs at most A B^k is
controlled on the nonnegative axis by a fixed power of Bx. -/
theorem norm_eval_le_scaled_degree (p : ℂ[X]) (d : ℕ) (hd : p.natDegree ≤ d)
    (A B x : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B) (hx : 0 ≤ x)
    (hcoeff : ∀ k, ‖p.coeff k‖ ≤ A * B ^ k) :
    ‖p.eval (x : ℂ)‖ ≤ A * ((d : ℝ) + 1) * (1 + (B * x) ^ d) := by
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le hd)]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ k ∈ Finset.range (d + 1), A * (1 + (B * x) ^ d) := by
      apply Finset.sum_le_sum
      intro k hk
      have hkd : k ≤ d := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
      have hy : 0 ≤ B * x := mul_nonneg hB hx
      have hp : (B * x) ^ k ≤ 1 + (B * x) ^ d := by
        rcases le_or_gt (B * x) 1 with h | h
        · exact (pow_le_one₀ hy h).trans (le_add_of_nonneg_right (pow_nonneg hy _))
        · exact (pow_le_pow_right₀ h.le hkd).trans (le_add_of_nonneg_left zero_le_one)
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hx]
      calc
        _ ≤ (A * B ^ k) * x ^ k := mul_le_mul_of_nonneg_right (hcoeff k) (by positivity)
        _ = A * (B * x) ^ k := by rw [mul_pow, mul_assoc]
        _ ≤ _ := mul_le_mul_of_nonneg_left hp hA
    _ = _ := by simp [Finset.sum_const, nsmul_eq_mul, mul_left_comm, mul_assoc]

/-- Normalized radial squared norm of a polynomial times the pole
monomial. The bound has no n dependence. -/
theorem poleBoost_polynomial_sq_norm_le (p : ℂ[X]) (d n : ℕ) (hd : p.natDegree ≤ d)
    (A : ℝ) (hA : 0 ≤ A)
    (hcoeff : ∀ k, ‖p.coeff k‖ ≤ A * ((n : ℝ) + 2) ^ k) :
    ((n : ℝ) + 1) * (∫ x in (0 : ℝ)..1, ‖p.eval (x : ℂ)‖ ^ 2 * (1 - x) ^ n) ≤
      2 * (A * ((d : ℝ) + 1)) ^ 2 * (1 + ((2 * d).factorial : ℝ)) := by
  let B : ℝ := (n : ℝ) + 2
  let F : ℝ := 2 * (A * ((d : ℝ) + 1)) ^ 2
  let w (x : ℝ) := (1 - x) ^ n
  have hF : 0 ≤ F := by dsimp [F]; positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hw (x : ℝ) (hx : x ∈ Icc 0 1) : 0 ≤ w x := pow_nonneg (sub_nonneg.2 hx.2) _
  have hp : Continuous (fun x : ℝ => ‖p.eval (x : ℂ)‖ ^ 2 * w x) :=
    ((p.continuous.comp Complex.continuous_ofReal).norm.pow _).mul
      ((continuous_const.sub continuous_id).pow _)
  have hq : Continuous (fun x : ℝ => F * ((B * x) ^ 0 * w x + (B * x) ^ (2 * d) * w x)) := by
    dsimp [w]
    fun_prop
  have he : ∀ x ∈ Icc (0 : ℝ) 1, ‖p.eval (x : ℂ)‖ ^ 2 * w x ≤
      F * ((B * x) ^ 0 * w x + (B * x) ^ (2 * d) * w x) := by
    intro x hx
    have hb := norm_eval_le_scaled_degree p d hd A B x hA hB hx.1 hcoeff
    apply (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hb 2) (hw x hx)).trans
    rw [pow_zero, show (B * x) ^ (2 * d) = ((B * x) ^ d) ^ 2 by rw [Nat.mul_comm, pow_mul],
      ← add_mul, ← mul_assoc, mul_pow]
    apply mul_le_mul_of_nonneg_right _ (hw x hx)
    dsimp [F]
    nlinarith [mul_nonneg (sq_nonneg (A * ((d : ℝ) + 1))) (sq_nonneg ((B * x) ^ d - 1))]
  have hi (k : ℕ) : IntervalIntegrable (fun x : ℝ => (B * x) ^ k * w x) volume 0 1 := by
    apply Continuous.intervalIntegrable
    dsimp [w]
    fun_prop
  calc
    _ ≤ ((n : ℝ) + 1) * (∫ x in (0 : ℝ)..1, F *
        ((B * x) ^ 0 * w x + (B * x) ^ (2 * d) * w x)) :=
      mul_le_mul_of_nonneg_left
        (integral_mono_on (by norm_num) (hp.intervalIntegrable _ _) (hq.intervalIntegrable _ _) he)
        (by positivity)
    _ = F * (((n : ℝ) + 1) * (∫ x in (0 : ℝ)..1, (B * x) ^ 0 * w x) +
        ((n : ℝ) + 1) * (∫ x in (0 : ℝ)..1, (B * x) ^ (2 * d) * w x)) := by
      rw [intervalIntegral.integral_const_mul, integral_add (hi 0) (hi (2 * d))]
      ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ hF
      exact add_le_add (by simpa using poleBoost_scaled_moment_le n 0)
        (poleBoost_scaled_moment_le n (2 * d))

/-- The longitudinal boost with its exact scalar pole mean removed. -/
noncomputable def centeredPoleBoostOp (n : ℕ) (ρ : ℝ) : ℂ[X] →ₗ[ℂ] ℂ[X] :=
  axisBoostPolynomialOp n 0 ρ -
    ((↑(ρ * (1 - 2 * minimalBoostCenter n 0)) : ℂ) * I) • LinearMap.id

private noncomputable def poleBoostSlope (n : ℕ) (ρ : ℝ) : ℂ :=
  (n : ℂ) + 2 - 2 * (ρ : ℂ) * I

private theorem centeredPoleBoostOp_apply (n : ℕ) (ρ : ℝ) (p : ℂ[X]) :
    centeredPoleBoostOp n ρ p =
      C (poleBoostSlope n ρ) * (X * p) -
        C (poleBoostSlope n ρ / ((n : ℂ) + 2)) * p +
      C 2 * (X * (X * p.derivative)) - C 2 * (X * p.derivative) := by
  have hm : minimalBoostMultiplier n 0 ρ 0 =
      ((↑(ρ * (1 - 2 * minimalBoostCenter n 0)) : ℂ) * I) -
        poleBoostSlope n ρ / ((n : ℂ) + 2) := by
    rw [minimalBoostMultiplier_centered]
    simp only [Complex.ofReal_neg, minimalBoostCenter, Nat.cast_zero, zero_add,
      mul_neg, sub_eq_add_neg, poleBoostSlope, div_eq_mul_inv]
    push_cast
    ring
  unfold centeredPoleBoostOp
  simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, Polynomial.smul_eq_C_mul]
  change (axisBoostPotential n 0 ρ * p + axisBoostTransport * p.derivative) - _ = _
  unfold axisBoostPotential axisBoostTransport
  rw [hm, map_sub]
  unfold poleBoostSlope
  ring

theorem centeredPoleBoostOp_coeff_zero (n : ℕ) (ρ : ℝ) (p : ℂ[X]) :
    (centeredPoleBoostOp n ρ p).coeff 0 =
      -(poleBoostSlope n ρ / ((n : ℂ) + 2)) * p.coeff 0 := by
  rw [centeredPoleBoostOp_apply]
  simp

theorem centeredPoleBoostOp_coeff_succ (n : ℕ) (ρ : ℝ) (p : ℂ[X]) (k : ℕ) :
    (centeredPoleBoostOp n ρ p).coeff (k + 1) =
      (poleBoostSlope n ρ + 2 * (k : ℂ)) * p.coeff k -
      (poleBoostSlope n ρ / ((n : ℂ) + 2) + 2 * ((k : ℂ) + 1)) * p.coeff (k + 1) := by
  rw [centeredPoleBoostOp_apply]
  cases k with
  | zero => simp [coeff_X_mul, coeff_derivative]; ring
  | succ k => simp [coeff_X_mul, coeff_derivative, Nat.cast_add, Nat.cast_one]; ring

private theorem centeredPoleBoostOp_natDegree_le (n : ℕ) (ρ : ℝ) (p : ℂ[X]) :
    (centeredPoleBoostOp n ρ p).natDegree ≤ p.natDegree + 1 := by
  unfold centeredPoleBoostOp
  simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply]
  apply (natDegree_sub_le _ _).trans
  apply max_le (axisBoostPolynomialOp_natDegree_le n 0 ρ p)
  exact (natDegree_smul_le _ _).trans (Nat.le_succ _)

private theorem poleBoostSlope_norm_le (n : ℕ) (γ : ℝ) :
    ‖poleBoostSlope n (γ * n / 2)‖ ≤ ((n : ℝ) + 2) * (1 + |γ|) := by
  let B : ℝ := (n : ℝ) + 2
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have h : poleBoostSlope n (γ * n / 2) = (B : ℂ) - (γ : ℂ) * (n : ℂ) * I := by
    unfold poleBoostSlope B
    push_cast
    ring
  rw [h]
  apply (norm_sub_le _ _).trans
  simp only [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg hB,
    Real.norm_eq_abs, Complex.norm_natCast]
  nlinarith [mul_nonneg (abs_nonneg γ) (show 0 ≤ B - n by dsimp [B]; linarith)]

private theorem poleBoost_step_coeff (n d : ℕ) (γ A : ℝ) (hA : 0 ≤ A)
    (p : ℂ[X]) (hd : p.natDegree ≤ d)
    (hp : ∀ i, ‖p.coeff i‖ ≤ A * ((n : ℝ) + 2) ^ i) (i : ℕ) :
    ‖(centeredPoleBoostOp n (γ * n / 2) p).coeff i‖ ≤
      (A * (2 * (1 + |γ| + 2 * ((d : ℝ) + 1)))) * ((n : ℝ) + 2) ^ i := by
  let B : ℝ := (n : ℝ) + 2
  let K : ℝ := 1 + |γ|
  let H : ℝ := K + 2 * ((d : ℝ) + 1)
  let G : ℂ := poleBoostSlope n (γ * n / 2)
  have hB : 1 ≤ B := by dsimp [B]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hKH : K ≤ H := by dsimp [H]; linarith [Nat.cast_nonneg (α := ℝ) d]
  have hH := hK.trans hKH
  have hG : ‖G‖ ≤ B * K := poleBoostSlope_norm_le n γ
  have hGdiv : ‖G / ((n : ℂ) + 2)‖ ≤ K := by
    rw [norm_div, show (n : ℂ) + 2 = (B : ℂ) by simp [B], Complex.norm_real,
      Real.norm_of_nonneg (by linarith : 0 ≤ B)]
    exact (div_le_iff₀ (by linarith : 0 < B)).2 (by simpa [mul_comm] using hG)
  change _ ≤ A * (2 * H) * B ^ i
  by_cases hi : i ≤ d + 1
  · cases i with
    | zero =>
      rw [centeredPoleBoostOp_coeff_zero, norm_mul, norm_neg, pow_zero, mul_one]
      calc
        _ ≤ K * A := mul_le_mul hGdiv (by simpa using hp 0) (norm_nonneg _) hK
        _ ≤ _ := by nlinarith [mul_nonneg hA (sub_nonneg.mpr hKH), mul_nonneg hA hH]
    | succ k =>
      have hk : (k : ℝ) + 1 ≤ (d : ℝ) + 1 := by exact_mod_cast hi
      rw [centeredPoleBoostOp_coeff_succ]
      have hfirst : ‖G + 2 * (k : ℂ)‖ ≤ B * H := by
        refine (norm_add_le _ _).trans ?_
        simp only [norm_mul, Complex.norm_natCast, Complex.norm_ofNat]
        have hz : 0 ≤ (k : ℝ) := by positivity
        nlinarith [mul_nonneg (sub_nonneg.mpr hB) hz,
          mul_nonneg (by linarith : 0 ≤ B) (show 0 ≤ (d : ℝ) + 1 - k by linarith)]
      have hsecond : ‖G / ((n : ℂ) + 2) + 2 * ((k : ℂ) + 1)‖ ≤ H := by
        refine (norm_add_le _ _).trans ?_
        have e : ‖(2 : ℂ) * ((k : ℂ) + 1)‖ = 2 * ((k : ℝ) + 1) := by
          rw [norm_mul, show (k : ℂ) + 1 = (↑(k + 1 : ℕ) : ℂ) by simp, Complex.norm_natCast]
          simp
        rw [e]
        dsimp [H]
        linarith
      refine (norm_sub_le _ _).trans ?_
      simp only [norm_mul]
      calc
        _ ≤ (B * H) * (A * B ^ k) + H * (A * B ^ (k + 1)) :=
          add_le_add (mul_le_mul hfirst (hp k) (norm_nonneg _) (by positivity))
            (mul_le_mul hsecond (hp (k + 1)) (norm_nonneg _) hH)
        _ = _ := by rw [pow_succ]; ring
  · rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt
      ((centeredPoleBoostOp_natDegree_le n _ p).trans (Nat.succ_le_succ hd)) (Nat.lt_of_not_ge hi))]
    simp only [norm_zero]
    positivity

private noncomputable def poleBoostBudget (γ : ℝ) : ℕ → ℝ
  | 0 => 1
  | k + 1 => poleBoostBudget γ k * (2 * (1 + |γ| + 2 * ((k : ℝ) + 1)))

private theorem poleBoostBudget_nonneg (γ : ℝ) (k : ℕ) : 0 ≤ poleBoostBudget γ k := by
  induction k with
  | zero => simp [poleBoostBudget]
  | succ k ih => simp only [poleBoostBudget]; positivity

/-- At the highest-weight pole, every fixed-order centered longitudinal
boost moment is bounded independently of spin. -/
theorem centeredPoleBoost_sq_norm_uniform (γ : ℝ) (k : ℕ) :
    ∃ C : ℝ, ∀ n : ℕ,
      let p := ((centeredPoleBoostOp n (γ * n / 2) ^ k : ℂ[X] →ₗ[ℂ] ℂ[X]) 1)
      ((n : ℝ) + 1) * (∫ x in (0 : ℝ)..1, ‖p.eval (x : ℂ)‖ ^ 2 * (1 - x) ^ n) ≤ C := by
  refine ⟨2 * (poleBoostBudget γ k * ((k : ℝ) + 1)) ^ 2 * (1 + ((2 * k).factorial : ℝ)), ?_⟩
  intro n
  have hb (m : ℕ) :
      let p := ((centeredPoleBoostOp n (γ * n / 2) ^ m : ℂ[X] →ₗ[ℂ] ℂ[X]) 1)
      p.natDegree ≤ m ∧ ∀ i, ‖p.coeff i‖ ≤ poleBoostBudget γ m * ((n : ℝ) + 2) ^ i := by
    induction m with
    | zero =>
      simp only [pow_zero, Module.End.one_apply, natDegree_one, le_refl, true_and, poleBoostBudget]
      intro i
      cases i with
      | zero => simp
      | succ i => simp [coeff_one]; positivity
    | succ m ih =>
      dsimp only at ih ⊢
      rw [pow_succ', Module.End.mul_apply]
      exact ⟨(centeredPoleBoostOp_natDegree_le n _ _).trans (Nat.succ_le_succ ih.1),
        poleBoost_step_coeff n m γ _ (poleBoostBudget_nonneg γ m) _ ih.1 ih.2⟩
  exact poleBoost_polynomial_sq_norm_le _ k n (hb k).1 _ (poleBoostBudget_nonneg γ k) (hb k).2

private noncomputable def polePhaseRate (n : ℕ) (ρ : ℝ) : ℂ :=
  (↑(ρ * (1 - 2 * minimalBoostCenter n 0)) : ℂ) * I

private noncomputable def centeredPoleWave (n : ℕ) (ρ : ℝ) (p : ℂ[X])
    (z : Spinor) (r : ℝ) : ℂ :=
  Complex.exp (-(r : ℂ) * polePhaseRate n ρ) *
    homogeneousBoostPolynomial n 0 ρ p (axisBoost r z)

private theorem centeredPoleWave_hasDerivAt (n : ℕ) (ρ : ℝ) (p : ℂ[X])
    (z : Spinor) (hz : 0 < spinorSize z) (r : ℝ) :
    HasDerivAt (centeredPoleWave n ρ p z)
      (centeredPoleWave n ρ (centeredPoleBoostOp n ρ p) z r) r := by
  have hf := homogeneousBoostPolynomial_hasDerivAt_axisBoost n 0 (Nat.zero_le n) ρ r p z hz
  have hg := ((((hasDerivAt_id r).ofReal_comp).neg).mul_const (polePhaseRate n ρ)).cexp
  convert hg.mul hf using 1
  simp only [centeredPoleWave, centeredPoleBoostOp, LinearMap.sub_apply, LinearMap.smul_apply,
    LinearMap.id_apply, homogeneousBoostPolynomial, eval_sub, eval_smul, smul_eq_mul,
    id_eq, Pi.neg_apply, Complex.ofReal_one, neg_mul, one_mul, polePhaseRate]
  ring

private theorem iteratedDeriv_centeredPoleWave (n : ℕ) (ρ : ℝ) (p : ℂ[X])
    (z : Spinor) (hz : 0 < spinorSize z) (k : ℕ) :
    iteratedDeriv k (centeredPoleWave n ρ p z) =
      centeredPoleWave n ρ (((centeredPoleBoostOp n ρ ^ k : ℂ[X] →ₗ[ℂ] ℂ[X]) p)) z := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ, ih, pow_succ', Module.End.mul_apply]
    funext r
    exact (centeredPoleWave_hasDerivAt n ρ _ z hz r).deriv

/-- Uniform bound for the actual squared norm of the kth phase-centered
rapidity derivative at the coherent pole. The azimuth is arbitrary
because the longitudinal evolution preserves the magnetic label. -/
theorem centeredPoleBoost_physical_sq_norm_uniform (γ : ℝ) (k : ℕ) :
    ∃ C : ℝ, ∀ (n : ℕ) (θ : ℝ),
      ((n : ℝ) + 1) * (∫ x in (0 : ℝ)..1,
        ‖iteratedDeriv k (fun r : ℝ =>
          Complex.exp (-(r : ℂ) * ((↑((γ * n / 2) * (1 - 2 * minimalBoostCenter n 0)) : ℂ) * I)) *
          homogeneousMonomial n 0 (γ * n / 2) (axisBoost r (chartSpinor x θ))) 0‖ ^ 2) ≤ C := by
  obtain ⟨C, hC⟩ := centeredPoleBoost_sq_norm_uniform γ k
  refine ⟨C, fun n θ => le_trans (le_of_eq ?_) (hC n)⟩
  congr 1
  apply integral_congr
  intro x hx
  rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hx
  let z := chartSpinor x θ
  have hz : spinorSize z = 1 := chartSpinor_size x θ hx
  have hp : 0 < spinorSize z := by rw [hz]; norm_num
  have hs : ‖z.1‖ ^ 2 = x := chartSpinor_first x θ hx.1
  have h₂ : ‖z.2‖ ^ 2 = 1 - x := by unfold spinorSize at hz; linarith
  have hfun : (fun r : ℝ =>
          Complex.exp (-(r : ℂ) * ((↑((γ * n / 2) * (1 - 2 * minimalBoostCenter n 0)) : ℂ) * I)) *
            homogeneousMonomial n 0 (γ * n / 2) (axisBoost r z)) =
      centeredPoleWave n (γ * n / 2) 1 z := by
    funext r
    simp [centeredPoleWave, polePhaseRate, homogeneousBoostPolynomial]
  change ‖iteratedDeriv k _ 0‖ ^ 2 = _
  rw [hfun, iteratedDeriv_centeredPoleWave _ _ _ _ hp]
  have haxis : axisBoost 0 z = z := by simp [axisBoost]
  simp only [centeredPoleWave, Complex.ofReal_zero, neg_zero, zero_mul, Complex.exp_zero, one_mul,
    haxis, homogeneousBoostPolynomial, boostCoordinate, hz, div_one, hs, norm_mul, mul_pow,
    homogeneousMonomial, Real.one_rpow, Complex.ofReal_one, unitPhase, Real.log_one, mul_zero,
    Complex.exp_zero, spinorMonomial, pow_zero, Nat.sub_zero, norm_pow]
  rw [← pow_mul, Nat.mul_comm n 2, pow_mul, h₂]

end SpinSummability.GrowingCut
