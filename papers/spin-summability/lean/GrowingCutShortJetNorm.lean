import GrowingCutShortJet

/-!
# Uniform weighted norm of spinor jets near the coherent pole

Scaling a jet by (√(n+2))^(a+c) compensates for the factors of the
first coordinate. These estimates use the actual projective radial
weight, without assuming a normalized compact-type basis.
-/
namespace SpinSummability.GrowingCut
open Complex Set intervalIntegral

/-- Loss of first-coordinate size determines the scale of a basis jet. -/
noncomputable def scaledSpinJet (n : ℕ) (q ρ : ℝ) (e : SpinJetPowers) (z : Spinor) : ℂ :=
  (↑((Real.sqrt ((n : ℝ) + 2)) ^ (e.a + e.c)) : ℂ) * spinJet q ρ e z

theorem spinJet_sq_norm_chart (q ρ : ℝ) (e : SpinJetPowers) (x θ : ℝ)
    (hx : x ∈ Icc 0 1) :
    ‖spinJet q ρ e (chartSpinor x θ)‖ ^ 2 = x ^ (e.a + e.c) * (1 - x) ^ (e.b + e.d) := by
  let z := chartSpinor x θ
  have hz : spinorSize z = 1 := chartSpinor_size x θ hx
  have h₁ : ‖z.1‖ ^ 2 = x := chartSpinor_first x θ hx.1
  have h₂ : ‖z.2‖ ^ 2 = 1 - x := by unfold spinorSize at hz; linarith
  change ‖spinJet q ρ e z‖ ^ 2 = _
  simp only [spinJet, spinJetRadial, hz, Real.log_one, mul_zero, Real.exp_zero,
    Complex.ofReal_one, one_mul, norm_mul, norm_unitPhase, spinJetMonomial,
    norm_pow, norm_star, mul_pow, ← pow_mul]
  rw [Nat.mul_comm e.a 2, Nat.mul_comm e.b 2, Nat.mul_comm e.c 2, Nat.mul_comm e.d 2,
    pow_mul, pow_mul, pow_mul, pow_mul, h₁, h₂, pow_add, pow_add]
  ring

theorem scaledSpinJet_sq_norm_chart (n : ℕ) (q ρ : ℝ) (e : SpinJetPowers) (x θ : ℝ)
    (hx : x ∈ Icc 0 1) :
    ‖scaledSpinJet n q ρ e (chartSpinor x θ)‖ ^ 2 =
      (((n : ℝ) + 2) * x) ^ (e.a + e.c) * (1 - x) ^ (e.b + e.d) := by
  unfold scaledSpinJet
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), mul_pow,
    spinJet_sq_norm_chart _ _ _ _ _ hx, ← pow_mul, Nat.mul_comm (e.a + e.c) 2, pow_mul,
    Real.sq_sqrt (by positivity), mul_pow, mul_assoc]

/-- The normalized chart norm is bounded for all n in a fixed jet window.
We only need to know that the exponent of the second coordinate has
dropped by at most W. -/
theorem scaledSpinJet_normalized_sq_norm_le (n W : ℕ) (q ρ : ℝ) (e : SpinJetPowers) (θ : ℝ)
    (hW : n ≤ e.b + e.d + W) :
    ((n : ℝ) + 1) * (∫ x in (0 : ℝ)..1, ‖scaledSpinJet n q ρ e (chartSpinor x θ)‖ ^ 2) ≤
      ((W : ℝ) + 1) ^ (e.a + e.c + 1) * ((e.a + e.c).factorial : ℝ) := by
  let m := e.a + e.c
  let l := e.b + e.d
  let M : ℝ := (W : ℝ) + 1
  have hW' : (n : ℝ) ≤ (l : ℝ) + W := by exact_mod_cast hW
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have h₁ : (n : ℝ) + 1 ≤ M * ((l : ℝ) + 1) := by
    dsimp [M]
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) W) (Nat.cast_nonneg (α := ℝ) l)]
  have h₂ : (n : ℝ) + 2 ≤ M * ((l : ℝ) + 2) := by
    dsimp [M]
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) W) (Nat.cast_nonneg (α := ℝ) l)]
  have heq : (∫ x in (0 : ℝ)..1, ‖scaledSpinJet n q ρ e (chartSpinor x θ)‖ ^ 2) =
      ∫ x in (0 : ℝ)..1, (((n : ℝ) + 2) * x) ^ m * (1 - x) ^ l := by
    apply integral_congr
    intro x hx
    exact scaledSpinJet_sq_norm_chart n q ρ e x θ ((uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)) ▸ hx)
  rw [heq]
  have hi (C : ℝ) : Continuous (fun x : ℝ => (C * x) ^ m * (1 - x) ^ l) := by fun_prop
  have hj : (∫ x in (0 : ℝ)..1, (((n : ℝ) + 2) * x) ^ m * (1 - x) ^ l) ≤
      ∫ x in (0 : ℝ)..1, ((M * ((l : ℝ) + 2)) * x) ^ m * (1 - x) ^ l := by
    apply integral_mono_on (by norm_num) ((hi _).intervalIntegrable _ _)
      ((hi _).intervalIntegrable _ _)
    intro x hx
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (mul_nonneg (by positivity) hx.1) (mul_le_mul_of_nonneg_right h₂ hx.1) _)
      (pow_nonneg (sub_nonneg.mpr hx.2) _)
  have hn0 : 0 ≤ (∫ x in (0 : ℝ)..1, ((M * ((l : ℝ) + 2)) * x) ^ m * (1 - x) ^ l) := by
    apply integral_nonneg (by norm_num)
    intro x hx
    have hx₁ := hx.1
    have hx₂ : 0 ≤ 1 - x := sub_nonneg.mpr hx.2
    positivity
  calc
    _ ≤ (M * ((l : ℝ) + 1)) *
          (∫ x in (0 : ℝ)..1, ((M * ((l : ℝ) + 2)) * x) ^ m * (1 - x) ^ l) :=
      mul_le_mul h₁ hj ((integral_nonneg (by norm_num) fun x hx =>
        mul_nonneg (pow_nonneg (mul_nonneg (by positivity) hx.1) _) (pow_nonneg (sub_nonneg.mpr hx.2) _)))
        (by positivity)
    _ = M ^ (m + 1) * (((l : ℝ) + 1) *
        (∫ x in (0 : ℝ)..1, (((l : ℝ) + 2) * x) ^ m * (1 - x) ^ l)) := by
      simp_rw [mul_assoc M, mul_pow M, mul_assoc (M ^ m)]
      rw [intervalIntegral.integral_const_mul, pow_succ]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (poleBoost_scaled_moment_le l m) (pow_nonneg hM _)

/-- Exponent window for jets reached at a fixed number of generator
applications. The radial depth records the extra conjugate degree. -/
def SpinJetWindow (n k depth : ℕ) (e : SpinJetPowers) : Prop :=
  e.a + e.b = n + depth ∧ e.c + e.d = depth ∧ depth ≤ k ∧ e.a + e.c ≤ 2 * k

theorem SpinJetWindow.initial (n : ℕ) : SpinJetWindow n 0 0 ⟨0,n,0,0⟩ := by
  simp [SpinJetWindow]

theorem SpinJetWindow.mono {n k l d : ℕ} {e : SpinJetPowers}
    (h : SpinJetWindow n k d e) (hk : k ≤ l) : SpinJetWindow n l d e := by
  rcases h with ⟨ha, hb, hd, hc⟩
  exact ⟨ha, hb, hd.trans hk, by omega⟩

theorem SpinJetWindow.normalized_sq_norm_le {n k d : ℕ} {e : SpinJetPowers}
    (h : SpinJetWindow n k d e) (q ρ θ : ℝ) :
    ((n : ℝ) + 1) * (∫ x in (0 : ℝ)..1, ‖scaledSpinJet n q ρ e (chartSpinor x θ)‖ ^ 2) ≤
      (((2 * k : ℕ) : ℝ) + 1) ^ (2 * k + 1) * ((2 * k).factorial : ℝ) := by
  rcases h with ⟨ha, hb, hd, hc⟩
  have hW : n ≤ e.b + e.d + 2 * k := by omega
  refine (scaledSpinJet_normalized_sq_norm_le n (2 * k) q ρ e θ hW).trans ?_
  have hM : 1 ≤ ((2 * k : ℕ) : ℝ) + 1 := le_add_of_nonneg_left (Nat.cast_nonneg _)
  exact mul_le_mul
    (pow_le_pow_right₀ hM (by omega))
    (by exact_mod_cast Nat.factorial_le hc)
    (by positivity) (by positivity)

theorem SpinJetWindow.raise_first_pair {n k d : ℕ} {e : SpinJetPowers}
    (h : SpinJetWindow n k d e) :
    SpinJetWindow n (k + 1) (d + 1) {e with a := e.a + 1, c := e.c + 1} := by
  rcases h with ⟨ha,hb,hd,hc⟩
  exact ⟨by dsimp; omega, by dsimp; omega, by omega, by dsimp; omega⟩

theorem SpinJetWindow.transverse_radial_left {n k d : ℕ} {e : SpinJetPowers}
    (h : SpinJetWindow n k d e) :
    SpinJetWindow n (k + 1) (d + 1) {e with b := e.b + 1, c := e.c + 1} := by
  rcases h with ⟨ha,hb,hd,hc⟩
  exact ⟨by dsimp; omega, by dsimp; omega, by omega, by dsimp; omega⟩

theorem SpinJetWindow.transverse_radial_right {n k d : ℕ} {e : SpinJetPowers}
    (h : SpinJetWindow n k d e) :
    SpinJetWindow n (k + 1) (d + 1) {e with a := e.a + 1, d := e.d + 1} := by
  rcases h with ⟨ha,hb,hd,hc⟩
  exact ⟨by dsimp; omega, by dsimp; omega, by omega, by dsimp; omega⟩

theorem SpinJetWindow.move_a_to_b {n k d : ℕ} {e : SpinJetPowers}
    (h : SpinJetWindow n k d e) (hp : 0 < e.a) :
    SpinJetWindow n (k + 1) d {e with a := e.a - 1, b := e.b + 1} := by
  rcases h with ⟨ha,hb,hd,hc⟩
  exact ⟨by dsimp; omega, by dsimp; omega, by omega, by dsimp; omega⟩

theorem SpinJetWindow.move_b_to_a {n k d : ℕ} {e : SpinJetPowers}
    (h : SpinJetWindow n k d e) (hp : 0 < e.b) :
    SpinJetWindow n (k + 1) d {e with a := e.a + 1, b := e.b - 1} := by
  rcases h with ⟨ha,hb,hd,hc⟩
  exact ⟨by dsimp; omega, by dsimp; omega, by omega, by dsimp; omega⟩

theorem SpinJetWindow.move_c_to_d {n k d : ℕ} {e : SpinJetPowers}
    (h : SpinJetWindow n k d e) (hp : 0 < e.c) :
    SpinJetWindow n (k + 1) d {e with c := e.c - 1, d := e.d + 1} := by
  rcases h with ⟨ha,hb,hd,hc⟩
  exact ⟨by dsimp; omega, by dsimp; omega, by omega, by dsimp; omega⟩

theorem SpinJetWindow.move_d_to_c {n k d : ℕ} {e : SpinJetPowers}
    (h : SpinJetWindow n k d e) (hp : 0 < e.d) :
    SpinJetWindow n (k + 1) d {e with c := e.c + 1, d := e.d - 1} := by
  rcases h with ⟨ha,hb,hd,hc⟩
  exact ⟨by dsimp; omega, by dsimp; omega, by omega, by dsimp; omega⟩

private theorem complex_spinorSize (z : Spinor) :
    (spinorSize z : ℂ) = z.1 * star z.1 + z.2 * star z.2 := by
  simp only [spinorSize, Complex.ofReal_add, Complex.star_def, Complex.mul_conj, Complex.sq_norm]

theorem spinJet_raise_pair_sum (q ρ : ℝ) (e : SpinJetPowers) (z : Spinor)
    (hz : 0 < spinorSize z) :
    spinJet (q - 1) ρ {e with a := e.a + 1, c := e.c + 1} z +
      spinJet (q - 1) ρ {e with b := e.b + 1, d := e.d + 1} z =
        spinJet q ρ e z := by
  calc
    _ = spinJetRadial (q - 1) ρ (spinorSize z) *
          (z.1 * star z.1 + z.2 * star z.2) * spinJetMonomial e z := by
        simp only [spinJet, spinJetMonomial, pow_succ]
        ring
    _ = _ := by
      rw [← complex_spinorSize, spinJetRadial_lower _ _ _ hz, div_mul_cancel₀ _
        (Complex.ofReal_ne_zero.mpr hz.ne')]
      rfl

/-- Complex infinitesimal phase of the highest-weight pole for the
diagonal generator. The phase rate is purely imaginary. -/
noncomputable def jetPolePhaseRate (n : ℕ) (ρ : ℝ) (a : ℂ) : ℂ :=
  -(n : ℂ) * a +
    (((↑(-1 - (n : ℝ)/2) : ℂ) + (ρ : ℂ) * I) * (a + star a)) *
      (2 / ((n : ℂ) + 2) - 1)

theorem jetPolePhaseRate_re (n : ℕ) (ρ : ℝ) (a : ℂ) :
    (jetPolePhaseRate n ρ a).re = 0 := by
  have hB : (n : ℝ) + 2 ≠ 0 := by positivity
  have hquot : (2 : ℂ) / ((n : ℂ) + 2) - 1 =
      (↑(2 / ((n : ℝ) + 2) - 1) : ℂ) := by push_cast; ring
  unfold jetPolePhaseRate
  rw [hquot]
  simp only [Complex.add_re, Complex.mul_re, Complex.add_im, Complex.mul_im, Complex.neg_re,
    Complex.neg_im, Complex.star_def, Complex.conj_re, Complex.conj_im, Complex.natCast_re,
    Complex.natCast_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_zero, zero_mul, add_zero, sub_zero]
  ring_nf
  field_simp
  ring

/-- After centering, both large diagonal contributions cancel in the
original jet. The only new jet has two extra first-coordinate factors. -/
theorem spinJetDiagonal_centered
    (n d : ℕ) (ρ : ℝ) (e : SpinJetPowers) (a : ℂ) (z : Spinor)
    (hz : 0 < spinorSize z) (he : e.a + e.b = n + d) (hf : e.c + e.d = d) :
    let q₀ : ℝ := -1 - (n : ℝ) / 2
    let q : ℝ := q₀ - d
    spinJetDiagonal q ρ e a z - jetPolePhaseRate n ρ a * spinJet q ρ e z =
      (2 * ((q : ℂ) + (ρ : ℂ) * I) * (a + star a)) *
        spinJet (q - 1) ρ {e with a := e.a + 1, c := e.c + 1} z +
      (2 * (e.a : ℂ) * a + 2 * (e.c : ℂ) * star a -
        ((q₀ : ℂ) + (ρ : ℂ) * I) * (a + star a) * (2 / ((n : ℂ) + 2))) *
        spinJet q ρ e z := by
  dsimp only
  have h₁ : (e.a : ℂ) + e.b = (n : ℂ) + d := by exact_mod_cast he
  have h₂ : (e.c : ℂ) + e.d = (d : ℂ) := by exact_mod_cast hf
  have hb : (e.b : ℂ) = n + d - e.a := by linear_combination h₁
  have hd : (e.d : ℂ) = (d : ℂ) - e.c := by linear_combination h₂
  unfold spinJetDiagonal jetPolePhaseRate
  rw [show spinJet ((-1 - (n : ℝ)/2 - d) - 1) ρ {e with b := e.b + 1, d := e.d + 1} z =
    spinJet (-1 - (n : ℝ)/2 - d) ρ e z -
      spinJet ((-1 - (n : ℝ)/2 - d) - 1) ρ {e with a := e.a + 1, c := e.c + 1} z by
        linear_combination spinJet_raise_pair_sum (-1 - (n : ℝ)/2 - d) ρ e z hz,
    hb, hd]
  push_cast
  ring

/-- The complex phase removal is an identity for the actual group path,
so the bounded scalar remainder can be used in mixed derivatives. -/
theorem spinJet_hasDerivAt_centered_lorentz
    (n d : ℕ) (ρ : ℝ) (e : SpinJetPowers) (a u v : ℂ) (z : Spinor)
    (hz : 0 < spinorSize z) (he : e.a + e.b = n + d) (hf : e.c + e.d = d) :
    let q₀ : ℝ := -1 - (n : ℝ) / 2
    let q : ℝ := q₀ - d
    HasDerivAt (fun r : ℝ =>
      Complex.exp (-(r : ℂ) * jetPolePhaseRate n ρ a) *
        spinJet q ρ e ((lorentzJetPath a u v r).val • z))
      ((2 * ((q : ℂ) + (ρ : ℂ) * I) * (a + star a)) *
        spinJet (q - 1) ρ {e with a := e.a + 1, c := e.c + 1} z +
      (2 * (e.a : ℂ) * a + 2 * (e.c : ℂ) * star a -
        ((q₀ : ℂ) + (ρ : ℂ) * I) * (a + star a) * (2 / ((n : ℂ) + 2))) *
        spinJet q ρ e z + spinJetTransverse q ρ e u v z) 0 := by
  dsimp only
  have h := spinJet_hasDerivAt_lorentz_closed (-1 - (n : ℝ)/2 - d) ρ e a u v z hz
  have hexp : HasDerivAt
      (fun r : ℝ => Complex.exp (-(r : ℂ) * jetPolePhaseRate n ρ a))
      (-jetPolePhaseRate n ρ a) 0 := by
    simpa [Pi.neg_apply] using
      ((((hasDerivAt_id (0 : ℝ)).ofReal_comp).neg).mul_const (jetPolePhaseRate n ρ a)).cexp
  have hm := hexp.mul h
  have hact : (lorentzJetPath a u v 0).val • z = z := by
    rw [lorentzJetPath_action]
    simp
  convert hm using 1
  rw [hact]
  simp only [Complex.ofReal_zero, neg_zero, zero_mul, Complex.exp_zero, one_mul, neg_mul]
  rw [show -(jetPolePhaseRate n ρ a * spinJet (-1 - (n : ℝ)/2 - d) ρ e z) +
      (spinJetDiagonal (-1 - (n : ℝ)/2 - d) ρ e a z +
        spinJetTransverse (-1 - (n : ℝ)/2 - d) ρ e u v z) =
      (spinJetDiagonal (-1 - (n : ℝ)/2 - d) ρ e a z -
        jetPolePhaseRate n ρ a * spinJet (-1 - (n : ℝ)/2 - d) ρ e z) +
        spinJetTransverse (-1 - (n : ℝ)/2 - d) ρ e u v z by ring]
  exact congrArg (fun x => x + spinJetTransverse (-1 - (n : ℝ)/2 - d) ρ e u v z)
    (spinJetDiagonal_centered n d ρ e a z hz he hf).symm

/-- Rescaling extracts an exact factor n+2 from the first-pair child. -/
theorem scaledSpinJet_raise_first_pair (n : ℕ) (q ρ : ℝ) (e : SpinJetPowers) (z : Spinor) :
    scaledSpinJet n q ρ {e with a := e.a + 1, c := e.c + 1} z =
      ((n : ℂ) + 2) * (↑((Real.sqrt ((n : ℝ) + 2)) ^ (e.a + e.c)) : ℂ) *
        spinJet q ρ {e with a := e.a + 1, c := e.c + 1} z := by
  unfold scaledSpinJet
  change (↑((Real.sqrt ((n : ℝ) + 2)) ^ (e.a + 1 + (e.c + 1))) : ℂ) * _ = _
  rw [show e.a + 1 + (e.c + 1) = (e.a + e.c) + 2 by omega, pow_add,
    Real.sq_sqrt (by positivity)]
  push_cast
  ring

/-- The normalized child has a coefficient divided by n+2, while the
original jet has only the centered scalar remainder. -/
theorem scaledSpinJetDiagonal_centered (n d : ℕ) (ρ : ℝ) (e : SpinJetPowers)
    (a : ℂ) (z : Spinor) (hz : 0 < spinorSize z)
    (he : e.a + e.b = n + d) (hf : e.c + e.d = d) :
    let q₀ : ℝ := -1 - (n : ℝ) / 2
    let q : ℝ := q₀ - d
    (↑((Real.sqrt ((n : ℝ) + 2)) ^ (e.a + e.c)) : ℂ) *
      (spinJetDiagonal q ρ e a z - jetPolePhaseRate n ρ a * spinJet q ρ e z) =
      ((2 * ((q : ℂ) + (ρ : ℂ) * I) * (a + star a)) / ((n : ℂ) + 2)) *
        scaledSpinJet n (q - 1) ρ {e with a := e.a + 1, c := e.c + 1} z +
      (2 * (e.a : ℂ) * a + 2 * (e.c : ℂ) * star a -
        ((q₀ : ℂ) + (ρ : ℂ) * I) * (a + star a) * (2 / ((n : ℂ) + 2))) *
        scaledSpinJet n q ρ e z := by
  dsimp only
  rw [spinJetDiagonal_centered n d ρ e a z hz he hf, scaledSpinJet_raise_first_pair]
  unfold scaledSpinJet
  have hB : (n : ℂ) + 2 ≠ 0 := by exact_mod_cast (show (n : ℝ) + 2 ≠ 0 by positivity)
  field_simp

end SpinSummability.GrowingCut
