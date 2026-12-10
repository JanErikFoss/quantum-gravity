import GrowingCutShortBoostNorm
import GrowingCutCovariance
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Physical transverse derivative at the coherent pole

A determinant-one path with prescribed off-diagonal tangent is built
from two unipotents. The derivative below is of the homogeneous function
appearing in the physical wedge, with no abstract ladder assumption.
-/
namespace SpinSummability.GrowingCut
open Complex Matrix Set intervalIntegral
open scoped Matrix InnerProductSpace

/-- Derivative of the squared spinor size in a real direction. -/
noncomputable def spinorSizeTangent (z v : Spinor) : ℝ :=
  2 * ((star z.1 * v.1).re + (star z.2 * v.2).re)

theorem hasDerivAt_spinorSize_path {a b : ℝ → ℂ} {v₁ v₂ : ℂ}
    (ha : HasDerivAt a v₁ 0) (hb : HasDerivAt b v₂ 0) :
    HasDerivAt (fun r => spinorSize (a r, b r))
      (spinorSizeTangent (a 0, b 0) (v₁, v₂)) 0 := by
  have h := ha.norm_sq.add hb.norm_sq
  convert h using 1
  simp only [spinorSizeTangent, real_inner_eq_re_inner ℂ, RCLike.inner_apply', Complex.star_def]
  change 2 * (((star (a 0)) * v₁).re + ((star (b 0)) * v₂).re) =
    2 * ((star (a 0)) * v₁).re + 2 * ((star (b 0)) * v₂).re
  ring

/-- Derivative of the homogeneous factor for a differentiable spinor
path through a unit spinor. It applies to any coherent direction w. -/
theorem coherentHomogeneous_hasDerivAt_unit_path (n : ℕ) (ρ : ℝ) (w : Spinor)
    {a b : ℝ → ℂ} {v₁ v₂ : ℂ} (ha : HasDerivAt a v₁ 0) (hb : HasDerivAt b v₂ 0)
    (hz : spinorSize (a 0, b 0) = 1) :
    HasDerivAt (fun r => coherentHomogeneous n ρ w (a r, b r))
      ((((↑(-1 - (n : ℝ)/2) : ℂ) + (ρ : ℂ) * I) *
          (spinorSizeTangent (a 0, b 0) (v₁, v₂) : ℂ)) *
        spinorBilinear w (a 0, b 0) ^ n +
        (n : ℂ) * spinorBilinear w (a 0, b 0) ^ (n - 1) * spinorBilinear w (v₁, v₂)) 0 := by
  let S (r : ℝ) := spinorSize (a r, b r)
  let d := spinorSizeTangent (a 0, b 0) (v₁, v₂)
  let q : ℝ := -1 - (n : ℝ)/2
  have hS : HasDerivAt S d 0 := hasDerivAt_spinorSize_path ha hb
  have hS0 : S 0 = 1 := hz
  have hlog : HasDerivAt (fun r => Real.log (S r)) d 0 := by
    simpa only [hS0, div_one] using hS.log (by rw [hS0]; norm_num)
  have hr : HasDerivAt (fun r => Real.exp (q * Real.log (S r))) (q * d) 0 := by
    simpa only [hS0, Real.log_one, mul_zero, Real.exp_zero, one_mul] using
      (hlog.const_mul q).exp
  have hphase : HasDerivAt (fun r => unitPhase ρ (S r)) ((↑(ρ * d) : ℂ) * I) 0 := by
    simpa [unitPhase, hS0] using (((hlog.const_mul ρ).ofReal_comp).mul_const I).cexp
  have hpow := ((ha.const_mul w.1).add (hb.const_mul w.2)).pow n
  have h := (hr.ofReal_comp.mul hphase).mul hpow
  convert h using 1
  simp only [spinorBilinear, S, d, q, hz, Real.log_one, mul_zero, Real.exp_zero,
    Complex.ofReal_one, unitPhase, Complex.ofReal_zero, zero_mul, Complex.exp_zero,
    mul_one, one_mul, Pi.mul_apply, Pi.pow_apply, Pi.add_apply]
  push_cast
  ring

/-- Path in the actual spin group with off-diagonal tangent (u,v). -/
noncomputable def lorentzTransversePath (u v : ℂ) (r : ℝ) : LorentzSpin :=
  ⟨!![1 + (r : ℂ)^2 * u * v, (r : ℂ) * u; (r : ℂ) * v, 1], by
    rw [Matrix.det_fin_two_of]
    ring⟩

theorem lorentzTransversePath_action (u v : ℂ) (r : ℝ) (z : Spinor) :
    (lorentzTransversePath u v r).val • z =
      (z.1 + (r : ℂ) * (u * z.2) + (r : ℂ)^2 * (u * v * z.1),
        z.2 + (r : ℂ) * (v * z.1)) := by
  rw [Matrix.fin_two_smul_prod]
  simp [lorentzTransversePath]
  constructor <;> ring

/-- Infinitesimal action of all transverse rotations and boosts on
the actual coherent homogeneous factor on unit spinors. -/
theorem coherentHomogeneous_hasDerivAt_transverse (n : ℕ) (ρ : ℝ) (w z : Spinor)
    (hz : spinorSize z = 1) (u v : ℂ) :
    HasDerivAt (fun r => coherentHomogeneous n ρ w ((lorentzTransversePath u v r).val • z))
      ((((↑(-1 - (n : ℝ)/2) : ℂ) + (ρ : ℂ) * I) *
          (spinorSizeTangent z (u * z.2, v * z.1) : ℂ)) * spinorBilinear w z ^ n +
        (n : ℂ) * spinorBilinear w z ^ (n - 1) * spinorBilinear w (u * z.2, v * z.1)) 0 := by
  have h := (hasDerivAt_id (0 : ℝ)).ofReal_comp
  have hp (c : ℂ) : HasDerivAt (fun r : ℝ => (r : ℂ) * c) c 0 := by
    simpa using h.mul_const c
  have hp2 (c : ℂ) : HasDerivAt (fun r : ℝ => (r : ℂ) ^ 2 * c) 0 0 := by
    simpa using (h.pow 2).mul_const c
  have ha := ((hp (u * z.2)).const_add z.1).add (hp2 (u * v * z.1))
  have hb := (hp (v * z.1)).const_add z.2
  simp only [add_zero] at ha
  have hu : spinorSize
      (z.1 + (↑(0 : ℝ) : ℂ) * (u * z.2) + (↑(0 : ℝ) : ℂ)^2 * (u * v * z.1),
        z.2 + (↑(0 : ℝ) : ℂ) * (v * z.1)) = 1 := by simpa
  rw [show (fun r => coherentHomogeneous n ρ w ((lorentzTransversePath u v r).val • z)) =
      (fun r : ℝ => coherentHomogeneous n ρ w
        (z.1 + (r : ℂ) * (u * z.2) + (r : ℂ)^2 * (u * v * z.1),
        z.2 + (r : ℂ) * (v * z.1))) from
      funext fun r => congrArg (coherentHomogeneous n ρ w) (lorentzTransversePath_action u v r z)]
  simpa using coherentHomogeneous_hasDerivAt_unit_path n ρ w ha hb hu

/-- Explicit first off-diagonal derivative at the highest-weight pole. -/
noncomputable def transversePoleDerivative (n : ℕ) (ρ : ℝ) (u v : ℂ)
    (z : Spinor) : ℂ :=
  (((↑(-1 - (n : ℝ)/2) : ℂ) + (ρ : ℂ) * I) *
    (spinorSizeTangent z (u * z.2, v * z.1) : ℂ)) * z.2 ^ n +
      (n : ℂ) * z.2 ^ (n - 1) * (v * z.1)

theorem coherentPole_deriv_transverse (n : ℕ) (ρ : ℝ) (u v : ℂ)
    (z : Spinor) (hz : spinorSize z = 1) :
    deriv (fun r => coherentHomogeneous n ρ (0, 1) ((lorentzTransversePath u v r).val • z)) 0 =
      transversePoleDerivative n ρ u v z := by
  simpa [transversePoleDerivative, spinorBilinear] using
    (coherentHomogeneous_hasDerivAt_transverse n ρ (0, 1) z hz u v).deriv

private theorem spinorSizeTangent_transverse_abs_le (u v : ℂ) (z : Spinor) :
    |spinorSizeTangent z (u * z.2, v * z.1)| ≤
      2 * (‖u‖ + ‖v‖) * ‖z.1‖ * ‖z.2‖ := by
  unfold spinorSizeTangent
  rw [abs_mul, abs_of_pos (by norm_num : 0 < (2 : ℝ))]
  have h₁ := Complex.abs_re_le_norm (star z.1 * (u * z.2))
  have h₂ := Complex.abs_re_le_norm (star z.2 * (v * z.1))
  calc
    _ ≤ 2 * (‖star z.1 * (u * z.2)‖ + ‖star z.2 * (v * z.1)‖) :=
      mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add h₁ h₂)) (by norm_num)
    _ = _ := by simp only [norm_mul, norm_star]; ring

/-- Uniform coefficient in the first transverse norm bound. -/
noncomputable def transversePoleBudget (γ : ℝ) (u v : ℂ) : ℝ :=
  (1 + |γ|) * (‖u‖ + ‖v‖) + ‖v‖

private theorem transversePoleBudget_nonneg (γ : ℝ) (u v : ℂ) :
    0 ≤ transversePoleBudget γ u v := by unfold transversePoleBudget; positivity

private theorem transversePoleDerivative_norm_le (n : ℕ) (hn : 1 ≤ n) (γ : ℝ) (u v : ℂ)
    (z : Spinor) (hz : spinorSize z = 1) :
    ‖transversePoleDerivative n (γ * n / 2) u v z‖ ≤
      ((n : ℝ) + 2) * transversePoleBudget γ u v * (‖z.1‖ * ‖z.2‖ ^ (n - 1)) := by
  have h₂ : ‖z.2‖ ^ 2 ≤ 1 := by unfold spinorSize at hz; nlinarith [sq_nonneg ‖z.1‖]
  have hn₂ : (n : ℝ) ≤ (n : ℝ) + 2 := by linarith
  have hq : ‖(↑(-1 - (n : ℝ)/2) : ℂ) + (↑(γ * n / 2) : ℂ) * I‖ ≤
      ((n : ℝ) + 2) / 2 * (1 + |γ|) := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real]
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonpos (by linarith [Nat.cast_nonneg (α := ℝ) n] : (-1 - (n : ℝ)/2) ≤ 0)]
    rw [abs_div, abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n), abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    nlinarith [abs_nonneg γ]
  have ht := spinorSizeTangent_transverse_abs_le u v z
  unfold transversePoleDerivative
  refine (norm_add_le _ _).trans ?_
  simp only [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, Complex.norm_natCast]
  have hpow : ‖z.2‖ ^ n = ‖z.2‖ ^ (n - 1) * ‖z.2‖ := by
    conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ]
  rw [hpow]
  calc
    _ ≤ ((((n : ℝ) + 2) / 2 * (1 + |γ|)) *
          (2 * (‖u‖ + ‖v‖) * ‖z.1‖ * ‖z.2‖)) *
          (‖z.2‖ ^ (n - 1) * ‖z.2‖) +
        ((n : ℝ) + 2) * ‖z.2‖ ^ (n - 1) * (‖v‖ * ‖z.1‖) := by
      apply add_le_add
      · exact mul_le_mul_of_nonneg_right (mul_le_mul hq ht (abs_nonneg _) (by positivity))
          (by positivity)
      · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hn₂ (by positivity))
          (by positivity)
    _ = ((n : ℝ) + 2) * ((1 + |γ|) * (‖u‖ + ‖v‖)) *
          (‖z.1‖ * ‖z.2‖ ^ (n - 1)) * ‖z.2‖ ^ 2 +
        ((n : ℝ) + 2) * ‖v‖ * (‖z.1‖ * ‖z.2‖ ^ (n - 1)) := by ring
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_left h₂
        (show 0 ≤ ((n : ℝ) + 2) * ((1 + |γ|) * (‖u‖ + ‖v‖)) *
          (‖z.1‖ * ‖z.2‖ ^ (n - 1)) by positivity)
      unfold transversePoleBudget
      convert add_le_add_right h (((n : ℝ) + 2) * ‖v‖ * (‖z.1‖ * ‖z.2‖ ^ (n - 1))) using 1 <;> ring

private theorem integral_transverse_beta (n : ℕ) (hn : 1 ≤ n) :
    (∫ x in (0 : ℝ)..1, x * (1 - x) ^ (n - 1)) = 1 / ((n : ℝ) * ((n : ℝ) + 1)) := by
  have hpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hh := beta_integral_real 1 (b := (n : ℝ)) hpos
  rw [← Nat.cast_one (R := ℝ), ← Nat.cast_sub hn] at hh
  simpa [Real.rpow_natCast, Finset.prod_range_succ, mul_comm] using hh

/-- The actual first transverse derivative at the highest-weight pole has
squared norm at most a constant times the doubled spin, uniformly in
the azimuth. This applies to all off-diagonal rotation and boost tangents. -/
theorem coherentPole_transverse_first_sq_norm_le (n : ℕ) (hn : 1 ≤ n) (γ : ℝ) (u v : ℂ) (θ : ℝ) :
    ((n : ℝ) + 1) * (∫ x in (0 : ℝ)..1,
      ‖deriv (fun r => coherentHomogeneous n (γ * n / 2) (0, 1)
          ((lorentzTransversePath u v r).val • chartSpinor x θ)) 0‖ ^ 2) ≤
      9 * (n : ℝ) * transversePoleBudget γ u v ^ 2 := by
  let B := ((n : ℝ) + 2) * transversePoleBudget γ u v
  let F (x : ℝ) := ‖transversePoleDerivative n (γ * n / 2) u v (chartSpinor x θ)‖ ^ 2
  have hc : Continuous (fun x => chartSpinor x θ) := by
    unfold chartSpinor
    fun_prop
  have hF : Continuous F := by
    dsimp [F, transversePoleDerivative, spinorSizeTangent]
    fun_prop
  have hg : Continuous (fun x : ℝ => x * (1 - x) ^ (n - 1)) := by fun_prop
  have he : ∀ x ∈ Icc (0 : ℝ) 1, F x ≤ B ^ 2 * (x * (1 - x) ^ (n - 1)) := by
    intro x hx
    let z := chartSpinor x θ
    have hz := chartSpinor_size x θ hx
    have h₁ : ‖z.1‖ ^ 2 = x := chartSpinor_first x θ hx.1
    have h₂ : ‖z.2‖ ^ 2 = 1 - x := by
      change ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2 = 1 at hz
      linarith
    have h := pow_le_pow_left₀ (norm_nonneg _)
      (transversePoleDerivative_norm_le n hn γ u v z hz) 2
    change _ ≤ (B * (‖z.1‖ * ‖z.2‖ ^ (n - 1))) ^ 2 at h
    rw [mul_pow B, mul_pow ‖z.1‖, ← pow_mul, Nat.mul_comm (n - 1) 2, pow_mul, h₁, h₂] at h
    exact h
  have heq : (∫ x in (0 : ℝ)..1,
      ‖deriv (fun r => coherentHomogeneous n (γ * n / 2) (0, 1)
          ((lorentzTransversePath u v r).val • chartSpinor x θ)) 0‖ ^ 2) =
        ∫ x in (0 : ℝ)..1, F x := by
    apply integral_congr
    intro x hx
    rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hx
    dsimp only [F]
    rw [coherentPole_deriv_transverse _ _ _ _ _ (chartSpinor_size x θ hx)]
  rw [heq]
  have hpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hb : (n : ℝ) + 2 ≤ 3 * n := by linarith
  calc
    _ ≤ ((n : ℝ) + 1) * (∫ x in (0 : ℝ)..1, B ^ 2 * (x * (1 - x) ^ (n - 1))) :=
      mul_le_mul_of_nonneg_left (integral_mono_on (by norm_num)
        (hF.intervalIntegrable _ _) ((continuous_const.mul hg).intervalIntegrable _ _) he) (by positivity)
    _ = B ^ 2 / n := by
      rw [intervalIntegral.integral_const_mul, integral_transverse_beta n hn]
      field_simp
    _ ≤ _ := by
      rw [div_le_iff₀ hpos]
      have hh := mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (show 0 ≤ (n : ℝ) + 2 by positivity) hb 2)
        (sq_nonneg (transversePoleBudget γ u v))
      dsimp [B]
      convert hh using 1 <;> ring

end SpinSummability.GrowingCut
