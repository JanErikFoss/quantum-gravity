import Mathlib.Analysis.InnerProductSpace.Symmetric
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Short-edge overlap estimate from centered moments

The test space need only be a complex inner product space. A symmetric
operator preserving this space suffices; no spectral theorem, completeness,
or boundedness assumption is used.
-/

namespace SpinSummability.GrowingCut

open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

theorem centeredInner_transfer {X : E →ₗ[ℂ] E} (hX : X.IsSymmetric)
    (μ ν : ℝ) (u v : E) :
    ((μ - ν : ℝ) : ℂ) * ⟪u, v⟫_ℂ =
      ⟪u, X v - (ν : ℂ) • v⟫_ℂ - ⟪X u - (μ : ℂ) • u, v⟫_ℂ := by
  rw [inner_sub_right, inner_sub_left, inner_smul_right, inner_smul_left, hX u v]
  simp only [Complex.conj_ofReal, Complex.ofReal_sub]
  ring

/-- Finite centered moment bounds imply inverse-power decay across a gap in
centers. The shifted estimate records exactly how many moments are needed. -/
theorem centeredInner_shifted_bound {X : E →ₗ[ℂ] E} (hX : X.IsSymmetric)
    (μ ν A B R : ℝ)
    (u v : ℕ → E)
    (hu : ∀ n, u (n + 1) = X (u n) - (μ : ℂ) • u n)
    (hv : ∀ n, v (n + 1) = X (v n) - (ν : ℂ) • v n)
    (N : ℕ)
    (hAu : ∀ n ≤ N, ‖u n‖ ≤ A * R ^ n)
    (hBv : ∀ n ≤ N, ‖v n‖ ≤ B * R ^ n)
    (k i j : ℕ) (h : i + j + k ≤ N) :
    |μ - ν| ^ k * ‖⟪u i, v j⟫_ℂ‖ ≤ A * B * 2 ^ k * R ^ (i + j + k) := by
  induction k generalizing i j with
  | zero =>
    simp only [pow_zero, one_mul, mul_one, Nat.add_zero]
    calc
      ‖⟪u i, v j⟫_ℂ‖ ≤ ‖u i‖ * ‖v j‖ := norm_inner_le_norm _ _
      _ ≤ (A * R ^ i) * (B * R ^ j) :=
        mul_le_mul (hAu i (by omega)) (hBv j (by omega)) (norm_nonneg _)
          ((norm_nonneg _).trans (hAu i (by omega)))
      _ = _ := by rw [pow_add]; ring
  | succ k ih =>
    have step : |μ - ν| * ‖⟪u i, v j⟫_ℂ‖ ≤
        ‖⟪u i, v (j + 1)⟫_ℂ‖ + ‖⟪u (i + 1), v j⟫_ℂ‖ := by
      have eq := centeredInner_transfer hX μ ν (u i) (v j)
      rw [← hu i, ← hv j] at eq
      rw [← Real.norm_eq_abs, ← Complex.norm_real, ← norm_mul, eq]
      exact norm_sub_le _ _
    have e₁ : i + (j + 1) + k = i + j + (k + 1) := by omega
    have e₂ : (i + 1) + j + k = i + j + (k + 1) := by omega
    calc
      |μ - ν| ^ (k + 1) * ‖⟪u i, v j⟫_ℂ‖ =
          |μ - ν| ^ k * (|μ - ν| * ‖⟪u i, v j⟫_ℂ‖) := by
        rw [pow_succ, mul_assoc]
      _ ≤ |μ - ν| ^ k * (‖⟪u i, v (j + 1)⟫_ℂ‖ +
          ‖⟪u (i + 1), v j⟫_ℂ‖) := mul_le_mul_of_nonneg_left step (by positivity)
      _ ≤ A * B * 2 ^ k * R ^ (i + j + (k + 1)) +
          A * B * 2 ^ k * R ^ (i + j + (k + 1)) := by
        rw [mul_add]
        exact add_le_add (e₁ ▸ ih i (j + 1) (by omega))
          (e₂ ▸ ih (i + 1) j (by omega))
      _ = _ := by rw [pow_succ (2 : ℝ) k]; ring

theorem centeredInner_norm_le {X : E →ₗ[ℂ] E} (hX : X.IsSymmetric)
    (μ ν A B R : ℝ) (hgap : 0 < |μ - ν|)
    (u v : ℕ → E)
    (hu : ∀ n, u (n + 1) = X (u n) - (μ : ℂ) • u n)
    (hv : ∀ n, v (n + 1) = X (v n) - (ν : ℂ) • v n)
    (N : ℕ)
    (hAu : ∀ n ≤ N, ‖u n‖ ≤ A * R ^ n)
    (hBv : ∀ n ≤ N, ‖v n‖ ≤ B * R ^ n) :
    ‖⟪u 0, v 0⟫_ℂ‖ ≤ A * B * (2 * R / |μ - ν|) ^ N := by
  rw [div_pow, ← mul_div_assoc, le_div_iff₀ (pow_pos hgap _), mul_comm ‖_‖, mul_pow,
    ← mul_assoc]
  simpa using centeredInner_shifted_bound hX μ ν A B R u v hu hv N
    hAu hBv N 0 0 (by simp)

/-- The coherent-state scaling: moments of size C√s and a gap of size
c s D give a bound in inverse powers of √s D. This theorem does not
assume or establish that a physical wedge supplies these moments. -/
theorem centeredInner_spin_scale {X : E →ₗ[ℂ] E} (hX : X.IsSymmetric)
    (μ ν A B C c s D : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hc : 0 < c) (hs : 0 < s) (hD : 0 < D) (hgap : c * s * D ≤ |μ - ν|)
    (u v : ℕ → E)
    (hu : ∀ n, u (n + 1) = X (u n) - (μ : ℂ) • u n)
    (hv : ∀ n, v (n + 1) = X (v n) - (ν : ℂ) • v n)
    (N : ℕ)
    (hAu : ∀ n ≤ N, ‖u n‖ ≤ A * (C * Real.sqrt s) ^ n)
    (hBv : ∀ n ≤ N, ‖v n‖ ≤ B * (C * Real.sqrt s) ^ n) :
    ‖⟪u 0, v 0⟫_ℂ‖ ≤ A * B * (2 * C / c / (Real.sqrt s * D)) ^ N := by
  have hscale : 0 < c * s * D := by positivity
  have hsqrt : 0 < Real.sqrt s := Real.sqrt_pos.2 hs
  have hquot : 2 * (C * Real.sqrt s) / |μ - ν| ≤ 2 * C / c / (Real.sqrt s * D) := by
    calc
      _ ≤ 2 * (C * Real.sqrt s) / (c * s * D) :=
        div_le_div_of_nonneg_left (by positivity) hscale hgap
      _ = _ := by
        rw [← Real.sq_sqrt hs.le]
        simp only [Real.sqrt_sq hsqrt.le]
        field_simp
  exact (centeredInner_norm_le hX μ ν A B (C * Real.sqrt s) (hscale.trans_le hgap)
    u v hu hv N hAu hBv).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hquot _) (mul_nonneg hA hB))

end SpinSummability.GrowingCut
