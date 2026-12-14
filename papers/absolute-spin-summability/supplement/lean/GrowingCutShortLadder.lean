import GrowingCutShortMoments
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith

/-!
# Iterating finite-band centered generators

Finite-band action suffices on the common test space. An absolute row
sum controls each step, so this needs neither a completed Hilbert space
nor orthogonality of the vectors used in the expansion.
-/
namespace SpinSummability.GrowingCut

variable {E ι K : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [Fintype K]

/-- Iterates of a centered linear map on normalized vectors whose expansions
stay in successively larger windows. Coefficients with zero weight may take
arbitrary steps, for example across inadmissible magnetic labels. -/
theorem finiteBand_pow_norm_le
    (T : E →ₗ[ℂ] E) (b : ι → E) (W : ℕ → ι → Prop)
    (next : ι → K → ι) (a : ι → K → ℂ) (R : ℝ) (hR : 0 ≤ R)
    (N : ℕ) (hnorm : ∀ i, W N i → ‖b i‖ ≤ 1)
    (expand : ∀ t < N, ∀ i, W t i →
      T (b i) = ∑ k, a i k • b (next i k))
    (step : ∀ t < N, ∀ i, W t i → ∀ k, a i k ≠ 0 → W (t + 1) (next i k))
    (budget : ∀ t < N, ∀ i, W t i → ∑ k, ‖a i k‖ ≤ R)
    (m t : ℕ) (ht : t + m ≤ N) (i : ι) (hi : W t i)
    (mono : ∀ {u v i}, u ≤ v → W u i → W v i) :
    ‖(T ^ m) (b i)‖ ≤ R ^ m := by
  classical
  induction m generalizing t i with
  | zero => simpa using hnorm i (mono (by omega) hi)
  | succ m ih =>
    have ht' : t < N := by omega
    have heq : (T ^ (m + 1)) (b i) =
        ∑ k, a i k • (T ^ m) (b (next i k)) := by
      rw [pow_succ]
      change (T ^ m) (T (b i)) = _
      rw [expand t ht' i hi, map_sum]
      simp only [map_smul]
    rw [heq, pow_succ]
    calc
      _ ≤ ∑ k, ‖a i k • (T ^ m) (b (next i k))‖ := norm_sum_le _ _
      _ ≤ ∑ k, ‖a i k‖ * R ^ m := by
        apply Finset.sum_le_sum
        intro k _
        by_cases hk : a i k = 0
        · simp [hk]
        · rw [norm_smul]
          exact mul_le_mul_of_nonneg_left
            (ih (t + 1) (by omega) (next i k) (step t ht' i hi k hk)) (norm_nonneg _)
      _ = R ^ m * ∑ k, ‖a i k‖ := by rw [← Finset.sum_mul, mul_comm]
      _ ≤ _ := mul_le_mul_of_nonneg_left (budget t ht' i hi) (pow_nonneg hR _)

/-- Integer offsets (l−j, m−j) from the starting highest-weight vector.
Their difference is the distance from the current highest magnetic type. -/
abbrev MagneticOffset := ℤ × ℤ

def magneticWindow (t : ℕ) (x : MagneticOffset) : Prop :=
  0 ≤ x.1 ∧ x.1 ≤ (t : ℤ) ∧ 0 ≤ x.1 - x.2 ∧ x.1 - x.2 ≤ 2 * (t : ℤ)

theorem magneticWindow_mono {u v : ℕ} {x : MagneticOffset} (huv : u ≤ v)
    (hx : magneticWindow u x) : magneticWindow v x := by
  rcases hx with ⟨h₁, h₂, h₃, h₄⟩
  exact ⟨h₁, by omega, h₃, by omega⟩

/-- Each generator move shifts both compact and magnetic labels by at
most one. Inadmissible lower labels are excluded by the two nonnegativity
hypotheses, which need only hold for nonzero transitions. -/
theorem magneticWindow_step {t : ℕ} {x y : MagneticOffset}
    (hx : magneticWindow t x)
    (hl : y.1 ≤ x.1 + 1) (hm : x.2 - 1 ≤ y.2)
    (hy : 0 ≤ y.1) (hym : y.2 ≤ y.1) : magneticWindow (t + 1) y := by
  rcases hx with ⟨_, h₂, _, h₄⟩
  exact ⟨hy, by omega, by omega, by omega⟩

theorem magneticWindow_zero : magneticWindow 0 (0, 0) := by
  simp [magneticWindow]

/-- Translate the integer offsets to the real scalar bounds with the common
window width 2N. The lower magnetic endpoint m ≥ −l is a separate
admissibility condition, not a consequence of the highest-weight window. -/
theorem magneticWindow_real_bounds {N : ℕ} {x : MagneticOffset}
    (hx : magneticWindow N x) (j : ℝ) :
    let l := j + (x.1 : ℝ)
    let m := j + (x.2 : ℝ)
    j ≤ l ∧ l - j ≤ 2 * (N : ℝ) ∧ 0 ≤ l - m ∧ l - m ≤ 2 * (N : ℝ) := by
  rcases hx with ⟨h₁, h₂, h₃, h₄⟩
  have h₁' : 0 ≤ (x.1 : ℝ) := by exact_mod_cast h₁
  have h₂' : (x.1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast h₂
  have h₃' : 0 ≤ (x.1 : ℝ) - (x.2 : ℝ) := by exact_mod_cast h₃
  have h₄' : (x.1 : ℝ) - (x.2 : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast h₄
  dsimp
  exact ⟨by linarith, by linarith [Nat.cast_nonneg (α := ℝ) N], by linarith, by linarith⟩

/-- The near-highest-weight expansion gives the moments needed by the
overlap lemma as soon as each arrow's matrix coefficient has the uniform
bound C√s. Padding with zeros has no effect on admissibility. -/
theorem magnetic_centered_moments
    (X : E →ₗ[ℂ] E) (μ C s : ℝ) (hC : 0 ≤ C)
    (b : MagneticOffset → E) (next : MagneticOffset → K → MagneticOffset)
    (a : MagneticOffset → K → ℂ) (N : ℕ)
    (hnorm : ∀ i, magneticWindow N i → ‖b i‖ ≤ 1)
    (expand : ∀ t < N, ∀ i, magneticWindow t i →
        X (b i) - (μ : ℂ) • b i = ∑ k, a i k • b (next i k))
    (step : ∀ t < N, ∀ i, magneticWindow t i → ∀ k, a i k ≠ 0 →
        (next i k).1 ≤ i.1 + 1 ∧ i.2 - 1 ≤ (next i k).2 ∧
        0 ≤ (next i k).1 ∧ (next i k).2 ≤ (next i k).1)
    (coeff : ∀ t < N, ∀ i, magneticWindow t i → ∀ k, ‖a i k‖ ≤ C * Real.sqrt s)
    (m : ℕ) (hm : m ≤ N) :
    ‖(((X - (μ : ℂ) • LinearMap.id) ^ m : E →ₗ[ℂ] E) (b (0, 0)))‖ ≤
      ((Fintype.card K : ℝ) * C * Real.sqrt s) ^ m := by
  let R := (Fintype.card K : ℝ) * C * Real.sqrt s
  have hR : 0 ≤ R := by dsimp [R]; positivity
  apply finiteBand_pow_norm_le _ b magneticWindow next a R hR N hnorm
    _ _ _ m 0 (by simpa) (0, 0) magneticWindow_zero magneticWindow_mono
  · intro t ht i hi
    simpa using expand t ht i hi
  · intro t ht i hi k hk
    obtain ⟨hl, hm', hy, hym⟩ := step t ht i hi k hk
    exact magneticWindow_step hi hl hm' hy hym
  · intro t ht i hi
    calc
      _ ≤ ∑ _ : K, C * Real.sqrt s := Finset.sum_le_sum fun k _ => coeff t ht i hi k
      _ = R := by simp [R, mul_assoc]

section Overlap

open scoped InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The exact input to the short-edge decay estimate, stated directly in
terms of centered operator powers so finite-band bounds can be used without
constructing auxiliary moment sequences by hand. -/
theorem centeredPowers_spin_overlap {X : H →ₗ[ℂ] H} (hX : X.IsSymmetric)
    (u v : H) (μ ν C c s D : ℝ) (hC : 0 ≤ C) (hc : 0 < c) (hs : 0 < s)
    (hD : 0 < D) (hgap : c * s * D ≤ |μ - ν|) (N : ℕ)
    (hu : ∀ n ≤ N, ‖(((X - (μ : ℂ) • LinearMap.id) ^ n : H →ₗ[ℂ] H) u)‖ ≤
      (C * Real.sqrt s) ^ n)
    (hv : ∀ n ≤ N, ‖(((X - (ν : ℂ) • LinearMap.id) ^ n : H →ₗ[ℂ] H) v)‖ ≤
      (C * Real.sqrt s) ^ n) :
    ‖⟪u, v⟫_ℂ‖ ≤ (2 * C / c / (Real.sqrt s * D)) ^ N := by
  let U (n : ℕ) := (((X - (μ : ℂ) • LinearMap.id) ^ n : H →ₗ[ℂ] H) u)
  let V (n : ℕ) := (((X - (ν : ℂ) • LinearMap.id) ^ n : H →ₗ[ℂ] H) v)
  have hU (n : ℕ) : U (n + 1) = X (U n) - (μ : ℂ) • U n := by
    simp [U, pow_succ', Module.End.mul_apply]
  have hV (n : ℕ) : V (n + 1) = X (V n) - (ν : ℂ) • V n := by
    simp [V, pow_succ', Module.End.mul_apply]
  simpa [U, V] using centeredInner_spin_scale hX μ ν 1 1 C c s D
    (by norm_num) (by norm_num) hC hc hs hD hgap U V hU hV N
    (by simpa [U] using hu) (by simpa [V] using hv)

end Overlap
end SpinSummability.GrowingCut
