import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Spin coefficient bounds near the minimal highest weight

The estimates concern the canonical principal-series formulas at ρ = γ j.
They are scalar bounds on a real window that contains the admissible
half-integer labels. This module does not identify these formulas with
differentiation of the homogeneous Lorentz action.
-/
namespace SpinSummability.GrowingCut

/-- Modulus of the adjacent compact-type boost coefficient. -/
noncomputable def adjacentBoostCoeff (γ j l : ℝ) : ℝ :=
  Real.sqrt ((l ^ 2 - j ^ 2) * (l ^ 2 + (γ * j) ^ 2) /
    (l ^ 2 * (4 * l ^ 2 - 1)))

/-- The same-type boost factor, up to the boost sign convention. -/
noncomputable def sameTypeBoostCoeff (γ j l : ℝ) : ℝ :=
  γ * j ^ 2 / (l * (l + 1))

theorem adjacentBoostCoeff_sq_le (γ j l W : ℝ) (hj : 1 ≤ j)
    (hjl : j ≤ l) (hW : l - j ≤ W) :
    adjacentBoostCoeff γ j l ^ 2 ≤ 2 * W * (1 + γ ^ 2) / (3 * l) := by
  have hl : 1 ≤ l := hj.trans hjl
  have hlp : 0 < l := by linarith
  have hW0 : 0 ≤ W := (sub_nonneg.mpr hjl).trans hW
  have hd : 0 < 4 * l ^ 2 - 1 := by nlinarith [sq_nonneg (l - 1)]
  have hden : 0 < l ^ 2 * (4 * l ^ 2 - 1) := by positivity
  have hdiff : 0 ≤ l ^ 2 - j ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hjl) (show 0 ≤ l + j by linarith)]
  have h₁ : l ^ 2 - j ^ 2 ≤ 2 * W * l := by
    calc
      _ = (l - j) * (l + j) := by ring
      _ ≤ W * (2 * l) := mul_le_mul hW (by linarith) (by linarith) hW0
      _ = _ := by ring
  have h₂ : l ^ 2 + (γ * j) ^ 2 ≤ (1 + γ ^ 2) * l ^ 2 := by
    nlinarith [mul_nonneg (sq_nonneg γ) hdiff]
  have h₃ : (3 : ℝ) * l ^ 2 ≤ 4 * l ^ 2 - 1 := by
    nlinarith [sq_nonneg (l - 1)]
  rw [adjacentBoostCoeff, Real.sq_sqrt (div_nonneg (mul_nonneg hdiff (by positivity)) hden.le)]
  calc
    _ ≤ (2 * W * l) * ((1 + γ ^ 2) * l ^ 2) / (l ^ 2 * (3 * l ^ 2)) :=
      div_le_div₀ (by positivity) (mul_le_mul h₁ h₂ (by positivity) (by positivity))
        (by positivity) (mul_le_mul_of_nonneg_left h₃ (by positivity))
    _ = _ := by field_simp

/-- Multiplication by an adjacent-type ladder of size at most 3l produces
the required square-root-of-spin bound. The constant 3 also accommodates
the upper adjacent type when its label is used for l. -/
theorem adjacentBoostCoeff_mul_le (γ j l W L : ℝ) (hj : 1 ≤ j) (hjl : j ≤ l)
    (hW : l - j ≤ W) (hL : |L| ≤ 3 * l) :
    |adjacentBoostCoeff γ j l * L| ≤ Real.sqrt (6 * W * (1 + γ ^ 2) * (1 + W)) *
      Real.sqrt j := by
  have hjp : 0 < j := by linarith
  have hlp : 0 < l := hjp.trans_le hjl
  have hW0 : 0 ≤ W := (sub_nonneg.mpr hjl).trans hW
  have hlW : l ≤ (1 + W) * j := by nlinarith [mul_nonneg hW0 (sub_nonneg.mpr hj)]
  have hLsq : L ^ 2 ≤ 9 * l ^ 2 := by
    have h := mul_le_mul hL hL (abs_nonneg L) (by positivity : 0 ≤ 3 * l)
    rw [← sq, sq_abs] at h
    nlinarith
  have ha := adjacentBoostCoeff_sq_le γ j l W hj hjl hW
  have hpos : 0 ≤ 2 * W * (1 + γ ^ 2) / (3 * l) := by positivity
  have hprod : (adjacentBoostCoeff γ j l * L) ^ 2 ≤
      (6 * W * (1 + γ ^ 2) * (1 + W)) * j := by
    calc
      _ = adjacentBoostCoeff γ j l ^ 2 * L ^ 2 := mul_pow _ _ _
      _ ≤ (2 * W * (1 + γ ^ 2) / (3 * l)) * (9 * l ^ 2) :=
        mul_le_mul ha hLsq (sq_nonneg _) hpos
      _ = 6 * W * (1 + γ ^ 2) * l := by field_simp; ring
      _ ≤ _ := by
        rw [mul_assoc (6 * W * (1 + γ ^ 2))]
        exact mul_le_mul_of_nonneg_left hlW (by positivity)
  rw [← Real.sqrt_mul (by positivity)]
  exact (Real.sqrt_sq_eq_abs _).symm.le.trans (Real.sqrt_le_sqrt hprod)

theorem sameTypeBoostCoeff_abs_le (γ j l : ℝ) (hj : 1 ≤ j) (hjl : j ≤ l) :
    |sameTypeBoostCoeff γ j l| ≤ |γ| := by
  have hl : 0 < l := by linarith
  rw [sameTypeBoostCoeff, abs_div, abs_mul, abs_of_nonneg (sq_nonneg j),
    abs_of_pos (show 0 < l * (l + 1) by positivity), div_le_iff₀ (by positivity)]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  exact (pow_le_pow_left₀ (by linarith) hjl 2).trans (by nlinarith)

theorem magneticLadder_le (j l m W : ℝ) (hj : 1 ≤ j) (hjl : j ≤ l)
    (hW : l - j ≤ W) (hm : 0 ≤ l - m) (hmW : l - m ≤ W) (hml : -l ≤ m) :
    Real.sqrt ((l - m) * (l + m + 1)) ≤ Real.sqrt (3 * (1 + W) ^ 2) * Real.sqrt j ∧
    Real.sqrt ((l + m) * (l - m + 1)) ≤ Real.sqrt (3 * (1 + W) ^ 2) * Real.sqrt j := by
  have hW0 := hm.trans hmW
  have hl : 1 ≤ l := hj.trans hjl
  have h : l ≤ (1 + W) * j := by nlinarith [mul_nonneg hW0 (sub_nonneg.mpr hj)]
  rw [← Real.sqrt_mul (by positivity)]
  constructor <;> apply Real.sqrt_le_sqrt
  · calc
      _ ≤ (W + 1) * (3 * l) :=
        mul_le_mul (by linarith) (by linarith) (by linarith) (by positivity)
      _ ≤ (W + 1) * (3 * ((1 + W) * j)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h (by norm_num)) (by positivity)
      _ = _ := by ring
  · calc
      _ ≤ (3 * l) * (W + 1) :=
        mul_le_mul (by linarith) (by linarith) (by positivity) (by linarith)
      _ ≤ (3 * ((1 + W) * j)) * (W + 1) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h (by norm_num)) (by positivity)
      _ = _ := by ring

theorem sameTypeBoost_centered_le (γ j l m W : ℝ) (hj : 1 ≤ j) (hjl : j ≤ l)
    (hW : l - j ≤ W) (hm : |m - l| ≤ W) :
    |sameTypeBoostCoeff γ j l * m - sameTypeBoostCoeff γ j j * j| ≤ 2 * |γ| * W := by
  have hjp : 0 < j := by linarith
  have hlp : 0 < l := hjp.trans_le hjl
  have hW0 := (abs_nonneg _).trans hm
  have eq : sameTypeBoostCoeff γ j l * m - sameTypeBoostCoeff γ j j * j =
      sameTypeBoostCoeff γ j l * (m - l) -
        γ * j ^ 2 * (l - j) / ((l + 1) * (j + 1)) := by
    unfold sameTypeBoostCoeff
    field_simp
    ring
  have hd : 0 < (l + 1) * (j + 1) := by positivity
  have haux : j ^ 2 ≤ (l + 1) * (j + 1) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hjl) (show 0 ≤ j + 1 by positivity)]
  rw [eq]
  calc
    _ ≤ |sameTypeBoostCoeff γ j l * (m - l)| +
        |γ * j ^ 2 * (l - j) / ((l + 1) * (j + 1))| := abs_sub _ _
    _ ≤ |γ| * W + |γ| * W := by
      apply add_le_add
      · rw [abs_mul]
        exact mul_le_mul (sameTypeBoostCoeff_abs_le γ j l hj hjl) hm (abs_nonneg _)
          (abs_nonneg _)
      · rw [abs_div, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg j),
          abs_of_nonneg (sub_nonneg.mpr hjl), abs_of_pos hd, div_le_iff₀ hd]
        calc
          _ ≤ (|γ| * ((l + 1) * (j + 1))) * W :=
            mul_le_mul (mul_le_mul_of_nonneg_left haux (abs_nonneg _)) hW (by linarith)
              (by positivity)
          _ = _ := by ring
    _ = _ := by ring

theorem rotation_centered_le (j l m W : ℝ) (hjl : j ≤ l) (hW : l - j ≤ W)
    (hm : |m - l| ≤ W) : |m - j| ≤ 2 * W := by
  calc
    _ = |(m - l) + (l - j)| := by rw [show m - l + (l - j) = m - j by ring]
    _ ≤ |m - l| + |l - j| := abs_add_le _ _
    _ ≤ _ := by rw [abs_of_nonneg (sub_nonneg.mpr hjl)]; linarith

/-- The finite-spin longitudinal boost mean differs from its classical
leading term by at most a fixed constant. -/
theorem sameTypeBoost_mean_error_le (γ j : ℝ) (hj : 1 ≤ j) :
    |sameTypeBoostCoeff γ j j * j - γ * j| ≤ |γ| := by
  have hp : 0 < j := by linarith
  have eq : sameTypeBoostCoeff γ j j * j - γ * j = -(γ * j / (j + 1)) := by
    unfold sameTypeBoostCoeff
    field_simp
    ring
  rw [eq, abs_neg, abs_div, abs_mul, abs_of_pos hp, abs_of_pos (by positivity : 0 < j + 1),
    div_le_iff₀ (by positivity)]
  exact mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)

@[simp]
theorem adjacentBoostCoeff_minimal (γ j : ℝ) : adjacentBoostCoeff γ j j = 0 := by
  simp [adjacentBoostCoeff]

end SpinSummability.GrowingCut
