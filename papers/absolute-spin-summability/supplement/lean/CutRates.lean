import Mathlib.Tactic

/-! Rate constraints and overlaps for the full-width two-point cuts. -/
namespace SpinSummability

/-- A band about each broad-sector floor belongs to both estimates.
The uniform margin also allows small losses in converting dyadic bins to rates. -/
theorem cut32_overlap :
    (9/50 : ℝ) + 1/1000 < 23/125 ∧ (6/25 : ℝ) + 1/1000 < 105/424 := by
  norm_num

theorem cut41_overlap : (9/100 : ℝ) + 1/1000 < 23/250 := by
  norm_num

theorem cut32_rate_cover (u v : ℝ) :
    (9/50 ≤ u ∧ 6/25 ≤ v) ∨ u < 23/125 ∨ v < 105/424 := by
  by_cases h₁ : 9/50 ≤ u
  · by_cases h₂ : 6/25 ≤ v
    · exact Or.inl ⟨h₁, h₂⟩
    · exact Or.inr (Or.inr (by linarith [cut32_overlap.2]))
  · exact Or.inr (Or.inl (by linarith [cut32_overlap.1]))

theorem cut41_rate_cover (m : ℝ) : 9/100 ≤ m ∨ m < 23/250 := by
  by_cases hm : 9/100 ≤ m
  · exact Or.inl hm
  · exact Or.inr (by linarith [cut41_overlap])

def triangleSlack (a b c : ℝ) : ℝ :=
  min (a+b-c) (min (a+c-b) (b+c-a))

/-- The slack of the distances between three ordered fast labels is zero.
The proof below also handles a relabeling of the fast labels. -/
theorem triangleSlack_line (x y z : ℝ) :
    triangleSlack |x-y| |x-z| |y-z| = 0 := by
  simp only [triangleSlack, abs_eq_max_neg, min_def, max_def]
  split_ifs <;> linarith

/-- Independent error bounds on the three fast differences bound the
slow slack. Applied row by row, this gives the two restrictions used
in the broad 3+2 enumeration. -/
theorem slow_slack_le_difference_errors {x y z a b c ea eb ec : ℝ}
    (ha : abs (a - |x-y|) ≤ ea) (hb : abs (b - |x-z|) ≤ eb)
    (hc : abs (c - |y-z|) ≤ ec) :
    triangleSlack a b c ≤ ea + eb + ec := by
  have ha' := abs_le.mp ha
  have hb' := abs_le.mp hb
  have hc' := abs_le.mp hc
  have hz := triangleSlack_line x y z
  unfold triangleSlack at hz ⊢
  have habc := min_le_left (a+b-c) (min (a+c-b) (b+c-a))
  have hacb := (min_le_right (a+b-c) (min (a+c-b) (b+c-a))).trans (min_le_left _ _)
  have hbca := (min_le_right (a+b-c) (min (a+c-b) (b+c-a))).trans (min_le_right _ _)
  rcases min_cases (|x-y|+|x-z|-|y-z|) (min (|x-y|+|y-z|-|x-z|) (|x-z|+|y-z|-|x-y|)) with
    ⟨he, _⟩ | ⟨he, _⟩
  · rw [he] at hz
    linarith [ha'.2, hb'.2, hc'.1]
  · rw [he] at hz
    rcases min_cases (|x-y|+|y-z|-|x-z|) (|x-z|+|y-z|-|x-y|) with ⟨hr, _⟩ | ⟨hr, _⟩
    · rw [hr] at hz
      linarith [ha'.2, hb'.1, hc'.2]
    · rw [hr] at hz
      linarith [ha'.1, hb'.2, hc'.2]

end SpinSummability
