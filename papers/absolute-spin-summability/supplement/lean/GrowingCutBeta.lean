import Mathlib.Tactic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Data.Nat.Choose.Basic

/-! Uniform finite-product estimate for the off-middle beta factor. -/
namespace SpinSummability.GrowingCut

noncomputable def betaFactor (n : ℝ) (m : ℕ) : ℝ :=
  2 * (1 + 1/n) * ∏ i ∈ Finset.range m,
    (n - m + 1 + i)/(n/2 - m + i)

private noncomputable def edgeNumerator (m : ℕ) : ℝ :=
  ∏ i ∈ Finset.range m, ((m : ℝ)+2+i)

private noncomputable def edgeDenominator (m : ℕ) : ℝ :=
  ∏ i ∈ Finset.range m, (1/2+(i : ℝ))

private theorem edgeNumerator_step (m : ℕ) :
    edgeNumerator (m+1) * ((m : ℝ)+2) =
      edgeNumerator m * (2*(m : ℝ)+2) * (2*(m : ℝ)+3) := by
  let f := fun i : ℕ => (m : ℝ)+2+i
  have h := (Finset.prod_range_succ' f m).symm.trans (Finset.prod_range_succ f m)
  have h' : ((m : ℝ)+2) * (∏ i ∈ Finset.range m, ((m : ℝ)+3+i)) =
      edgeNumerator m * (2*(m : ℝ)+2) := by
    unfold edgeNumerator
    rw [mul_comm ((m : ℝ)+2)]
    convert h using 2 <;> simp [f, Nat.cast_succ] <;> try ring
  rw [edgeNumerator, Finset.prod_range_succ]
  push_cast
  have hprod : (∏ i ∈ Finset.range m, ((m : ℝ)+1+2+i)) =
      ∏ i ∈ Finset.range m, ((m : ℝ)+3+i) := by
    apply Finset.prod_congr rfl
    intro i _
    ring
  rw [hprod]
  calc
    _ = (((m : ℝ)+2) * ∏ i ∈ Finset.range m, ((m : ℝ)+3+i)) *
        (2*(m : ℝ)+3) := by ring
    _ = _ := by rw [h']

private theorem edgeDenominator_step (m : ℕ) :
    edgeDenominator (m+1) = edgeDenominator m * (1/2+(m : ℝ)) := by
  rw [edgeDenominator, Finset.prod_range_succ]
  rfl

private theorem edge_identity (m : ℕ) :
    edgeNumerator m * (4*(m : ℝ)+4) =
      (4 : ℝ)^(m+1) * edgeDenominator m * (2*(m : ℝ)+1) := by
  induction m with
  | zero => norm_num [edgeNumerator, edgeDenominator]
  | succ m ih =>
    have hn := edgeNumerator_step m
    rw [edgeDenominator_step, pow_succ]
    push_cast
    nlinarith [congrArg (fun x : ℝ => x * 4) hn,
      congrArg (fun x : ℝ => x * (2*(m : ℝ)+3)) ih]

theorem betaFactor_at_edge (m : ℕ) : betaFactor (2*(m : ℝ)+1) m = 4^(m+1) := by
  have hd : 0 < edgeDenominator m := by
    unfold edgeDenominator
    exact Finset.prod_pos fun i _ => by positivity
  have hprod : (∏ i ∈ Finset.range m,
      (2*(m : ℝ)+1-m+1+i)/((2*(m : ℝ)+1)/2-m+i)) =
      edgeNumerator m / edgeDenominator m := by
    unfold edgeNumerator edgeDenominator
    rw [← Finset.prod_div_distrib]
    apply Finset.prod_congr rfl
    intro i _
    congr 1 <;> ring
  unfold betaFactor
  rw [hprod]
  have hn : 0 < 2*(m : ℝ)+1 := by positivity
  apply mul_right_cancel₀ (mul_ne_zero hn.ne' hd.ne')
  field_simp [hn.ne', hd.ne']
  nlinarith [edge_identity m]

/-- Increasing the doubled spin above its smallest off-middle value
can only decrease the beta factor. -/
theorem betaFactor_le (m : ℕ) {n : ℝ} (hn : 2*(m : ℝ)+1 ≤ n) :
    betaFactor n m ≤ 4^(m+1) := by
  have hn0 : 0 < 2*(m : ℝ)+1 := by positivity
  have hpos : 0 < n := hn0.trans_le hn
  rw [← betaFactor_at_edge m]
  unfold betaFactor
  apply mul_le_mul
  · have h := one_div_le_one_div_of_le hn0 hn
    linarith
  · apply Finset.prod_le_prod
    · intro i _
      have hb : 0 < n/2-(m : ℝ)+i := by linarith [Nat.cast_nonneg (α := ℝ) i]
      exact div_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) i]) hb.le
    · intro i hi
      have hi' : (i : ℝ) ≤ m := by
        exact_mod_cast (Finset.mem_range.mp hi).le
      have hb : 0 < n/2-(m : ℝ)+i := by linarith [Nat.cast_nonneg (α := ℝ) i]
      have hb0 : 0 < (2*(m : ℝ)+1)/2-m+i := by linarith [Nat.cast_nonneg (α := ℝ) i]
      apply (div_le_div_iff₀ hb hb0).mpr
      nlinarith [mul_nonneg (sub_nonneg.mpr hn) (show 0 ≤ (m : ℝ)+1-i by linarith)]
  · exact Finset.prod_nonneg fun i _ =>
      div_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) i])
        (by linarith [Nat.cast_nonneg (α := ℝ) i])
  · positivity

/-- Relate the reciprocal beta normalization and the exact beta integral's
denominator to the finite-product factor used in the bound. -/
theorem betaFactor_as_ratio (n m : ℕ) (hn : 2*m < n) :
    (((n+1)*n.choose m*m.factorial : ℕ) : ℝ) /
      (∏ i ∈ Finset.range (m+1), ((n : ℝ)/2-m+i)) = betaFactor n m := by
  have hm : m ≤ n := by omega
  have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0<n by omega)
  have ha : (∏ i ∈ Finset.range m, ((n : ℝ)-m+1+i)) = (n.choose m*m.factorial : ℕ) := by
    have h := Nat.ascFactorial_eq_factorial_mul_choose (n-m) m
    rw [Nat.ascFactorial_eq_prod_range] at h
    have hsum : n-m+m = n := Nat.sub_add_cancel hm
    rw [hsum] at h
    have hc := congrArg (fun z : ℕ => (z : ℝ)) h
    push_cast [Nat.cast_sub hm] at hc
    simpa [add_assoc, mul_comm] using hc
  have hd : 0 < ∏ i ∈ Finset.range m, ((n : ℝ)/2-m+i) := by
    apply Finset.prod_pos
    intro i _
    have h : 2*(m : ℝ) < n := by exact_mod_cast hn
    linarith [Nat.cast_nonneg (α := ℝ) i]
  rw [Finset.prod_range_succ]
  push_cast
  unfold betaFactor
  rw [Finset.prod_div_distrib, ha]
  push_cast
  have hcancel : (n : ℝ)/2-m+m = n/2 := by ring
  rw [hcancel]
  field_simp [ne_of_gt hn', ne_of_gt hd]

end SpinSummability.GrowingCut
