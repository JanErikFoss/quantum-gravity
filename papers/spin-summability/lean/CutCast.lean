import CutBudgets
import Mathlib.Data.Real.Basic

/-! The real and rational cut ledgers agree at the exact grid points. -/
namespace SpinSummability.CutBudget

private abbrev cR (q : Rat) : ℝ := q

private theorem castFoldMin (xs : List Rat) (a : Rat) :
    cR (xs.foldl min a) = (xs.map cR).foldl min (cR a) := by
  induction xs generalizing a with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons, List.foldl_cons, ih, Rat.cast_min]

theorem castLeastCut (xs : List Rat) : cR (least xs) = least (xs.map cR) := by
  simpa only [least, Rat.cast_ofNat] using castFoldMin xs 100

theorem castSquareSwitch32 (s a b : Rat) :
    cR (squareSwitch32 s a b) = squareSwitch32 (cR s) (cR a) (cR b) := by
  have hhalf : cR (1/2 : Rat) = (1/2 : ℝ) := by norm_num [cR]
  have h₁ : cR s < 1/2 ↔ s < 1/2 := by rw [← hhalf]; exact Rat.cast_lt
  have h₂ : cR s = 1/2 ↔ s = 1/2 := by rw [← hhalf]; exact Rat.cast_inj
  by_cases hlt : s < 1/2
  · simp only [squareSwitch32, if_pos hlt, if_pos (h₁.mpr hlt)]
  · by_cases heq : s = 1/2
    · simp only [squareSwitch32, if_neg hlt, if_neg (mt h₁.mp hlt), if_pos heq, if_pos (h₂.mpr heq),
        Rat.cast_min, Rat.cast_add, Rat.cast_div, Rat.cast_ofNat]
    · simp only [squareSwitch32, if_neg hlt, if_neg (mt h₁.mp hlt), if_neg heq, if_neg (mt h₂.mp heq),
        Rat.cast_add, Rat.cast_div, Rat.cast_ofNat]

set_option maxHeartbeats 4000000 in
theorem castTriangleDecay (h v L : Rat) (p : Fin 3 → Rat) :
    cR (triangleDecay h v L p) = triangleDecay (cR h) (cR v) (cR L) (cR ∘ p) := by
  simp (config := { decide := true }) only [triangleDecay, trianglePowers, castLeastCut,
    List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil, List.nil_append, List.cons_append,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_succ, Matrix.vecHead, Matrix.vecTail, Function.comp_apply,
    if_true, if_false, Rat.cast_min, Rat.cast_max, Rat.cast_add, Rat.cast_sub, Rat.cast_div,
    Rat.cast_mul, Rat.cast_ofNat, Rat.cast_one, Rat.cast_zero]

set_option maxHeartbeats 4000000 in
theorem castSquareDecay32 (u v : Rat) (p : Fin 4 → Rat) :
    cR (squareDecay32 u v p) = squareDecay32 (cR u) (cR v) (cR ∘ p) := by
  simp (config := { decide := true }) only [squareDecay32, squarePowers, castSquareSwitch32, castLeastCut,
    List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil, List.nil_append, List.cons_append,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.cons_val_succ, Matrix.vecHead, Matrix.vecTail, Function.comp_apply,
    Rat.cast_min, Rat.cast_max, Rat.cast_add, Rat.cast_sub, Rat.cast_div, Rat.cast_mul,
    Rat.cast_ofNat, Rat.cast_one, Rat.cast_zero]

theorem castTreeCost {n l : ℕ} (edges : List (Fin n × Fin n × Fin l)) (p : Fin l → Rat) :
    cR (treeCost edges p) = treeCost edges (cR ∘ p) := by
  have hcmp : (fun (a b : Fin n × Fin n × Fin l) => decide (p a.2.2 ≤ p b.2.2)) =
      fun a b => decide (cR (p a.2.2) ≤ cR (p b.2.2)) := by
    funext a b
    simp only [cR, Rat.cast_le]
  unfold treeCost
  rw [hcmp]
  rw [show (fun (a b : Fin n × Fin n × Fin l) => decide ((cR ∘ p) a.2.2 ≤ (cR ∘ p) b.2.2)) =
    (fun a b => decide (cR (p a.2.2) ≤ cR (p b.2.2))) from rfl]
  simpa only [List.map_map] using
    map_list_sum (Rat.castHom ℝ) ((forestEdges (edges.mergeSort (fun a b =>
      decide (cR (p a.2.2) ≤ cR (p b.2.2))))).map p)

theorem castRatesSortedSquare (a b c d : Rat) :
    cR ∘ ratesSortedSquare a b c d = ratesSortedSquare (cR a) (cR b) (cR c) (cR d) := by
  funext i
  fin_cases i
  · exact Rat.cast_min _ _
  · exact Rat.cast_max _ _
  · exact Rat.cast_min _ _
  · exact Rat.cast_max _ _

theorem castFastRow32 (p : Fin 9 → Rat) (b : Bool) :
    cR ∘ fastRow32 p b = fastRow32 (cR ∘ p) b := by
  funext i
  cases b <;> fin_cases i <;> rfl

theorem castBroadSquare32 (u v h : Rat) (p : Fin 9 → Rat) :
    cR (broadSquare32 u v h p) = broadSquare32 (cR u) (cR v) (cR h) (cR ∘ p) := by
  simp only [broadSquare32, squareRows32, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, Rat.cast_zero, Rat.cast_add, castSquareDecay32, castRatesSortedSquare,
    Function.comp_apply]

theorem castBroadTriangle32 (v h L : Rat) (p : Fin 9 → Rat) :
    cR (broadTriangle32 v h L p) = broadTriangle32 (cR v) (cR h) (cR L) (cR ∘ p) := by
  simp only [broadTriangle32, Rat.cast_add, castTriangleDecay, castFastRow32]

theorem castSumOfFnCut {n : ℕ} (f : Fin n → Rat) :
    cR ((List.ofFn f).sum) = (List.ofFn (cR ∘ f)).sum := by
  simpa only [List.map_ofFn] using map_list_sum (Rat.castHom ℝ) (List.ofFn f)

theorem castShellNumerator32 (u v h : Rat) (p : Fin 9 → Rat) :
    cR (shellNumerator32 u v h p) = shellNumerator32 (cR u) (cR v) (cR h) (cR ∘ p) := by
  have hU (j : Fin 4) : cR ((![u,v,h,h] : Fin 4 → Rat) j) =
      (![cR u,cR v,cR h,cR h] : Fin 4 → ℝ) j := by fin_cases j <;> rfl
  have hU' : cR ∘ (fun i : Fin 9 => (![u,v,h,h] : Fin 4 → Rat) (mixedOwner32 i)) =
      fun i => (![cR u,cR v,cR h,cR h] : Fin 4 → ℝ) (mixedOwner32 i) :=
    funext (fun i => hU (mixedOwner32 i))
  simp only [shellNumerator32, Rat.cast_add, Rat.cast_mul, Rat.cast_sub, Rat.cast_div,
    Rat.cast_ofNat, castTreeCost, castSumOfFnCut, hU']

theorem castBroadBudget32 (u v h L : Rat) (p : Fin 9 → Rat) :
    cR (broadBudget32 u v h L p) = broadBudget32 (cR u) (cR v) (cR h) (cR L) (cR ∘ p) := by
  simp only [broadBudget32, Rat.cast_add, Rat.cast_mul, Rat.cast_sub, Rat.cast_div, Rat.cast_ofNat,
    castShellNumerator32, castBroadSquare32, castBroadTriangle32]

theorem castRowMax32 (p : Fin 9 → Rat) (b : Bool) :
    cR (rowMax32 p b) = rowMax32 (cR ∘ p) b := by
  dsimp only [rowMax32]
  simp only [Rat.cast_max, ← castFastRow32, Function.comp_apply]

theorem compatible32_of_cast {u v h L : Rat} {p : Fin 9 → Rat}
    (hc : compatible32 (cR u) (cR v) (cR h) (cR L) (cR ∘ p)) : compatible32 u v h L p := by
  rcases hc with ⟨hu₀,hu₁,hv₀,hvh,hh,hL,hLv,hLr₁,hLr₂,hp⟩
  have hU (j : Fin 4) :
      (![cR u,cR v,cR h,cR h] : Fin 4 → ℝ) j = cR ((![u,v,h,h] : Fin 4 → Rat) j) := by
    fin_cases j <;> rfl
  refine ⟨?_,?_,?_,Rat.cast_le.mp hvh,?_,?_,Rat.cast_le.mp hLv,?_,?_,?_⟩
  · have h9 : ((9/50 : Rat) : ℝ) = 9/50 := by norm_num
    exact Rat.cast_le.mp (h9.symm ▸ hu₀)
  · exact Rat.cast_le.mp (by simpa only [Rat.cast_one] using hu₁)
  · have h6 : ((6/25 : Rat) : ℝ) = 6/25 := by norm_num
    exact Rat.cast_le.mp (h6.symm ▸ hv₀)
  · exact Rat.cast_le.mp (by simpa only [Rat.cast_one] using hh)
  · exact Rat.cast_le.mp (by simpa only [Rat.cast_zero] using hL)
  · exact Rat.cast_le.mp (by simpa only [← castRowMax32] using hLr₁)
  · exact Rat.cast_le.mp (by simpa only [← castRowMax32] using hLr₂)
  · intro i
    exact ⟨Rat.cast_le.mp (by simpa only [Rat.cast_zero] using (hp i).1),
      Rat.cast_le.mp (by simpa only [hU] using (hp i).2)⟩

end SpinSummability.CutBudget
