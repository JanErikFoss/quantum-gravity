import FourPoint

namespace FourPoint

private theorem ltFromRat (a b : Rat) : a < b ↔ (a : ℝ) < (b : ℝ) := Rat.cast_lt.symm
private theorem leFromRat (a b : Rat) : a ≤ b ↔ (a : ℝ) ≤ (b : ℝ) := Rat.cast_le.symm

private theorem castSwitch {i c i' c' : Prop}
    [Decidable i] [Decidable c] [Decidable i'] [Decidable c']
    (hi : i ↔ i') (hc : c ↔ c') (a b : Rat) :
    (↑(decaySwitch i c a b) : ℝ) = decaySwitch i' c' (a : ℝ) (b : ℝ) := by
  by_cases h : i
  · simp [decaySwitch, h, hi.mp h]
  · have h' : ¬ i' := fun h' => h (hi.mpr h')
    by_cases k : c
    · simp [decaySwitch, h, h', k, hc.mp k]
    · have k' : ¬ c' := fun k' => k (hc.mpr k')
      simp [decaySwitch, h, h', k, k']

private theorem castMixedOrdered (m h eta : Rat) :
    (↑(mixedOrdered m h eta) : ℝ) = mixedOrdered (m : ℝ) (h : ℝ) (eta : ℝ) := by
  have m₁ := ltFromRat (1/100) m
  have m₂ := leFromRat (1/100) m
  have m₃ := ltFromRat m (3/20)
  have m₄ := leFromRat m (3/20)
  have h₁ := ltFromRat (3/5) h
  have h₂ := leFromRat (3/5) h
  have h₃ := ltFromRat h (13/20)
  have h₄ := leFromRat h (13/20)
  have h₅ := ltFromRat h (7/20)
  have h₆ := leFromRat h (7/20)
  have e₁ := ltFromRat (3/4) eta
  have e₂ := leFromRat (3/4) eta
  have e₃ := ltFromRat (9/10) eta
  have e₄ := leFromRat (9/10) eta
  unfold mixedOrdered
  dsimp only
  simp only [Rat.cast_min, castSwitch e₁ e₂,
    castSwitch (e₃.and ((m₃.and h₃).or h₅)) (e₄.and ((m₄.and h₄).or h₆)),
    castSwitch (m₁.or h₁) (m₂.or h₂)]
  push_cast <;> rfl

private theorem castMixed (a b eta : Rat) :
    (↑(mixed a b eta) : ℝ) = mixed (a : ℝ) (b : ℝ) (eta : ℝ) := by
  unfold mixed
  rw [castMixedOrdered, Rat.cast_min, Rat.cast_max]

private theorem castFastSorted (xs : List Rat) :
    (↑(fastSorted xs) : ℝ) = fastSorted (xs.map (↑)) := by
  rcases xs with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, rest⟩⟩⟩⟩⟩
  · norm_num [fastSorted]
  · simp only [fastSorted, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    push_cast <;> rfl
  · simp only [fastSorted, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    push_cast <;> rfl
  · simp only [fastSorted, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    push_cast <;> rfl
  · simp only [fastSorted, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    rw [castSwitch (ltFromRat (1/20) d) (leFromRat (1/20) d)]
    push_cast <;> rfl
  · simp [fastSorted]

private theorem ratSort (xs : List Rat) :
    (xs.map ((↑) : Rat → ℝ)).mergeSort = xs.mergeSort.map (↑) :=
  mergeSort_map_eq (fun _ _ _ _ h => Rat.cast_mono h)

private theorem castFast (xs : List Rat) :
    (↑(fast xs) : ℝ) = fast (xs.map (↑)) := by
  simp only [fast, ratSort]
  exact castFastSorted _

private theorem castListSum (xs : List Rat) :
    (↑xs.sum : ℝ) = (xs.map (↑)).sum := by
  induction xs with
  | nil => simp
  | cons a xs ih => simp [ih]

private theorem castLatticeSaving (xs : List Rat) :
    (↑(latticeSaving xs) : ℝ) = latticeSaving (xs.map (↑)) := by
  simp only [latticeSaving, ratSort, castListSum, ← List.map_take, List.map_map, Function.comp_def]
  simp

theorem castBudget (eta : Rat) (ps : List (Rat × Rat)) (extra : Option Rat) :
    (↑(budget eta ps extra) : ℝ) =
      budget (eta : ℝ) (ps.map fun p => ((p.1 : ℝ), (p.2 : ℝ))) (extra.map (↑)) := by
  unfold budget
  dsimp only
  simp only [castFast, castLatticeSaving, castListSum, castMixed,
    Rat.cast_add, Rat.cast_sub, Rat.cast_mul, Rat.cast_div, Rat.cast_min,
    Rat.cast_natCast, Rat.cast_ofNat, List.length_map, Option.toList_map, List.map_append,
    List.map_map, Function.comp_def]
  push_cast [castFast, castLatticeSaving, castListSum, castMixed]
  rfl

private theorem rationalCuts :
    (grid.map ((↑) : Rat → ℝ)) = cutoffs := by
  simp only [grid, cutoffs, List.map_cons, List.map_nil]
  push_cast <;> rfl

theorem realRateScoreBound {n : Nat} (hn : n ≤ 3) (hasExtra : Bool)
    (x : RateCoordinate n → ℝ) (hx : rateDomain x) :
    rateScore hasExtra x ≤ -89/2000 := by
  classical
  apply rateScore_grid hasExtra _ x hx
  intro y hy hg
  have preimage (i : RateCoordinate n) : ∃ q : Rat, (q : ℝ) = y i := by
    have hmem := hg i
    rw [← rationalCuts] at hmem
    obtain ⟨q, _, hq⟩ := List.mem_map.mp hmem
    exact ⟨q, hq⟩
  choose q hq using preimage
  have hqDom : rateDomain q := by
    constructor
    · intro i
      have h := hy.1 i
      unfold unitInterval at h ⊢
      rw [← hq i] at h
      exact ⟨by exact_mod_cast h.1, by exact_mod_cast h.2⟩
    · intro i
      have h := hy.2 i
      unfold pairCompatible at h ⊢
      simp only [← hq (.inl (i, false)), ← hq (.inl (i, true)), ← hq (.inr false)] at h
      exact h.imp (by exact_mod_cast ·) (by exact_mod_cast ·)
  have hqAdm : admissible (q (.inr false)) (ratePairs q) (rateExtra hasExtra q) := by
    refine ⟨hqDom.1 _, by simpa [ratePairs] using hn, ?_, ?_⟩
    · intro p hp
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hp
      exact ⟨hqDom.1 _, hqDom.1 _, hqDom.2 i⟩
    · intro a ha
      cases hasExtra
      · simp [rateExtra] at ha
      · have he : a = q (.inr true) := by simpa [rateExtra] using ha
        exact he.symm ▸ hqDom.1 (.inr true)
  have hr := rationalBudgetBound hqAdm
  have hc : (↑(budget (q (.inr false)) (ratePairs q) (rateExtra hasExtra q)) : ℝ) ≤
      (-89/2000 : ℝ) := by exact_mod_cast hr
  rw [castBudget] at hc
  simpa [rateScore, ratePairs, rateExtra, List.map_ofFn, Function.comp_def, hq, apply_ite] using hc

/-- Exact upper exponent for all real rates, including boundary traces. -/
theorem realBudgetBound {eta : ℝ} {ps : List (ℝ × ℝ)} {extra : Option ℝ}
    (ha : admissible eta ps extra) : budget eta ps extra ≤ -89/2000 :=
  budgetBoundOfRateScore realRateScoreBound ha

theorem realMaximizingWitness :
    admissible (1 : ℝ) [(7/20, 7/20), (7/20, 7/20), (7/20, 7/20)] (some 1) ∧
    budget (1 : ℝ) [(7/20, 7/20), (7/20, 7/20), (7/20, 7/20)] (some 1) = -89/2000 := by
  constructor
  · norm_num [admissible, unitInterval, pairCompatible, List.mem_cons, Option.toList]
  · have hc := castBudget 1 [(7/20, 7/20), (7/20, 7/20), (7/20, 7/20)] (some 1)
    rw [maximizingWitness] at hc
    simp only [List.map_cons, List.map_nil, Option.map_some, Rat.cast_div, Rat.cast_ofNat,
      Rat.cast_one, Rat.cast_neg] at hc
    exact hc.symm

end FourPoint
