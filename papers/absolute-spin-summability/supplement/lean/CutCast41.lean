import CutCast
import CutLedger41
import CutSignedRankData

/-! Commutation of the 4+1 chart ledger with rational-to-real casting. -/
namespace SpinSummability.CutBudget

private abbrev cQ (a : Rat) : ℝ := a

theorem castCore41 (m g h : Rat) (sh : Shape41) :
    cQ (core41 m g h sh) = core41 (cQ m) (cQ g) (cQ h) sh := by
  cases sh <;> simp only [core41, Rat.cast_min, Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_ofNat]

theorem castSpare41 (L : Fin 4 → Rat) : cQ (spare41 L) = spare41 (cQ ∘ L) := by
  simp only [spare41,Rat.cast_min,Rat.cast_add,Rat.cast_div,Rat.cast_ofNat,Function.comp_apply]

private theorem castTriple (a b c : Rat) : cQ ∘ (![a,b,c] : Fin 3 → Rat) = ![cQ a,cQ b,cQ c] := by
  funext i
  fin_cases i <;> rfl

theorem castOuter41 (v h L : Rat) (p : Fin 3 → Rat) :
    cQ (outer41 v h L p) = outer41 (cQ v) (cQ h) (cQ L) (cQ ∘ p) := by
  by_cases e : v = h
  · subst v
    simp only [outer41, if_true, List.map_cons, List.map_nil, castLeastCut, castTriangleDecay,
      castTriple, Function.comp_apply]
  · have ne : cQ v ≠ cQ h := fun h => e (Rat.cast_injective h)
    simp only [outer41, if_neg e, if_neg ne, castTriangleDecay]

theorem castOuterStable41 (v h L : Rat) (p : Fin 3 → Rat) :
    cQ (outerStable41 v h L p) = outerStable41 (cQ v) (cQ h) (cQ L) (cQ ∘ p) := by
  simp only [outerStable41, Rat.cast_min, castOuter41, castTriple, Function.comp_apply]

private theorem castPrefixRankCost41 (rank : Finset (Fin 10) → ℕ) (seen : Finset (Fin 10))
    (w : Fin 10 → Rat) (xs : List (Fin 10)) :
    cQ (prefixRankCost (fun b => (rank b : Rat)) w seen xs) =
      prefixRankCost (fun b => (rank b : ℝ)) (cQ ∘ w) seen xs := by
  induction xs generalizing seen with
  | nil => simp only [prefixRankCost,Rat.cast_zero]
  | cons i xs ih =>
    simp only [prefixRankCost,Rat.cast_sub,Rat.cast_add,Rat.cast_mul,Rat.cast_natCast,Function.comp_apply,ih]

private theorem orderByRate_cast41 (w : Fin 10 → Rat) (xs : List (Fin 10)) :
    orderByRate (cQ ∘ w) xs = orderByRate w xs := by
  have hcmp : (fun (a b : Fin 10) => decide ((cQ ∘ w) a ≤ (cQ ∘ w) b)) =
      fun a b => decide (w a ≤ w b) := by funext a b; simp only [Function.comp_apply,cQ,Rat.cast_le]
  unfold orderByRate
  rw [hcmp]

theorem castWorstSignedFrom41 (tables : List SignedRankTable) (w : Fin 10 → Rat) :
    cQ (worstSignedCostFrom41 tables w) = worstSignedCostFrom41 tables (cQ ∘ w) := by
  induction tables with
  | nil => simp only [worstSignedCostFrom41,worstSortedRankCost,List.map_nil,List.foldr_nil,Rat.cast_zero]
  | cons a tables ih =>
    simp only [worstSignedCostFrom41,worstSortedRankCost,List.map_cons,List.foldr_cons] at ih ⊢
    have hmax (x y : Rat) : cQ (max x y) = max (cQ x) (cQ y) := Rat.cast_max _ _
    rw [hmax,castPrefixRankCost41,ih,orderByRate_cast41]

theorem castWorstSigned41 (w : Fin 10 → Rat) :
    cQ (worstSignedCost41 w) = worstSignedCost41 (cQ ∘ w) := castWorstSignedFrom41 _ _

private theorem castJoinedWeights41 (U : Fin 6 → Rat) (L : Fin 4 → Rat) :
    cQ ∘ joinedWeights41 U L = joinedWeights41 (cQ ∘ U) (cQ ∘ L) := by
  funext i
  fin_cases i <;> rfl

private theorem castAtlasFast41 (sh : Shape41) (U p : Fin 6 → Rat) (L : Fin 4 → Rat) :
    cQ (atlasFast41 sh U p L) = atlasFast41 sh (cQ ∘ U) (cQ ∘ p) (cQ ∘ L) := by
  simp only [atlasFast41, Rat.cast_add, Rat.cast_sub, Rat.cast_mul, Rat.cast_div, Rat.cast_ofNat,
    castSumOfFnCut, castTreeCost]
  rfl

private theorem castAtlasOuter41 (sh : Shape41) (U p : Fin 6 → Rat) (L : Fin 4 → Rat) :
    cQ (atlasOuter41 sh U p L) = atlasOuter41 sh (cQ ∘ U) (cQ ∘ p) (cQ ∘ L) := by
  let a := fun f : Fin 4 => outerStable41 (U (rowSlots41 sh f 0)) (U (rowSlots41 sh f 1)) (L f)
    (rowRates41 sh p f)
  let b := fun f : Fin 4 => outerStable41 ((cQ ∘ U) (rowSlots41 sh f 0)) ((cQ ∘ U) (rowSlots41 sh f 1))
    ((cQ ∘ L) f) (rowRates41 sh (cQ ∘ p) f)
  have h : cQ ∘ a = b := funext fun f => castOuterStable41 _ _ _ _
  change cQ (List.ofFn a).sum = (List.ofFn b).sum
  have hsum : cQ (List.ofFn a).sum = (List.ofFn (cQ ∘ a)).sum := castSumOfFnCut a
  rw [hsum,h]

theorem castAtlasBudget41 (sh : Shape41) (m g h : Rat) (p : Fin 6 → Rat) (L : Fin 4 → Rat) :
    cQ (atlasBudget41 worstSignedCost41 sh m g h p L) =
      atlasBudget41 worstSignedCost41 sh (cQ m) (cQ g) (cQ h) (cQ ∘ p) (cQ ∘ L) := by
  simp only [atlasBudget41, atlasBudgetWithSlowValue41, Rat.cast_add,Rat.cast_sub,castAtlasFast41,
    castWorstSigned41,castJoinedWeights41,castCore41,castSpare41,castAtlasOuter41,chartRates41_map]

theorem compatible41_of_cast {U p : Fin 6 → Rat} {L : Fin 4 → Rat} (hu : oldUltra41 U)
    (hc : compatible41 (cQ ∘ U) (cQ ∘ p) (cQ ∘ L)) : compatible41 U p L := by
  refine ⟨hu,?_,?_⟩
  · intro i
    rcases hc.2.1 i with ⟨ha,hb,hc,hd⟩
    have h9 : ((9/100 : Rat) : ℝ) = 9/100 := by norm_num
    exact ⟨Rat.cast_le.mp (h9.symm ▸ ha),Rat.cast_le.mp (by simpa only [Rat.cast_one] using hb),
      Rat.cast_le.mp (by simpa only [Rat.cast_zero] using hc),Rat.cast_le.mp hd⟩
  · intro f
    rcases hc.2.2 f with ⟨ha,hb,hc⟩
    refine ⟨Rat.cast_le.mp (by simpa only [Rat.cast_zero] using ha),?_,?_⟩
    · have hmin : cQ (faceMinimum41 U f) = faceMinimum41 (cQ ∘ U) f := by
        simp only [faceMinimum41,cQ,Rat.cast_min,Function.comp_apply]
      exact Rat.cast_le.mp (show cQ (L f) ≤ cQ (faceMinimum41 U f) by rw [hmin]; exact hb)
    · have hmax : cQ (faceMaximum41 p f) = faceMaximum41 (cQ ∘ p) f := by
        simp only [faceMaximum41,cQ,Rat.cast_max,Function.comp_apply]
      exact Rat.cast_le.mp (show cQ (L f) ≤ cQ (faceMaximum41 p f) by rw [hmax]; exact hc)

end SpinSummability.CutBudget
