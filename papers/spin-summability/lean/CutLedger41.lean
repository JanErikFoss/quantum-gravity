import CutGraphRank
import CutLayout41

/-! Assemble the distinct lattice and angular savings on each closed
4+1 chart. The signed lattice coefficient has an explicit interface. -/
namespace SpinSummability.CutBudget

open FourPoint

section Budget
variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

def joinedWeights41 (U : Fin 6 → R) (L : Fin 4 → R) : Fin 10 → R := Fin.append U L

def rowRates41 (sh : Shape41) (p : Fin 6 → R) (f : Fin 4) : Fin 3 → R :=
  p ∘ rowSlots41 sh f

def atlasFast41 (sh : Shape41) (U p : Fin 6 → R) (L : Fin 4 → R) : R :=
  11+3*(List.ofFn U).sum+treeCost graph41 p+(List.ofFn p).sum/2
    -(List.ofFn (fun f => U (rowSlots41 sh f 1))).sum
    -(List.ofFn (fun f => U (rowSlots41 sh f 0))).sum+(List.ofFn L).sum/2

def atlasOuter41 (sh : Shape41) (U p : Fin 6 → R) (L : Fin 4 → R) : R :=
  (List.ofFn fun f => outerStable41 (U (rowSlots41 sh f 0)) (U (rowSlots41 sh f 1))
    (L f) (rowRates41 sh p f)).sum

def atlasBudgetWithSlowValue41 (sh : Shape41) (m g h : R) (p : Fin 6 → R) (L : Fin 4 → R) (q : R) : R :=
  let U := chartRates41 sh m g h
  atlasFast41 sh U p L + q - (core41 m g h sh + spare41 L + atlasOuter41 sh U p L)

def atlasBudget41 (slow : (Fin 10 → R) → R) (sh : Shape41) (m g h : R)
    (p : Fin 6 → R) (L : Fin 4 → R) : R :=
  atlasBudgetWithSlowValue41 sh m g h p L (slow (joinedWeights41 (chartRates41 sh m g h) L))

theorem atlasBudget41_eq_ledger (slow : (Fin 10 → R) → R) (sh : Shape41) (m g h : R)
    (p : Fin 6 → R) (L : Fin 4 → R) :
    atlasBudget41 slow sh m g h p L =
      let U := chartRates41 sh m g h
      broadBudget41 (List.ofFn U) p L (fun f => U (rowSlots41 sh f 0)) (fun f => U (rowSlots41 sh f 1))
        (slow (joinedWeights41 U L)) (core41 m g h sh + spare41 L) (atlasOuter41 sh U p L) := by
  unfold atlasBudget41 atlasBudgetWithSlowValue41 atlasFast41 broadBudget41
  ring

private theorem sumFnBlend41 {n : ℕ} (t : R) (l r : Fin n → R) :
    (List.ofFn (fun i => blendRate t (l i) (r i))).sum = blendRate t (List.ofFn l).sum (List.ofFn r).sum := by
  simp only [List.sum_ofFn, blendRate, Finset.sum_add_distrib, Finset.mul_sum]

theorem chartRates41_blend (sh : Shape41) (t ml gl hl mr gr hr : R) :
    chartRates41 sh (blendRate t ml mr) (blendRate t gl gr) (blendRate t hl hr) =
      fun i => blendRate t (chartRates41 sh ml gl hl i) (chartRates41 sh mr gr hr i) := by
  cases sh <;> funext i <;> fin_cases i <;> rfl

theorem joinedWeights41_blend (t : R) (Ul Ur : Fin 6 → R) (Ll Lr : Fin 4 → R) :
    joinedWeights41 (fun i => blendRate t (Ul i) (Ur i)) (fun i => blendRate t (Ll i) (Lr i)) =
      fun i => blendRate t (joinedWeights41 Ul Ll i) (joinedWeights41 Ur Lr i) := by
  funext i
  fin_cases i <;> rfl

theorem atlasFast41_blend (sh : Shape41) (t : R) (Ul Ur pl pr : Fin 6 → R) (Ll Lr : Fin 4 → R)
    (hp : ∀ i j, blendRate t (pl i) (pr i) ≤ blendRate t (pl j) (pr j) → pl i ≤ pl j ∧ pr i ≤ pr j) :
    atlasFast41 sh (fun i => blendRate t (Ul i) (Ur i)) (fun i => blendRate t (pl i) (pr i))
      (fun i => blendRate t (Ll i) (Lr i)) =
        blendRate t (atlasFast41 sh Ul pl Ll) (atlasFast41 sh Ur pr Lr) := by
  have htree : treeCost graph41 (fun i => blendRate t (pl i) (pr i)) =
      blendRate t (treeCost graph41 pl) (treeCost graph41 pr) := treeCost_blend graph41 graph41_rankAudit pl pr t hp
  simp only [atlasFast41, sumFnBlend41, htree]
  unfold blendRate
  ring

theorem atlasOuter41_secant {t : R} (ht : 0 < t) (hu : t < 1) (sh : Shape41)
    (ml gl hl mr gr hr : R) (pl pr : Fin 6 → R) (Ll Lr : Fin 4 → R)
    (hml : ml ≤ gl) (hgl : gl ≤ hl) (hmr : mr ≤ gr) (hgr : gr ≤ hr) (hp : SameRateOrder pl pr) :
    lowerSecant t (atlasOuter41 sh (chartRates41 sh ml gl hl) pl Ll)
      (atlasOuter41 sh (chartRates41 sh (blendRate t ml mr) (blendRate t gl gr) (blendRate t hl hr))
        (fun i => blendRate t (pl i) (pr i)) (fun i => blendRate t (Ll i) (Lr i)))
      (atlasOuter41 sh (chartRates41 sh mr gr hr) pr Lr) := by
  rw [chartRates41_blend]
  simp only [lowerSecant, atlasOuter41, List.sum_ofFn, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro f _
  exact outerStable41_secant ht hu
    (chartRates41 sh ml gl hl (rowSlots41 sh f 0)) (chartRates41 sh ml gl hl (rowSlots41 sh f 1)) (Ll f)
    (chartRates41 sh mr gr hr (rowSlots41 sh f 0)) (chartRates41 sh mr gr hr (rowSlots41 sh f 1)) (Lr f)
    (rowRates41 sh pl f) (rowRates41 sh pr f) (fun i j => hp (rowSlots41 sh f i) (rowSlots41 sh f j))
    (faceOrdered41_layout sh hml hgl f) (faceOrdered41_layout sh hmr hgr f)

/-- The full exponent is bounded by the larger endpoint exponent along
a closed ordering chamber. The signed rank cost supplies the single
upper-secant hypothesis, while all daughter savings are lower secants. -/
theorem atlasBudget41_chamber_le_max {t : R} (ht : 0 < t) (hu : t < 1)
    (slow : (Fin 10 → R) → R) (sh : Shape41) (ml gl hl mr gr hr : R)
    (pl pr : Fin 6 → R) (Ll Lr : Fin 4 → R)
    (hml : ml ≤ gl) (hgl : gl ≤ hl) (hmr : mr ≤ gr) (hgr : gr ≤ hr)
    (hp : ∀ i j, blendRate t (pl i) (pr i) ≤ blendRate t (pl j) (pr j) → pl i ≤ pl j ∧ pr i ≤ pr j)
    (hs : upperSecant t (slow (joinedWeights41 (chartRates41 sh ml gl hl) Ll))
      (slow (fun i => blendRate t (joinedWeights41 (chartRates41 sh ml gl hl) Ll i)
        (joinedWeights41 (chartRates41 sh mr gr hr) Lr i)))
      (slow (joinedWeights41 (chartRates41 sh mr gr hr) Lr))) :
    atlasBudget41 slow sh (blendRate t ml mr) (blendRate t gl gr) (blendRate t hl hr)
        (fun i => blendRate t (pl i) (pr i)) (fun i => blendRate t (Ll i) (Lr i)) ≤
      max (atlasBudget41 slow sh ml gl hl pl Ll) (atlasBudget41 slow sh mr gr hr pr Lr) := by
  have hpo : SameRateOrder pl pr := fun i j =>
    (le_total (blendRate t (pl i) (pr i)) (blendRate t (pl j) (pr j))).imp (hp i j) (hp j i)
  have hd := lowerSecant_add (lowerSecant_add (core41_secant ht.le hu.le ml gl hl mr gr hr sh)
      (spare41_secant ht.le hu.le Ll Lr))
    (atlasOuter41_secant ht hu sh ml gl hl mr gr hr pl pr Ll Lr hml hgl hmr hgr hpo)
  have hfast := atlasFast41_blend sh t (chartRates41 sh ml gl hl) (chartRates41 sh mr gr hr) pl pr Ll Lr hp
  have hab : upperSecant t (atlasBudget41 slow sh ml gl hl pl Ll)
      (atlasBudget41 slow sh (blendRate t ml mr) (blendRate t gl gr) (blendRate t hl hr)
        (fun i => blendRate t (pl i) (pr i)) (fun i => blendRate t (Ll i) (Lr i)))
      (atlasBudget41 slow sh mr gr hr pr Lr) := by
    simp only [upperSecant, atlasBudget41, atlasBudgetWithSlowValue41, chartRates41_blend, hfast,joinedWeights41_blend]
    unfold upperSecant at hs
    unfold lowerSecant at hd
    rw [chartRates41_blend] at hd
    unfold blendRate at *
    linarith only [hs,hd]
  exact hab.trans (add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) (sub_nonneg.mpr hu.le))
    (mul_le_mul_of_nonneg_left (le_max_right _ _) ht.le) |>.trans_eq (by ring))

end Budget

end SpinSummability.CutBudget
