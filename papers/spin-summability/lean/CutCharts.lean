import CutBudgets

/-! Closed rate charts for the genuinely six-dimensional old-label side of
the 4+1 cut. Only the order type, not a discretization of the rates, is
enumerated for the classification. -/
namespace SpinSummability.CutBudget

def edgeOrder41 (p : List (Fin 4)) (i : Fin 6) : Fin 6 :=
  let (a,b,_) := graph41[i.val]!
  let lo := min p[a.val]! p[b.val]!
  let hi := max p[a.val]! p[b.val]!
  ((graph41.find? fun (x,y,_) => x = lo && y = hi).map (fun e => e.2.2)).getD 0

def vertexOrders41 : List (List (Fin 4)) := (List.ofFn (id : Fin 4 → Fin 4)).permutations

theorem bijective_edgeOrder41 (p : List (Fin 4)) (hp : p ∈ vertexOrders41) :
    Function.Bijective (edgeOrder41 p) := by
  have h : vertexOrders41.all
      (fun o => decide (List.ofFn (edgeOrder41 o)).Nodup) = true := by decide +native
  have hi := List.nodup_ofFn.mp (of_decide_eq_true (List.all_eq_true.mp h p hp))
  exact ⟨hi, (Finite.injective_iff_surjective.mp hi)⟩

def lowIndex41 : Shape41 → Fin 6
  | .star => 3
  | _ => 0

def midIndex41 : Shape41 → Fin 6
  | .star => 4
  | .square => 5
  | .diamond => 1

def topIndex41 : Shape41 → Fin 6
  | .star => 0
  | _ => 1

def commonIndex41 : Shape41 → Fin 6 → Fin 6
  | .star => ![0,0,0,3,4,4]
  | .square => ![0,1,1,1,1,5]
  | .diamond => ![0,1,1,1,1,1]

def ClosedChart41 {R : Type*} [LE R] (u : Fin 6 → R) (sh : Shape41) : Prop :=
  u (lowIndex41 sh) ≤ u (midIndex41 sh) ∧ u (midIndex41 sh) ≤ u (topIndex41 sh) ∧
    ∀ e, u e = u (commonIndex41 sh e)

def UltraFace {R : Type*} [LinearOrder R] (x y z : R) : Prop :=
  x ≤ max y z ∧ y ≤ max x z ∧ z ≤ max x y

instance {R : Type*} [LinearOrder R] (x y z : R) : Decidable (UltraFace x y z) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

def oldUltra41 {R : Type*} [LinearOrder R] (u : Fin 6 → R) : Prop :=
  ∀ i : Fin 4, UltraFace (u (face41 i)[0]!) (u (face41 i)[1]!) (u (face41 i)[2]!)

instance {R : Type*} [LinearOrder R] (u : Fin 6 → R) : Decidable (oldUltra41 u) :=
  inferInstanceAs (Decidable (∀ i : Fin 4, UltraFace (u (face41 i)[0]!) (u (face41 i)[1]!) (u (face41 i)[2]!)))

instance {R : Type*} [LinearOrder R] (u : Fin 6 → R) (sh : Shape41) :
    Decidable (ClosedChart41 u sh) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ ∀ e : Fin 6, u e = u (commonIndex41 sh e)))

def shapes41 : List Shape41 := [.star,.square,.diamond]

def chartCheck41 (u : Fin 6 → Fin 7) : Bool :=
  !decide (oldUltra41 u) ||
    vertexOrders41.any (fun p => shapes41.any (fun sh => decide (ClosedChart41 (u ∘ edgeOrder41 p) sh)))

theorem check_all_orders41 :
    (rateVectors 6 (fun _ => List.ofFn (id : Fin 7 → Fin 7))).all chartCheck41 = true := by
  decide +native

def rankRate41 {R : Type*} [LinearOrder R] (u : Fin 6 → R) (i : Fin 6) : Fin 7 :=
  ⟨(Finset.univ.filter fun j => u j < u i).card,
    Nat.lt_succ_iff.mpr (by simpa using Finset.card_le_univ (Finset.univ.filter fun j => u j < u i))⟩

theorem rankRate41_le_iff {R : Type*} [LinearOrder R] (u : Fin 6 → R) (i j : Fin 6) :
    rankRate41 u i ≤ rankRate41 u j ↔ u i ≤ u j := by
  classical
  have le_forward (i j : Fin 6) (h : u i ≤ u j) : rankRate41 u i ≤ rankRate41 u j := by
    change (Finset.univ.filter fun k => u k < u i).card ≤
      (Finset.univ.filter fun k => u k < u j).card
    exact Finset.card_le_card fun k hk => Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (Finset.mem_filter.mp hk).2.trans_le h⟩
  constructor
  · intro h
    by_contra! hn
    have hs : (Finset.univ.filter fun k => u k < u j) ⊂ (Finset.univ.filter fun k => u k < u i) := by
      apply Finset.ssubset_iff_subset_ne.mpr
      refine ⟨?_,?_⟩
      · intro k hk
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hk).2.trans hn⟩
      · intro he
        have hj : j ∈ Finset.univ.filter (fun k => u k < u i) := by simp [hn]
        rw [← he] at hj
        simp at hj
    exact (not_lt_of_ge h) (Finset.card_lt_card hs)
  · exact le_forward i j

/-- Every closed ultrametric direction, with arbitrary real-valued rates,
belongs to one of the star, square or diamond charts after relabeling. -/
theorem covering_charts41 {R : Type*} [LinearOrder R] (u : Fin 6 → R) (hu : oldUltra41 u) :
    ∃ p ∈ vertexOrders41, ∃ sh, ClosedChart41 (u ∘ edgeOrder41 p) sh := by
  have hmem : rankRate41 u ∈ rateVectors 6 (fun _ => List.ofFn (id : Fin 7 → Fin 7)) :=
    (mem_rateVectors ..).mpr (fun i => List.mem_ofFn.mpr ⟨rankRate41 u i,rfl⟩)
  have ha := List.all_eq_true.mp check_all_orders41 _ hmem
  have hru : oldUltra41 (rankRate41 u) := by
    intro i
    have hh := hu i
    simpa only [UltraFace, le_max_iff, rankRate41_le_iff] using hh
  simp only [chartCheck41, hru, decide_true, Bool.not_true, Bool.false_or] at ha
  obtain ⟨p,hp,hs⟩ := List.any_eq_true.mp ha
  obtain ⟨sh,_,hh⟩ := List.any_eq_true.mp hs
  have hhc : ClosedChart41 (rankRate41 u ∘ edgeOrder41 p) sh := of_decide_eq_true hh
  refine ⟨p,hp,sh, (rankRate41_le_iff u _ _).mp hhc.1,
    (rankRate41_le_iff u _ _).mp hhc.2.1, ?_⟩
  intro e
  exact le_antisymm ((rankRate41_le_iff u _ _).mp (hhc.2.2 e).le)
    ((rankRate41_le_iff u _ _).mp (hhc.2.2 e).ge)

/-- The closed charts use exactly the layouts fed to the numerical audit. -/
theorem chart_eq_profile41 {R : Type*} [LE R] [Inhabited R] {u : Fin 6 → R}
    {sh : Shape41} (h : ClosedChart41 u sh) (i : Fin 6) :
    u i = (profile41 (u (lowIndex41 sh)) (u (midIndex41 sh)) (u (topIndex41 sh)) sh)[i.val]! := by
  exact (h.2.2 i).trans (by cases sh <;> fin_cases i <;> rfl)

end SpinSummability.CutBudget
