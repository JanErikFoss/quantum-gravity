import CutBudgets
import CutOrderedCost

/-! Relate the fast lattice forest implementation to a prefix rank on
sets of edges, so that numerical tie-breaking is not an extra assumption. -/
namespace SpinSummability.CutBudget

abbrev CutEdge (n l : ℕ) := Fin n × Fin n × Fin l
abbrev CutForest (n l : ℕ) := (Fin n → Fin n) × List (Fin l)

def edgeSlot {n l : ℕ} (e : CutEdge n l) : Fin l := e.2.2

def stepForest {n l : ℕ} (state : CutForest n l) (e : CutEdge n l) : CutForest n l :=
  let a := state.1 e.1
  let b := state.1 e.2.1
  if a = b then state else ((fun k => if state.1 k = a then b else state.1 k), edgeSlot e :: state.2)

theorem forestEdges_fold {n l : ℕ} (xs : List (CutEdge n l)) :
    forestEdges xs = (xs.foldl stepForest (id, [])).2 := by
  unfold forestEdges stepForest
  congr 2

def graphRank {n l : ℕ} (graph : List (CutEdge n l)) (seen : Finset (Fin l)) : ℕ :=
  (forestEdges (graph.filter (fun e => decide (edgeSlot e ∈ seen)))).length

/-- Check the size of every prefix forest against the rank of the
underlying set of edges in a canonical order. -/
def checkForestWalk {n l : ℕ} (rank : Finset (Fin l) → ℕ)
    (seen : Finset (Fin l)) (state : CutForest n l) : List (CutEdge n l) → Bool
  | [] => true
  | e::xs =>
    let next := stepForest state e
    let seen' := insert (edgeSlot e) seen
    decide (rank seen' = next.2.length) && checkForestWalk rank seen' next xs

def graphRankAudit {n l : ℕ} (graph : List (CutEdge n l)) : Bool :=
  graph.permutations.all (checkForestWalk (graphRank graph) ∅ (id, []))

section Cost
variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem forestWalk_cost {n l : ℕ} (rank : Finset (Fin l) → ℕ) (w : Fin l → R)
    (seen : Finset (Fin l)) (state : CutForest n l) (xs : List (CutEdge n l))
    (hstart : rank seen = state.2.length) (hwalk : checkForestWalk rank seen state xs = true) :
    (((xs.foldl stepForest state).2).map w).sum =
      (state.2.map w).sum + prefixRankCost (fun s => (rank s : R)) w seen (xs.map edgeSlot) := by
  induction xs generalizing seen state with
  | nil => simp [prefixRankCost]
  | cons e xs ih =>
    simp only [checkForestWalk, Bool.and_eq_true, decide_eq_true_eq] at hwalk
    obtain ⟨hs,hw⟩ := hwalk
    simp only [List.foldl_cons, List.map_cons, prefixRankCost]
    rw [ih _ _ hs hw, hstart, hs]
    dsimp only [stepForest]
    split
    · simp
    · simp only [List.map_cons, List.length_cons, List.sum_cons, Nat.cast_add, Nat.cast_one]
      ring

/-- The executable greedy tree cost equals the set-rank cost on the
same rate profile, including when rates tie. -/
theorem treeCost_eq_rankCost {n l : ℕ} (graph : List (CutEdge n l)) (w : Fin l → R)
    (hc : graphRankAudit graph = true) :
    treeCost graph w = prefixRankCost (fun s => (graphRank graph s : R)) w ∅
      (orderByRate w (graph.map edgeSlot)) := by
  let xs := orderByRate (w ∘ edgeSlot) graph
  have hx : xs.Perm graph := orderByRate_perm _ _
  have hmem : xs ∈ graph.permutations := List.mem_permutations.mpr hx
  have hw := List.all_eq_true.mp hc xs hmem
  have hinit : graphRank graph ∅ = (0 : ℕ) := by simp [graphRank, forestEdges_fold]
  change ((forestEdges xs).map w).sum = _
  rw [forestEdges_fold, forestWalk_cost (graphRank graph) w ∅ (id,[]) xs hinit hw]
  simp only [List.map_nil, List.sum_nil, zero_add]
  refine prefixRankCost_eq_of_sorted_perm _ _ _ _ _ ?_ ?_ (orderByRate_sorted _ _)
  · exact (hx.map _).trans (orderByRate_perm _ _).symm
  · rw [List.pairwise_map]
    exact orderByRate_sorted _ _

/-- The actual fast lattice term interpolates on an ordering chamber,
including when either endpoint has more ties than the center. -/
theorem treeCost_blend {n l : ℕ} (graph : List (CutEdge n l)) (hc : graphRankAudit graph = true)
    (wl wr : Fin l → R) (t : R)
    (horder : ∀ i j, (1-t)*wl i+t*wr i ≤ (1-t)*wl j+t*wr j →
      wl i ≤ wl j ∧ wr i ≤ wr j) :
    treeCost graph (fun i => (1-t)*wl i+t*wr i) =
      (1-t)*treeCost graph wl+t*treeCost graph wr := by
  simp only [treeCost_eq_rankCost graph _ hc]
  exact sortedRankCost_blend _ wl wr _ t horder

end Cost

theorem crossGraph32_rankAudit : graphRankAudit crossGraph32 = true := by decide +native

theorem graph41_rankAudit : graphRankAudit graph41 = true := by decide +native

end SpinSummability.CutBudget
