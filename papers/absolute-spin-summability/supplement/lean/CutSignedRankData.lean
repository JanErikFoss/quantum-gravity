import CutBudgets
import CutOrderedCost

/-! Executable set ranks for the signed 4+1 lattice rows. -/
namespace SpinSummability.CutBudget

def slots41 : List (Fin 10) := List.ofFn id

def supports41 : List (Finset (Fin 10)) := slots41.sublists.map List.toFinset

abbrev SignedRankTable := Std.HashMap (List (Fin 10)) Nat

def supportKey41 (s : Finset (Fin 10)) : List (Fin 10) :=
  slots41.filter (fun i => decide (i ∈ s))

def signedRankTable41 (sign : Fin 4 → Fin 3) : SignedRankTable :=
  let rows := signedRows41 sign
  supports41.foldl (fun table s =>
    let key := supportKey41 s
    table.insert key (greedyBasis41 rows key).length) {}

def signedRankAt41 (table : SignedRankTable) (s : Finset (Fin 10)) : ℕ :=
  table.getD (supportKey41 s) 0

def signedRank41 (sign : Fin 4 → Fin 3) (s : Finset (Fin 10)) : ℕ :=
  signedRankAt41 (signedRankTable41 sign) s

def signedRankTables41 : List SignedRankTable := allSigns41.map signedRankTable41

section
variable {R : Type*} [Field R] [LinearOrder R]

def worstSignedCostFrom41 (tables : List SignedRankTable) (w : Fin 10 → R) : R :=
  worstSortedRankCost (tables.map fun table b => (signedRankAt41 table b : R)) w slots41

def worstSignedCost41 (w : Fin 10 → R) : R := worstSignedCostFrom41 signedRankTables41 w

variable [IsStrictOrderedRing R]

theorem worstSignedCost41_blend (l r : Fin 10 → R) {t : R} (ht : 0 ≤ t) (hu : t ≤ 1)
    (hord : ∀ i j, (1-t)*l i+t*r i ≤ (1-t)*l j+t*r j →
      l i ≤ l j ∧ r i ≤ r j) :
    worstSignedCost41 (fun i => (1-t)*l i+t*r i) ≤
      (1-t)*worstSignedCost41 l+t*worstSignedCost41 r :=
  worstSortedRankCost_blend _ l r slots41 ht hu hord

end

end SpinSummability.CutBudget
