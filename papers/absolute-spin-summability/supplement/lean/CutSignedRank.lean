import CutOrderedCost

/-! Greedy basis selection from a certified finite rank oracle. The
ordered cost is tied to the weight of the selected subset. -/
namespace SpinSummability.CutBudget

section Oracle
variable {ι : Type*} [DecidableEq ι]

structure RankOracle (r : Finset ι → ℕ) : Prop where
  zero : r ∅ = 0
  mono : ∀ ⦃a b⦄, a ⊆ b → r a ≤ r b
  step : ∀ i s, r (insert i s) ≤ r s + 1
  keep : ∀ i ⦃a b⦄, a ⊆ b → r b < r (insert i b) → r a < r (insert i a)

/-- To check diminishing returns for a rank table it suffices to add one
row at a time. This keeps a finite audit linear in the number of masks
apart from the two indices of inserted rows. -/
theorem rankKeep_of_insert {r : Finset ι → ℕ}
    (h : ∀ i j a, r (insert j a) < r (insert i (insert j a)) → r a < r (insert i a)) :
    ∀ i ⦃a b⦄, a ⊆ b → r b < r (insert i b) → r a < r (insert i a) := by
  have hb (extra : Finset ι) : ∀ i a, r (a ∪ extra) < r (insert i (a ∪ extra)) → r a < r (insert i a) := by
    induction extra using Finset.induction_on with
    | empty => simp
    | @insert j s _ ih =>
      intro i a hi
      rw [Finset.union_insert] at hi
      exact ih i a (h i j (a ∪ s) hi)
  intro i a b hab hi
  exact hb (b \ a) i a (by rwa [Finset.union_sdiff_of_subset hab])

/-- `seen` records all processed rows, including dependent ones. -/
def greedyFromRank (r : Finset ι → ℕ) (seen basis : Finset ι) : List ι → Finset ι
  | [] => basis
  | i::xs => greedyFromRank r (insert i seen)
      (if r seen < r (insert i seen) then insert i basis else basis) xs

private theorem greedyFromRank_step {r : Finset ι → ℕ} (hr : RankOracle r)
    (i : ι) (seen basis : Finset ι) (hsub : basis ⊆ seen) (hcard : basis.card = r seen)
    (hbasis : r basis = r seen) :
    let basis' := if r seen < r (insert i seen) then insert i basis else basis
    basis' ⊆ insert i seen ∧ basis'.card = r (insert i seen) ∧ r basis' = r (insert i seen) := by
  dsimp only
  split
  · rename_i hinc
    have hs : r (insert i seen) = r seen + 1 := by have := hr.step i seen; omega
    have hb := hr.keep i hsub hinc
    have hbr : r (insert i basis) = r basis + 1 := by have := hr.step i basis; omega
    have hn : i ∉ basis := fun hm => (by simpa [Finset.insert_eq_of_mem hm] using hb)
    exact ⟨Finset.insert_subset_insert _ hsub, by rw [Finset.card_insert_of_notMem hn,hcard,hs],
      by rw [hbr,hbasis,hs]⟩
  · rename_i hinc
    have hs : r (insert i seen) = r seen := by
      have hle := hr.mono (Finset.subset_insert i seen)
      omega
    exact ⟨hsub.trans (Finset.subset_insert _ _),hcard.trans hs.symm,hbasis.trans hs.symm⟩

/-- At every prefix the selected rows are independent and attain the
prefix rank, under the certified rank oracle laws. -/
theorem greedyFromRank_spans {r : Finset ι → ℕ} (hr : RankOracle r)
    (seen basis : Finset ι) (xs : List ι) (hsub : basis ⊆ seen) (hcard : basis.card = r seen)
    (hbasis : r basis = r seen) :
    let all := seen ∪ xs.toFinset
    let selected := greedyFromRank r seen basis xs
    selected ⊆ all ∧ selected.card = r all ∧ r selected = r all := by
  induction xs generalizing seen basis with
  | nil => simpa [greedyFromRank] using And.intro hsub (And.intro hcard hbasis)
  | cons i xs ih =>
    obtain ⟨ha,hb,hc⟩ := greedyFromRank_step hr i seen basis hsub hcard hbasis
    dsimp only [greedyFromRank]
    rw [List.toFinset_cons, Finset.union_insert, ← Finset.insert_union]
    exact ih _ _ ha hb hc

variable {R : Type*} [Field R]

theorem greedyFromRank_cost {r : Finset ι → ℕ} (hr : RankOracle r) (w : ι → R)
    (seen basis : Finset ι) (xs : List ι) (hsub : basis ⊆ seen) (hcard : basis.card = r seen)
    (hbasis : r basis = r seen) :
    ∑ i ∈ greedyFromRank r seen basis xs, w i =
      (∑ i ∈ basis, w i) + prefixRankCost (fun s => (r s : R)) w seen xs := by
  induction xs generalizing seen basis with
  | nil => simp [greedyFromRank, prefixRankCost]
  | cons i xs ih =>
    obtain ⟨ha,hb,hc⟩ := greedyFromRank_step hr i seen basis hsub hcard hbasis
    simp only [greedyFromRank, prefixRankCost]
    rw [ih _ _ ha hb hc]
    split
    · rename_i hinc
      have hs : r (insert i seen) = r seen + 1 := by have := hr.step i seen; omega
      have hn : i ∉ basis := fun hm => by
        have hmem := hsub hm
        simp [Finset.insert_eq_of_mem hmem] at hinc
      rw [Finset.sum_insert hn, hs, Nat.cast_add, Nat.cast_one]
      ring
    · rename_i hinc
      have hs : r (insert i seen) = r seen := by
        have hle := hr.mono (Finset.subset_insert i seen)
        omega
      rw [hs]
      ring

end Oracle

end SpinSummability.CutBudget
