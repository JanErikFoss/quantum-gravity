import CutSignedRankData
import CutSignedRank
import CutLattice

/-! A finite set-rank representation for the signed 4+1 lattice rows. -/
namespace SpinSummability.CutBudget

theorem slot41_mem (i : Fin 10) : i ∈ slots41 := List.mem_ofFn.mpr ⟨i,rfl⟩

theorem support41_mem (s : Finset (Fin 10)) : s ∈ supports41 := by
  let xs := slots41.filter (fun i => decide (i ∈ s))
  refine List.mem_map.mpr ⟨xs,List.mem_sublists.mpr List.filter_sublist,?_⟩
  ext i
  simp only [xs,List.mem_toFinset,List.mem_filter,slot41_mem,decide_eq_true_eq,true_and]

def checkSignedRank41 (table : SignedRankTable) : Bool :=
  let r := signedRankAt41 table
  decide (r ∅ = 0 ∧ r Finset.univ = 6) && supports41.all (fun a =>
    slots41.all (fun i =>
      decide (r a ≤ r (insert i a) ∧ r (insert i a) ≤ r a + 1) &&
      slots41.all (fun j => decide (r (insert j a) < r (insert i (insert j a)) → r a < r (insert i a)))))

private theorem mono_of_insert {r : Finset (Fin 10) → ℕ}
    (hm : ∀ i a, r a ≤ r (insert i a)) : Monotone r := by
  have he (s : Finset (Fin 10)) : ∀ a, r a ≤ r (a ∪ s) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s _ ih =>
      intro a
      rw [Finset.union_insert]
      exact (ih a).trans (hm i (a ∪ s))
  intro a b hab
  simpa only [Finset.union_sdiff_of_subset hab] using he (b \ a) a

theorem rankOracle_of_checkSignedRank41 (table : SignedRankTable) (h : checkSignedRank41 table = true) :
    RankOracle (signedRankAt41 table) ∧ signedRankAt41 table Finset.univ = 6 := by
  simp only [checkSignedRank41, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hz,hfull⟩,hc⟩ := h
  have check (a : Finset (Fin 10)) (i : Fin 10) :=
    List.all_eq_true.mp (List.all_eq_true.mp hc a (support41_mem a)) i (slot41_mem i)
  let r := signedRankAt41 table
  have oneCheck (a : Finset (Fin 10)) (i : Fin 10) :
      (r a ≤ r (insert i a) ∧ r (insert i a) ≤ r a + 1) ∧
      slots41.all (fun j => decide (r (insert j a) < r (insert i (insert j a)) → r a < r (insert i a))) = true := by
    have hh := check a i
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hh
    exact hh
  have hm (i : Fin 10) (a : Finset (Fin 10)) := (oneCheck a i).1.1
  have hs (i : Fin 10) (a : Finset (Fin 10)) := (oneCheck a i).1.2
  have hk i j a := of_decide_eq_true (List.all_eq_true.mp (oneCheck a i).2 j (slot41_mem j))
  refine ⟨⟨hz,?_,hs,rankKeep_of_insert hk⟩,hfull⟩
  intro a b hab
  exact (mono_of_insert hm) hab

theorem signedRank41_checked : allSigns41.all (fun s => checkSignedRank41 (signedRankTable41 s)) = true := by
  decide +native

theorem signedRank41_oracle (s : Fin 4 → Fin 3) :
    RankOracle (signedRank41 s) ∧ signedRank41 s Finset.univ = 6 := by
  have hs : s ∈ allSigns41 := by
    unfold allSigns41
    rw [mem_rateVectors]
    intro i
    generalize s i = j
    fin_cases j <;> simp
  exact rankOracle_of_checkSignedRank41 _ (List.all_eq_true.mp signedRank41_checked s hs)

open scoped Matrix

/-- The original signed row over the integers, lifted from the residue
codes without replacing `-1` by `4`. -/
def signedEntryInt41 (s : Fin 4 → Fin 3) (i : Fin 10) (j : Fin 6) : ℤ :=
  let n := (signedRows41 s i)[j.val]!
  if n = 4 then -1 else (n : ℤ)

/-- The integer basis uses the signed slack row, so its residue `4`
in the rank calculation is lifted back to the coefficient `-1`. -/
def signedBasisMatrix41 (s : Fin 4 → Fin 3) (b : Finset (Fin 10)) : Matrix (Fin 6) (Fin 6) ℤ :=
  fun i j => signedEntryInt41 s ((supportKey41 b)[i.val]!) j

/-- Generate a candidate inverse by row reduction. Soundness is checked
against the matrix product, not taken from this generator. -/
def inverseCandidate41 (A : Matrix (Fin 6) (Fin 6) (ZMod 5)) :
    Matrix (Fin 6) (Fin 6) (ZMod 5) := Id.run do
  let mut rows : Array (Array Nat) := (List.ofFn fun i : Fin 6 =>
    ((List.ofFn fun j : Fin 6 => (A i j).val) ++ (List.ofFn fun j : Fin 6 => if i = j then 1 else 0)).toArray).toArray
  for j in [:6] do
    let some p := (List.range 6).find? (fun k => decide (j ≤ k) && (rows[k]!)[j]! != 0) |
      return fun _ _ => 0
    let a := rows[p]!
    let inv := #[0,1,3,2,4][a[j]!]!
    let pivot := a.map (fun y => y*inv%5)
    rows := (rows.set! p rows[j]!).set! j pivot
    for i in [:6] do
      if i != j then
        let old := rows[i]!
        let b := old[j]!
        rows := rows.set! i ((List.range 12).map (fun k => (old[k]!+25-b*pivot[k]!)%5)).toArray
  return fun i j => (rows[i.val]!)[6+j.val]!

def checkInverse41 (A : Matrix (Fin 6) (Fin 6) (ZMod 5)) : Bool :=
  decide (∀ i j, (inverseCandidate41 A * A) i j = (1 : Matrix (Fin 6) (Fin 6) (ZMod 5)) i j)

theorem checkInverse41_det (A : Matrix (Fin 6) (Fin 6) (ZMod 5)) (h : checkInverse41 A = true) : A.det ≠ 0 := by
  have hmul : inverseCandidate41 A * A = 1 := Matrix.ext (of_decide_eq_true h)
  intro hd
  have hp := congrArg Matrix.det hmul
  simp [Matrix.det_mul,hd] at hp
  exact (by decide : (0 : ZMod 5) ≠ 1) hp

def checkSignedBases41 (s : Fin 4 → Fin 3) : Bool :=
  let table := signedRankTable41 s
  supports41.all (fun b =>
    if b.card = 6 ∧ signedRankAt41 table b = 6 then
      checkInverse41 ((signedBasisMatrix41 s b).map (Int.castRingHom (ZMod 5))) else true)

theorem signedBases41_checked : allSigns41.all checkSignedBases41 = true := by decide +native

theorem signedBasis41_det (s : Fin 4 → Fin 3) (b : Finset (Fin 10))
    (hcard : b.card = 6) (hrank : signedRank41 s b = 6) :
    (((signedBasisMatrix41 s b).map (Int.castRingHom (ZMod 5))).det ≠ 0) := by
  have hs : s ∈ allSigns41 := by
    unfold allSigns41
    rw [mem_rateVectors]
    intro i
    generalize s i = j
    fin_cases j <;> simp
  have h := List.all_eq_true.mp (List.all_eq_true.mp signedBases41_checked s hs) b (support41_mem b)
  unfold signedRank41 at hrank
  have hcase : b.card = 6 ∧ signedRankAt41 (signedRankTable41 s) b = 6 := ⟨hcard,hrank⟩
  change (if b.card = 6 ∧ signedRankAt41 (signedRankTable41 s) b = 6 then
    checkInverse41 ((signedBasisMatrix41 s b).map (Int.castRingHom (ZMod 5))) else true) = true at h
  rw [if_pos hcase] at h
  exact checkInverse41_det _ h

section Costs
variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

def selectedSignedBasis41 (s : Fin 4 → Fin 3) (w : Fin 10 → R) : Finset (Fin 10) :=
  greedyFromRank (signedRank41 s) ∅ ∅ (orderByRate w slots41)

theorem selectedSignedBasis41_full (s : Fin 4 → Fin 3) (w : Fin 10 → R) :
    (selectedSignedBasis41 s w).card = 6 ∧ signedRank41 s (selectedSignedBasis41 s w) = 6 := by
  obtain ⟨hr,htop⟩ := signedRank41_oracle s
  have hperm := orderByRate_perm w slots41
  have hset : (orderByRate w slots41).toFinset = Finset.univ := by
    ext i
    simp only [List.mem_toFinset, Finset.mem_univ]
    exact iff_true_intro (hperm.symm.subset (slot41_mem i))
  have h := greedyFromRank_spans hr ∅ ∅ (orderByRate w slots41) (by simp) (by simp [hr.zero]) rfl
  change _ ∧ _ ∧ _ at h
  rw [hset, Finset.empty_union, htop] at h
  exact h.2

theorem selectedSignedBasis41_cost (s : Fin 4 → Fin 3) (w : Fin 10 → R) :
    ∑ i ∈ selectedSignedBasis41 s w, w i =
      prefixRankCost (fun b => (signedRank41 s b : R)) w ∅ (orderByRate w slots41) := by
  have hr := (signedRank41_oracle s).1
  simpa only [selectedSignedBasis41, Finset.sum_empty, zero_add] using
    greedyFromRank_cost hr w ∅ ∅ (orderByRate w slots41) (by simp) (by simp [hr.zero]) rfl

theorem supportKey41_toFinset (b : Finset (Fin 10)) : (supportKey41 b).toFinset = b := by
  ext i
  simp [supportKey41,slot41_mem]

theorem supportKey41_nodup (b : Finset (Fin 10)) : (supportKey41 b).Nodup := by
  have h : slots41.Nodup := List.nodup_ofFn.mpr Function.injective_id
  exact h.filter _

theorem supportKey41_length (b : Finset (Fin 10)) : (supportKey41 b).length = b.card := by
  calc
    _ = ((supportKey41 b).toFinset).card := (List.toFinset_card_of_nodup (supportKey41_nodup b)).symm
    _ = _ := congrArg Finset.card (supportKey41_toFinset b)

/-- A concrete selection validated by the signed rank audit charges six
of the ten integer windows and nothing for its determinant magnitude. -/
theorem card_selectedSignedWindows41 (s : Fin 4 → Fin 3) (w : Fin 10 → R)
    (S : Finset (Fin 6 → ℤ)) (window : Fin 10 → Finset ℤ)
    (hwin : ∀ a ∈ S, ∀ i, (∑ j, signedEntryInt41 s i j * a j) ∈ window i) :
    let b := selectedSignedBasis41 s w
    S.card ≤ ∏ i : Fin 6, (window (supportKey41 b)[i.val]!).card := by
  let b := selectedSignedBasis41 s w
  obtain ⟨hcard,hrank⟩ := selectedSignedBasis41_full s w
  exact card_signed_window (signedBasisMatrix41 s b) (signedBasis41_det s b hcard hrank)
    S (fun i => window (supportKey41 b)[i.val]!) (fun a ha i => hwin a ha ((supportKey41 b)[i.val]!))

private theorem le_foldrMax41 {x : R} {xs : List R} (hx : x ∈ xs) : x ≤ xs.foldr max 0 := by
  induction xs with
  | nil => simp at hx
  | cons a xs ih =>
    rcases List.mem_cons.mp hx with rfl | h
    · exact le_max_left _ _
    · exact (ih h).trans (le_max_right _ _)

theorem selectedSignedBasis41_le_worst (s : Fin 4 → Fin 3) (w : Fin 10 → R) :
    (∑ i ∈ selectedSignedBasis41 s w, w i) ≤ worstSignedCost41 w := by
  rw [selectedSignedBasis41_cost]
  have hs : s ∈ allSigns41 := by
    unfold allSigns41
    rw [mem_rateVectors]
    intro i
    generalize s i = j
    fin_cases j <;> simp
  have hm : signedRankTable41 s ∈ signedRankTables41 := List.mem_map.mpr ⟨s,hs,rfl⟩
  unfold worstSignedCost41 worstSignedCostFrom41 worstSortedRankCost signedRank41
  apply le_foldrMax41
  exact List.mem_map.mpr ⟨(fun b => (signedRankAt41 (signedRankTable41 s) b : R)),
    List.mem_map.mpr ⟨signedRankTable41 s,hm,rfl⟩,rfl⟩

end Costs

end SpinSummability.CutBudget
