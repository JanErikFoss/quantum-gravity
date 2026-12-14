import Mathlib.Tactic

/-! Prefix-rank costs on a weak ordering chamber. In particular, an endpoint
that acquires a tie need not retain the center's stable sorting order. -/
namespace SpinSummability.CutBudget

section
variable {ι R : Type*} [DecidableEq ι] [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- The change in rank, charged at the rate where it is acquired. -/
def prefixRankCost (rank : Finset ι → R) (w : ι → R) (seen : Finset ι) : List ι → R
  | [] => 0
  | i::xs => (rank (insert i seen)-rank seen)*w i + prefixRankCost rank w (insert i seen) xs

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem prefixRankCost_swap_eq (rank : Finset ι → R) (w : ι → R) (seen : Finset ι)
    (a b : ι) (xs : List ι) (hw : w a = w b) :
    prefixRankCost rank w seen (a::b::xs) = prefixRankCost rank w seen (b::a::xs) := by
  simp only [prefixRankCost, hw]
  rw [Finset.insert_comm a b seen]
  ring

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem prefixRankCost_pull (rank : Finset ι → R) (w : ι → R) (seen : Finset ι)
    (a : ι) (pre post : List ι) (hw : ∀ b ∈ pre, w a = w b) :
    prefixRankCost rank w seen (pre ++ a::post) = prefixRankCost rank w seen (a::(pre ++ post)) := by
  induction pre generalizing seen with
  | nil => rfl
  | cons b pre ih =>
    have ht : ∀ c ∈ pre, w a = w c := fun c hc => hw c (List.mem_cons_of_mem _ hc)
    have hb := hw b (by simp)
    calc
      _ = prefixRankCost rank w seen (b::a::(pre++post)) := by
        simp only [List.cons_append, prefixRankCost]
        exact congrArg (_ + ·) (ih (insert b seen) ht)
      _ = _ := prefixRankCost_swap_eq rank w seen b a _ hb.symm

omit [IsStrictOrderedRing R] in
/-- Two sorted enumerations of the same indices differ only in the order of
tied payments. Within each tied block the rank increments telescope. -/
theorem prefixRankCost_eq_of_sorted_perm (rank : Finset ι → R) (w : ι → R)
    (seen : Finset ι) (xs ys : List ι) (hp : xs.Perm ys)
    (hx : xs.Pairwise (fun i j => w i ≤ w j)) (hy : ys.Pairwise (fun i j => w i ≤ w j)) :
    prefixRankCost rank w seen xs = prefixRankCost rank w seen ys := by
  induction xs generalizing ys seen with
  | nil => rw [List.nil_perm.mp hp]
  | cons a xs ih =>
    obtain ⟨pre,post,rfl⟩ := List.append_of_mem (hp.subset (List.mem_cons_self ..))
    have ht : ∀ b ∈ pre, w a = w b := by
      intro b hb
      have ha : a ∈ a::post := by simp
      have hib : b ∈ a::xs := hp.symm.subset (List.mem_append_left _ hb)
      apply le_antisymm
      · rcases List.mem_cons.mp hib with h | h
        · simp [h]
        · exact (List.pairwise_cons.mp hx).1 _ h
      · exact (List.pairwise_append.mp hy).2.2 _ hb _ ha
    have hperm : xs.Perm (pre ++ post) :=
      (List.perm_cons a).mp (hp.trans List.perm_middle)
    have hsort : (pre ++ post).Pairwise (fun i j => w i ≤ w j) :=
      hy.sublist ((List.sublist_cons_self a post).append_left pre)
    rw [prefixRankCost_pull rank w seen a pre post ht]
    simp only [prefixRankCost]
    rw [ih (insert a seen) (pre ++ post) hperm (List.pairwise_cons.mp hx).2 hsort]

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem prefixRankCost_blend (rank : Finset ι → R) (wl wr : ι → R) (seen : Finset ι)
    (xs : List ι) (t : R) :
    prefixRankCost rank (fun i => (1-t)*wl i+t*wr i) seen xs =
      (1-t)*prefixRankCost rank wl seen xs + t*prefixRankCost rank wr seen xs := by
  induction xs generalizing seen with
  | nil => simp [prefixRankCost]
  | cons a xs ih =>
    simp only [prefixRankCost, ih]
    ring

def orderByRate (w : ι → R) (xs : List ι) : List ι := xs.mergeSort (fun i j => decide (w i ≤ w j))

omit [DecidableEq ι] [Field R] [IsStrictOrderedRing R] in
theorem orderByRate_sorted (w : ι → R) (xs : List ι) :
    (orderByRate w xs).Pairwise (fun i j => w i ≤ w j) := by
  simpa only [orderByRate, decide_eq_true_eq] using
    List.pairwise_mergeSort (le := fun i j => decide (w i ≤ w j))
      (by simp only [decide_eq_true_eq]; exact fun _ _ _ => le_trans)
      (by simp only [Bool.or_eq_true, decide_eq_true_eq]; exact fun _ _ => le_total _ _) xs

omit [DecidableEq ι] [Field R] [IsStrictOrderedRing R] in
theorem orderByRate_perm (w : ι → R) (xs : List ι) : (orderByRate w xs).Perm xs :=
  List.mergeSort_perm _ _

omit [IsStrictOrderedRing R] in
/-- A sorted prefix-rank cost is affine when no strict comparison is
reversed, even if one or both endpoint sorts break new ties differently. -/
theorem sortedRankCost_blend (rank : Finset ι → R) (wl wr : ι → R) (xs : List ι) (t : R)
    (horder : ∀ i j, (1-t)*wl i+t*wr i ≤ (1-t)*wl j+t*wr j →
      wl i ≤ wl j ∧ wr i ≤ wr j) :
    prefixRankCost rank (fun i => (1-t)*wl i+t*wr i) ∅
        (orderByRate (fun i => (1-t)*wl i+t*wr i) xs) =
      (1-t)*prefixRankCost rank wl ∅ (orderByRate wl xs) +
        t*prefixRankCost rank wr ∅ (orderByRate wr xs) := by
  let m := fun i => (1-t)*wl i+t*wr i
  have hm := orderByRate_sorted m xs
  have hl : (orderByRate m xs).Pairwise (fun i j => wl i ≤ wl j) :=
    hm.imp (fun hij => (horder _ _ hij).1)
  have hr : (orderByRate m xs).Pairwise (fun i j => wr i ≤ wr j) :=
    hm.imp (fun hij => (horder _ _ hij).2)
  rw [prefixRankCost_blend]
  rw [prefixRankCost_eq_of_sorted_perm rank wl ∅ _ _
      ((orderByRate_perm m xs).trans (orderByRate_perm wl xs).symm) hl (orderByRate_sorted _ _),
    prefixRankCost_eq_of_sorted_perm rank wr ∅ _ _
      ((orderByRate_perm m xs).trans (orderByRate_perm wr xs).symm) hr (orderByRate_sorted _ _)]

def worstSortedRankCost (ranks : List (Finset ι → R)) (w : ι → R) (xs : List ι) : R :=
  (ranks.map (fun rank => prefixRankCost rank w ∅ (orderByRate w xs))).foldr max 0

/-- Taking the worst signed basis over a finite list of sign layouts is
convex, even though an individual pivot order can change at a tied face. -/
theorem worstSortedRankCost_blend (ranks : List (Finset ι → R)) (wl wr : ι → R) (xs : List ι)
    {t : R} (ht : 0 ≤ t) (hu : t ≤ 1)
    (horder : ∀ i j, (1-t)*wl i+t*wr i ≤ (1-t)*wl j+t*wr j →
      wl i ≤ wl j ∧ wr i ≤ wr j) :
    worstSortedRankCost ranks (fun i => (1-t)*wl i+t*wr i) xs ≤
      (1-t)*worstSortedRankCost ranks wl xs + t*worstSortedRankCost ranks wr xs := by
  induction ranks with
  | nil => simp [worstSortedRankCost]
  | cons rank ranks ih =>
    simp only [worstSortedRankCost, List.map_cons, List.foldr_cons]
    apply max_le
    · rw [sortedRankCost_blend rank wl wr xs t horder]
      exact add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) (sub_nonneg.mpr hu))
        (mul_le_mul_of_nonneg_left (le_max_left _ _) ht)
    · exact ih.trans (add_le_add (mul_le_mul_of_nonneg_left (le_max_right _ _) (sub_nonneg.mpr hu))
        (mul_le_mul_of_nonneg_left (le_max_right _ _) ht))

end

end SpinSummability.CutBudget
