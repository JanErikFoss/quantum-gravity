import Mathlib.Tactic

/-! Order constraints in the four-point rate chambers.
A chamber records coordinate order and position relative to each fixed cutoff. -/
namespace FourPoint

structure NoNewSide {α : Type*} [LT α] (cut endpoint center : α) : Prop where
  below : endpoint < cut → center < cut
  above : cut < endpoint → cut < center

namespace NoNewSide

variable {α : Type*} [LinearOrder α] {cut endpoint center : α}

theorem le (h : NoNewSide cut endpoint center) (hc : center ≤ cut) : endpoint ≤ cut :=
  le_of_not_gt (fun he => (not_lt_of_ge hc) (h.above he))

theorem ge (h : NoNewSide cut endpoint center) (hc : cut ≤ center) : cut ≤ endpoint :=
  le_of_not_gt (fun he => (not_lt_of_ge hc) (h.below he))

end NoNewSide

variable {ι R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

noncomputable def moveLevel (center target : R) (rates : ι → R) (i : ι) : R :=
  if rates i = center then target else rates i

omit [Field R] [IsStrictOrderedRing R] in
theorem moveLevel_preserves_le
    {center target x y : R} (hxy : x ≤ y)
    (hx : x < center → x ≤ target) (hy : center < y → target ≤ y) :
    (if x = center then target else x) ≤ (if y = center then target else y) := by
  split <;> split <;> rename_i h₁ h₂
  · exact le_rfl
  · apply hy
    exact lt_of_le_of_ne (h₁ ▸ hxy) (Ne.symm h₂)
  · apply hx
    exact lt_of_le_of_ne (h₂ ▸ hxy) h₁
  · exact hxy

omit [Field R] [IsStrictOrderedRing R] in
theorem perturbation_preserves_closed_order
    {rates : ι → R} {center target : R}
    (lower : ∀ i, rates i < center → rates i ≤ target)
    (upper : ∀ i, center < rates i → target ≤ rates i)
    {i j : ι} (hij : rates i ≤ rates j) :
    moveLevel center target rates i ≤ moveLevel center target rates j :=
  moveLevel_preserves_le hij (lower i) (upper j)

omit [Field R] [IsStrictOrderedRing R] in
theorem perturbation_preserves_duplicate
    {rates : ι → R} {center target : R} {a b eta : ι}
    (lower : ∀ i, rates i < center → rates i ≤ target)
    (upper : ∀ i, center < rates i → target ≤ rates i)
    (hadm : rates a = rates b ∨ max (rates a) (rates b) ≤ rates eta) :
    moveLevel center target rates a = moveLevel center target rates b ∨
      max (moveLevel center target rates a) (moveLevel center target rates b) ≤
        moveLevel center target rates eta := by
  rcases hadm with he | hle
  · left
    simp [moveLevel, he]
  · right
    rw [max_le_iff] at hle ⊢
    exact ⟨perturbation_preserves_closed_order lower upper hle.1,
      perturbation_preserves_closed_order lower upper hle.2⟩

omit [Field R] [IsStrictOrderedRing R] in
theorem perturbation_preserves_cutoff
    {rates : ι → R} {center target c : R} {i : ι}
    (lo : c < center → c ≤ target) (hi : center < c → target ≤ c)
    (hc : c ≠ center) :
    (rates i ≤ c → moveLevel center target rates i ≤ c) ∧
    (c ≤ rates i → c ≤ moveLevel center target rates i) := by
  constructor <;> intro h <;> unfold moveLevel <;> split
  · rename_i he
    exact hi (lt_of_le_of_ne (he ▸ h) (Ne.symm hc))
  · exact h
  · rename_i he
    exact lo (lt_of_le_of_ne (he ▸ h) hc)
  · exact h

omit [Field R] [IsStrictOrderedRing R] in
theorem noNewSide_moveLevel
    {rates : ι → R} {lo center hi target cut : R} {i : ι}
    (hl : lo < center) (hh : center < hi)
    (hc : cut ≤ lo ∨ hi ≤ cut) (htl : lo ≤ target) (hth : target ≤ hi) :
    NoNewSide cut (moveLevel center target rates i) (rates i) := by
  unfold moveLevel
  split
  · next h =>
    rw [h]
    rcases hc with hcl | hch
    · exact ⟨fun htc => False.elim (not_lt_of_ge (hcl.trans htl) htc),
        fun _ => hcl.trans_lt hl⟩
    · exact ⟨fun _ => hh.trans_le hch,
        fun hct => False.elim (not_lt_of_ge (hth.trans hch) hct)⟩
  · exact ⟨id, id⟩

theorem moveLevel_barycenter (rates : ι → R) (lower center upper : R)
    (h : lower < upper) (i : ι) :
    let t := (center - lower) / (upper - lower)
    rates i = (1 - t) * moveLevel center lower rates i
            + t * moveLevel center upper rates i := by
  dsimp only
  simp only [moveLevel]
  split
  · rename_i he
    have hd : upper - lower ≠ 0 := ne_of_gt (sub_pos.mpr h)
    rw [he]
    field_simp
    ring
  · ring

section Secant

variable {t : R}

/-- Central value dominates linear interpolation of the endpoint values. -/
def lowerSecant (t lo mid hi : R) : Prop :=
  (1 - t) * lo + t * hi ≤ mid

/-- Switch decay formula on the interior and keep the weaker trace on
the boundary. -/
def decaySwitch (inside closed : Prop) [Decidable inside] [Decidable closed]
    (old new : R) : R :=
  if inside then new else if closed then min old new else old

theorem lowerSecant_min (ht : 0 ≤ t) (ht' : t ≤ 1)
    {alo amid ahi blo bmid bhi : R}
    (ha : lowerSecant t alo amid ahi) (hb : lowerSecant t blo bmid bhi) :
    lowerSecant t (min alo blo) (min amid bmid) (min ahi bhi) := by
  unfold lowerSecant at *
  apply le_min
  · exact (add_le_add
        (mul_le_mul_of_nonneg_left (min_le_left _ _) (sub_nonneg.mpr ht'))
        (mul_le_mul_of_nonneg_left (min_le_left _ _) ht)).trans ha
  · exact (add_le_add
        (mul_le_mul_of_nonneg_left (min_le_right _ _) (sub_nonneg.mpr ht'))
        (mul_le_mul_of_nonneg_left (min_le_right _ _) ht)).trans hb

theorem lowerSecant_weaken_endpoints (ht : 0 ≤ t) (ht' : t ≤ 1)
    {lo mid hi lo' hi' : R} (h : lowerSecant t lo mid hi)
    (hl : lo' ≤ lo) (hh : hi' ≤ hi) : lowerSecant t lo' mid hi' :=
  (add_le_add (mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr ht'))
    (mul_le_mul_of_nonneg_left hh ht)).trans h

theorem lowerSecant_switch (ht : 0 ≤ t) (ht' : t ≤ 1)
    {il im ih cl cm ch : Prop}
    [Decidable il] [Decidable im] [Decidable ih]
    [Decidable cl] [Decidable cm] [Decidable ch]
    {al am ah bl bm bh : R}
    (closedMid : im → cm) (closedLeft : cm → cl) (closedRight : cm → ch)
    (insideLeft : il → im) (insideRight : ih → im)
    (ha : lowerSecant t al am ah) (hb : lowerSecant t bl bm bh) :
    lowerSecant t (decaySwitch il cl al bl) (decaySwitch im cm am bm)
      (decaySwitch ih ch ah bh) := by
  by_cases him : im
  · rw [show decaySwitch im cm am bm = bm by simp [decaySwitch, him]]
    apply lowerSecant_weaken_endpoints ht ht' hb
    · by_cases h : il <;> simp [decaySwitch, h, closedLeft (closedMid him)]
    · by_cases h : ih <;> simp [decaySwitch, h, closedRight (closedMid him)]
  · have hil : ¬ il := fun h => him (insideLeft h)
    have hih : ¬ ih := fun h => him (insideRight h)
    by_cases hcm : cm
    · simpa [decaySwitch, hil, him, hih, hcm, closedLeft hcm, closedRight hcm] using
        lowerSecant_min ht ht' ha hb
    · rw [show decaySwitch im cm am bm = am by simp [decaySwitch, him, hcm]]
      apply lowerSecant_weaken_endpoints ht ht' ha
      · by_cases h : cl <;> simp [decaySwitch, hil, h]
      · by_cases h : ch <;> simp [decaySwitch, hih, h]

theorem lowerSecant_add {alo amid ahi blo bmid bhi : R}
    (ha : lowerSecant t alo amid ahi) (hb : lowerSecant t blo bmid bhi) :
    lowerSecant t (alo + blo) (amid + bmid) (ahi + bhi) := by
  unfold lowerSecant at *
  rw [mul_add, mul_add]
  linarith

theorem affine_sub_lowerSecant_le_max (ht : 0 ≤ t) (ht' : t ≤ 1)
    {alo amid ahi blo bmid bhi : R}
    (ha : amid = (1 - t) * alo + t * ahi)
    (hb : lowerSecant t blo bmid bhi) :
    amid - bmid ≤ max (alo - blo) (ahi - bhi) := by
  have hl := mul_le_mul_of_nonneg_left (le_max_left (alo - blo) (ahi - bhi))
    (sub_nonneg.mpr ht')
  have hr := mul_le_mul_of_nonneg_left (le_max_right (alo - blo) (ahi - bhi)) ht
  unfold lowerSecant at hb
  nlinarith

end Secant

omit [Field R] [IsStrictOrderedRing R] in
theorem map_minmax {f : R → R} {a b : R}
    (hab : a ≤ b → f a ≤ f b) (hba : b ≤ a → f b ≤ f a) :
    f (min a b) = min (f a) (f b) ∧ f (max a b) = max (f a) (f b) := by
  rcases le_total a b with h | h
  · simp [min_eq_left h, max_eq_right h, min_eq_left (hab h), max_eq_right (hab h)]
  · simp [min_eq_right h, max_eq_left h, min_eq_right (hba h), max_eq_left (hba h)]

omit [Field R] [IsStrictOrderedRing R] in
/-- A weakly monotone map on the entries commutes with their sort. -/
theorem mergeSort_map_eq {S : Type*} [LinearOrder S] {xs : List R} {f : R → S}
    (h : ∀ a ∈ xs, ∀ b ∈ xs, a ≤ b → f a ≤ f b) :
    (xs.map f).mergeSort = xs.mergeSort.map f := by
  have perm := (List.mergeSort_perm (xs.map f) (fun a b => decide (a ≤ b))).trans
    ((List.mergeSort_perm xs (fun a b => decide (a ≤ b))).map f).symm
  apply perm.eq_of_pairwise (le := (· ≤ ·)) (fun _ _ _ _ => le_antisymm)
  · exact List.sortedLE_mergeSort.pairwise
  · apply List.pairwise_map.mpr
    apply (List.sortedLE_mergeSort (l := xs)).pairwise.imp_of_mem
    intro a b ha hb hab
    exact h a (List.mem_mergeSort.mp ha) b (List.mem_mergeSort.mp hb) hab

omit [Field R] [IsStrictOrderedRing R] in
theorem mergeSort_eq_of_perm {xs ys : List R} (h : xs.Perm ys) :
    xs.mergeSort = ys.mergeSort := by
  have p := (List.mergeSort_perm xs (fun a b => decide (a ≤ b))).trans
    (h.trans (List.mergeSort_perm ys (fun a b => decide (a ≤ b))).symm)
  exact p.eq_of_pairwise (le := (· ≤ ·)) (fun _ _ _ _ => le_antisymm)
    List.sortedLE_mergeSort.pairwise List.sortedLE_mergeSort.pairwise

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem sum_map_affine {xs : List R} {f g : R → R} {w : R}
    (affine : ∀ a ∈ xs, a = (1-w) * f a + w * g a) :
    xs.sum = (1-w) * (xs.map f).sum + w * (xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    have ha := affine a (by simp)
    have hs := ih (fun x hx => affine x (by simp [hx]))
    simp only [List.map_cons, List.sum_cons]
    linear_combination ha + hs

omit [IsStrictOrderedRing R] in
/-- Repeatedly remove a nongrid level. The local inequality is the only
property of the objective needed by the rounding argument. -/
theorem bound_from_level_moves (knots : Finset R) (score : (ι → R) → R)
    (domain : (ι → R) → Prop) (bound : R)
    (hzero : 0 ∈ knots) (hone : 1 ∈ knots)
    (hunit : ∀ x, domain x → ∀ i, 0 ≤ x i ∧ x i ≤ 1)
    (hgrid : ∀ x, domain x → (∀ i, x i ∈ knots) → score x ≤ bound)
    (hmove : ∀ x, domain x → ∀ l c u : R, l < c → c < u →
      (∀ k ∈ knots, k ≤ l ∨ u ≤ k) →
      (∀ i, x i < c → x i ≤ l) →
      (∀ i, c < x i → u ≤ x i) →
      domain (moveLevel c l x) ∧ domain (moveLevel c u x) ∧
        score x ≤ max (score (moveLevel c l x)) (score (moveLevel c u x)))
    (levels : Finset R) (hknots : knots ⊆ levels)
    (x : ι → R) (hx : domain x) (hlevels : ∀ i, x i ∈ levels) :
    score x ≤ bound := by
  classical
  induction levels using Finset.strongInduction generalizing x with
  | H levels ih =>
    by_cases hall : ∀ i, x i ∈ knots
    · exact hgrid x hx hall
    push_neg at hall
    obtain ⟨i, hi⟩ := hall
    let c := x i
    have hc : c ∈ levels := hlevels i
    have hcn : c ∉ knots := hi
    have hc0 : 0 < c := lt_of_le_of_ne (hunit x hx i).1
      (fun h => hcn (h ▸ hzero))
    have hc1 : c < 1 := lt_of_le_of_ne (hunit x hx i).2
      (fun h => hcn (h.symm ▸ hone))
    let below := (levels ∪ knots).filter (· < c)
    let above := (levels ∪ knots).filter (c < ·)
    have hb : below.Nonempty := ⟨0, Finset.mem_filter.mpr
      ⟨Finset.mem_union_right _ hzero, hc0⟩⟩
    have ha : above.Nonempty := ⟨1, Finset.mem_filter.mpr
      ⟨Finset.mem_union_right _ hone, hc1⟩⟩
    let l := below.max' hb
    let u := above.min' ha
    have hl := Finset.mem_filter.mp (Finset.max'_mem below hb)
    have hu := Finset.mem_filter.mp (Finset.min'_mem above ha)
    have hleft : ∀ a ∈ levels ∪ knots, a < c → a ≤ l := fun a h hac =>
      Finset.le_max' below a (Finset.mem_filter.mpr ⟨h, hac⟩)
    have hright : ∀ a ∈ levels ∪ knots, c < a → u ≤ a := fun a h hca =>
      Finset.min'_le above a (Finset.mem_filter.mpr ⟨h, hca⟩)
    obtain ⟨hxl, hxu, hscore⟩ := hmove x hx l c u hl.2 hu.2
      (fun k hk => (lt_or_gt_of_ne (show k ≠ c from fun e => hcn (e ▸ hk))).imp
        (hleft k (Finset.mem_union_right _ hk)) (hright k (Finset.mem_union_right _ hk)))
      (fun j => hleft _ (Finset.mem_union_left _ (hlevels j)))
      (fun j => hright _ (Finset.mem_union_left _ (hlevels j)))
    let reduced := levels.erase c
    have hproper : reduced ⊂ levels := Finset.erase_ssubset hc
    have hkeep : knots ⊆ reduced := fun k hk =>
      Finset.mem_erase.mpr ⟨fun e => hcn (e ▸ hk), hknots hk⟩
    have hnext (t : R) (ht : t ∈ levels) (htc : t ≠ c) (j : ι) :
        moveLevel c t x j ∈ reduced := by
      by_cases hj : x j = c
      · simpa [moveLevel, hj, reduced] using Finset.mem_erase.mpr ⟨htc, ht⟩
      · simpa [moveLevel, hj, reduced] using Finset.mem_erase.mpr ⟨hj, hlevels j⟩
    have hlm : l ∈ levels := (Finset.mem_union.mp hl.1).elim id (fun h => hknots h)
    have hum : u ∈ levels := (Finset.mem_union.mp hu.1).elim id (fun h => hknots h)
    exact hscore.trans (max_le
      (ih reduced hproper hkeep _ hxl (hnext l hlm (ne_of_lt hl.2)))
      (ih reduced hproper hkeep _ hxu (hnext u hum (ne_of_gt hu.2))))

omit [IsStrictOrderedRing R] in
/-- Local moves reduce a finite-coordinate objective to its grid profiles. -/
theorem bound_from_grid [Fintype ι]
    {knots : Finset R} {score : (ι → R) → R} {domain : (ι → R) → Prop}
    {bound : R} (hzero : 0 ∈ knots) (hone : 1 ∈ knots)
    (hunit : ∀ x, domain x → ∀ i, 0 ≤ x i ∧ x i ≤ 1)
    (hgrid : ∀ x, domain x → (∀ i, x i ∈ knots) → score x ≤ bound)
    (hmove : ∀ x, domain x → ∀ l c u : R, l < c → c < u →
      (∀ k ∈ knots, k ≤ l ∨ u ≤ k) →
      (∀ i, x i < c → x i ≤ l) →
      (∀ i, c < x i → u ≤ x i) →
      domain (moveLevel c l x) ∧ domain (moveLevel c u x) ∧
        score x ≤ max (score (moveLevel c l x)) (score (moveLevel c u x)))
    (x : ι → R) (hx : domain x) : score x ≤ bound := by
  classical
  let levels := Finset.univ.image x ∪ knots
  exact bound_from_level_moves knots score domain bound hzero hone hunit hgrid hmove
    levels (fun _ hk => Finset.mem_union_right _ hk) x hx (fun i =>
      Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))

omit [IsStrictOrderedRing R] in
/-- First reduce the slow coordinates to the common outer grid, moving fast
coordinates along with them to preserve shared inequalities. With those
slow coordinates fixed, reduce the fast coordinates to their smaller grid.
No inner move can change a frozen value because it is an inner knot. -/
theorem bound_from_nested_grids [Fintype ι]
    {outer : Finset R} {inner : (ι → R) → Finset R} {frozen : Finset ι}
    {score : (ι → R) → R} {domain : (ι → R) → Prop} {bound : R}
    (hzero : 0 ∈ outer) (hone : 1 ∈ outer)
    (hunit : ∀ x, domain x → ∀ i, 0 ≤ x i ∧ x i ≤ 1)
    (houterMove : ∀ x, domain x → ∀ l c u : R, l < c → c < u →
      (∀ k ∈ outer, k ≤ l ∨ u ≤ k) →
      (∀ i, x i < c → x i ≤ l) → (∀ i, c < x i → u ≤ x i) →
      domain (moveLevel c l x) ∧ domain (moveLevel c u x) ∧
        score x ≤ max (score (moveLevel c l x)) (score (moveLevel c u x)))
    (hinnerKnots : ∀ x, domain x → (∀ i, x i ∈ outer) →
      0 ∈ inner x ∧ 1 ∈ inner x ∧ (∀ i ∈ frozen, x i ∈ inner x))
    (hinnerGrid : ∀ x, domain x → (∀ i, x i ∈ outer) →
      ∀ y, domain y → (∀ i ∈ frozen, y i = x i) →
        (∀ i, y i ∈ inner x) → score y ≤ bound)
    (hinnerMove : ∀ x, domain x → (∀ i, x i ∈ outer) →
      ∀ y, domain y → (∀ i ∈ frozen, y i = x i) → ∀ l c u : R,
      l < c → c < u → (∀ k ∈ inner x, k ≤ l ∨ u ≤ k) →
      (∀ i, y i < c → y i ≤ l) → (∀ i, c < y i → u ≤ y i) →
      domain (moveLevel c l y) ∧ domain (moveLevel c u y) ∧
        score y ≤ max (score (moveLevel c l y)) (score (moveLevel c u y)))
    (z : ι → R) (hz : domain z) : score z ≤ bound := by
  refine bound_from_grid hzero hone hunit ?_ houterMove z hz
  intro x hx hg
  obtain ⟨h0,h1,hf⟩ := hinnerKnots x hx hg
  let fixedDomain := fun y => domain y ∧ ∀ i ∈ frozen, y i = x i
  have hfx : fixedDomain x := ⟨hx, fun _ _ => rfl⟩
  apply bound_from_grid (domain := fixedDomain) h0 h1 (fun y hy => hunit y hy.1)
    (fun y hy => hinnerGrid x hx hg y hy.1 hy.2) _ x hfx
  intro y hy l c u hl hu hk hlo hhi
  obtain ⟨ha,hb,hs⟩ := hinnerMove x hx hg y hy.1 hy.2 l c u hl hu hk hlo hhi
  have keep (r : R) : ∀ i ∈ frozen, moveLevel c r y i = x i := by
    intro i hi
    have hyx := hy.2 i hi
    have hne : y i ≠ c := by
      intro hc
      rcases hk (x i) (hf i hi) with h | h <;> rw [← hyx, hc] at h
      · exact (not_le_of_gt hl) h
      · exact (not_le_of_gt hu) h
    simpa [moveLevel, hne] using hyx
  exact ⟨⟨ha, keep l⟩, ⟨hb, keep u⟩, hs⟩

end FourPoint
