import Chambers

/-! Four-point sector of the Lorentzian EPRL spin-summability paper.
These are powers in the shell estimate, conditional on the geometric bounds. -/
namespace FourPoint

def grid : List Rat :=
  [0, 1/100, 1/20, 3/20, 7/20, 1/2, 3/5, 13/20, 3/4, 9/10, 1]

def unitInterval {R : Type*} [Zero R] [One R] [LE R] (x : R) : Prop :=
  0 ≤ x ∧ x ≤ 1

def pairCompatible {R : Type*} [LinearOrder R] (eta : R) (p : R × R) : Prop :=
  p.1 = p.2 ∨ max p.1 p.2 ≤ eta

def admissible {R : Type*} [Zero R] [One R] [LinearOrder R]
    (eta : R) (duplicate : List (R × R)) (extra : Option R) : Prop :=
  unitInterval eta ∧ duplicate.length ≤ 3 ∧
  (∀ p ∈ duplicate, unitInterval p.1 ∧ unitInterval p.2 ∧ pairCompatible eta p) ∧
  (∀ x ∈ extra.toList, unitInterval x)

def pairsAt (eta : Rat) : List (Rat × Rat) :=
  grid.flatMap fun x => (grid.filter fun y => x == y || decide (max x y ≤ eta)).map (x, ·)

theorem mem_pairsAt {eta x y : Rat} :
    (x, y) ∈ pairsAt eta ↔ x ∈ grid ∧ y ∈ grid ∧ pairCompatible eta (x, y) := by
  simp [pairsAt, pairCompatible]

def nondecreasingTuples : Nat → List α → List (List α)
  | 0, _ => [[]]
  | n + 1, xs => select n xs
where
  select (n : Nat) : List α → List (List α)
    | [] => []
    | x :: xs => (nondecreasingTuples n (x :: xs)).map (x :: ·) ++ select n xs

theorem tuple_skip {n : Nat} {x : α} {xs ys : List α}
    (hy : ys ∈ nondecreasingTuples n xs) : ys ∈ nondecreasingTuples n (x :: xs) := by
  cases n with
  | zero => simpa only [nondecreasingTuples] using hy
  | succ n =>
    simp only [nondecreasingTuples, nondecreasingTuples.select] at hy ⊢
    exact List.mem_append_right _ hy

theorem tuple_keep {n : Nat} {x : α} {xs ys : List α}
    (hy : ys ∈ nondecreasingTuples n (x :: xs)) :
    x :: ys ∈ nondecreasingTuples (n + 1) (x :: xs) := by
  simp only [nondecreasingTuples, nondecreasingTuples.select]
  exact List.mem_append_left _ (List.mem_map_of_mem hy)

theorem tuple_prefix {n : Nat} {x : α} {xs ys : List α}
    (hy : ys ∈ nondecreasingTuples n xs) (k : Nat) :
    List.replicate k x ++ ys ∈ nondecreasingTuples (n + k) (x :: xs) := by
  induction k with
  | zero => simpa using tuple_skip (x := x) hy
  | succ k ih =>
    simpa only [List.replicate_succ, List.cons_append, Nat.add_succ] using tuple_keep ih

theorem exists_tuple_perm [DecidableEq α] (options values : List α)
    (hmem : ∀ p ∈ values, p ∈ options) :
    ∃ ys ∈ nondecreasingTuples values.length options, values.Perm ys := by
  induction options generalizing values with
  | nil =>
    cases values with
    | nil => exact ⟨[], by simp [nondecreasingTuples], .nil⟩
    | cons x xs => exact False.elim (by simpa using hmem x (by simp))
  | cons x xs ih =>
    let yes := values.filter (· == x)
    let no := values.filter (· != x)
    have hno : ∀ a ∈ no, a ∈ xs := by
      intro a ha
      have h := List.mem_filter.mp ha
      exact (List.mem_cons.mp (hmem a h.1)).resolve_left (by simpa using h.2)
    obtain ⟨ys, hys, hperm⟩ := ih no hno
    have allYes : ∀ a ∈ yes, a = x := by
      intro a ha
      exact beq_iff_eq.mp (List.mem_filter.mp ha).2
    have yesRep : yes = List.replicate yes.length x := by
      exact List.eq_replicate_of_mem (fun a ha => allYes a ha)
    have parts : (yes ++ no).Perm values := by
      exact List.filter_append_perm _ _
    have lens : no.length + yes.length = values.length := by
      simpa [Nat.add_comm] using parts.length_eq
    refine ⟨List.replicate yes.length x ++ ys, ?_, ?_⟩
    · rw [← lens]
      exact tuple_prefix hys yes.length
    · rw [← yesRep]
      exact parts.symm.trans (.append_left yes hperm)

section OrderedField

universe u
variable {R : Type u} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

def fastSorted (rates : List R) : R :=
  let q := rates.sum
  match rates with
  | [] => 8
  | [_] => 6 + 24/25 + q/2
  | [_, _] => min (13/2 + q/2) (13/2 + q/4 + 1/8)
  | [_, _, h] => 6 + 72/25 * (1-h) + q/2
  | [m, second, third, h] =>
    let low := min (6-2*h) (59/10-19/20*h)
    let singleton := 6 + 24/25*h + 79/100*m
    let diamond := min (4+q/2+(2-h/2))
      (4+q/2+(3/2+93/100*(2-q/2)-49/100*(1-second)))
    let high := min (6+h+third) (min singleton (min diamond (6+5/16*q)))
    decaySwitch (1/20 < h) (1/20 ≤ h) low high
  | _ => 0

def fast (rates : List R) : R := fastSorted rates.mergeSort

/-- The three sorted lists put the same ray in each position. A tie may
appear at an endpoint. -/
inductive FastAligned (t : R) : List R → List R → List R → Prop
  | nil : FastAligned t [] [] []
  | cons {l m r : R} {ls ms rs : List R} :
    m = (1-t)*l+t*r → NoNewSide (1/20) l m → NoNewSide (1/20) r m →
    FastAligned t ls ms rs → FastAligned t (l :: ls) (m :: ms) (r :: rs)

theorem fastSorted_secant {t : R} (ht : 0 ≤ t) (ht' : t ≤ 1)
    {ls ms rs : List R} (alignment : FastAligned t ls ms rs) :
    lowerSecant t (fastSorted ls) (fastSorted ms) (fastSorted rs) := by
  rcases alignment with _ | ⟨a, al, ar, alignment⟩
  · simp [fastSorted, lowerSecant]
    ring_nf
    exact le_rfl
  rcases alignment with _ | ⟨b, bl, br, alignment⟩
  · simp [fastSorted, lowerSecant]
    nlinarith only [a]
  rcases alignment with _ | ⟨c, cl, cr, alignment⟩
  · simp only [fastSorted, List.sum_cons, List.sum_nil, add_zero]
    apply lowerSecant_min ht ht' <;> unfold lowerSecant <;> nlinarith only [a, b]
  rcases alignment with _ | ⟨d, dl, dr, alignment⟩
  · simp [fastSorted, lowerSecant]
    nlinarith only [a, b, c]
  rcases alignment with _ | ⟨e, el, er, alignment⟩
  · simp only [fastSorted, List.sum_cons, List.sum_nil, add_zero]
    apply lowerSecant_switch ht ht'
    · exact le_of_lt
    · exact dl.ge
    · exact dr.ge
    · exact dl.above
    · exact dr.above
    all_goals
      repeat' apply lowerSecant_min ht ht'
      all_goals unfold lowerSecant <;> nlinarith only [a, b, c, d]
  · simp [fastSorted, lowerSecant]

theorem fast_map_secant {xs : List R} {f g : R → R} {w : R}
    (hw : 0 ≤ w) (hw' : w ≤ 1)
    (hmono : ∀ a ∈ xs, ∀ b ∈ xs, a ≤ b → f a ≤ f b ∧ g a ≤ g b)
    (halign : ∀ x ∈ xs, x = (1-w)*f x+w*g x ∧
      NoNewSide (1/20) (f x) x ∧ NoNewSide (1/20) (g x) x) :
    lowerSecant w (fast (xs.map f)) (fast xs) (fast (xs.map g)) := by
  unfold fast
  rw [mergeSort_map_eq (fun a ha b hb hab => (hmono a ha b hb hab).1),
      mergeSort_map_eq (fun a ha b hb hab => (hmono a ha b hb hab).2)]
  apply fastSorted_secant hw hw'
  suffices ∀ ys : List R, (∀ y ∈ ys, y ∈ xs) →
      FastAligned w (ys.map f) ys (ys.map g) from
    this _ (fun y hy => List.mem_mergeSort.mp hy)
  intro ys hys
  induction ys with
  | nil => exact .nil
  | cons y ys ih =>
    obtain ⟨ha, hl, hr⟩ := halign y (hys y (by simp))
    exact .cons ha hl hr (ih (fun x hx => hys x (by simp [hx])))

def mixedOrdered (m h eta : R) : R :=
  let q := m+h
  let cluster := min (6+h) (6+h/2+eta/2)
  let shortBase := 6-99/100*(1-m)+h/2+eta/2
  let narrow := 451/100+3/2*eta+m/2+49/100*h
  let short := decaySwitch (3/4 < eta) (3/4 ≤ eta) shortBase narrow
  let tree := min (11/2-3/16*q+eta/2) (11/2-3/16*q+eta/2+(1/2-eta)/2)
  let direct := min (6+m/2-99/100*(1-h)+eta/2)
                    (min (5+101/100*eta+q/2) (4+5/2*eta+q/2))
  let long := decaySwitch (1/100 < m ∨ 3/5 < h) (1/100 ≤ m ∨ 3/5 ≤ h) tree direct
  let alt := min (min (11/2-3/16*q+5/4*eta) (11/2-3/16*q+5/4*eta+(1/2-eta)/2))
                 (101/50+399/100*eta+q/2)
  let allowsScale := 9/10 ≤ eta ∧ ((m ≤ 3/20 ∧ h ≤ 13/20) ∨ h ≤ 7/20)
  let insideScale := 9/10 < eta ∧ ((m < 3/20 ∧ h < 13/20) ∨ h < 7/20)
  let long := decaySwitch insideScale allowsScale long alt
  min cluster (min short long)

def mixed (s t eta : R) : R :=
  mixedOrdered (min s t) (max s t) eta

theorem mixedOrdered_secant {t ml mm mh hl hm hh el em eh : R}
    (ht : 0 ≤ t) (ht' : t ≤ 1)
    (am : mm = (1-t)*ml+t*mh)
    (ah : hm = (1-t)*hl+t*hh)
    (ae : em = (1-t)*el+t*eh)
    (lm : ∀ c ∈ ([1/100, 3/20] : List R), NoNewSide c ml mm)
    (rm : ∀ c ∈ ([1/100, 3/20] : List R), NoNewSide c mh mm)
    (lh : ∀ c ∈ ([7/20, 3/5, 13/20] : List R), NoNewSide c hl hm)
    (rh : ∀ c ∈ ([7/20, 3/5, 13/20] : List R), NoNewSide c hh hm)
    (le : ∀ c ∈ ([3/4, 9/10] : List R), NoNewSide c el em)
    (re : ∀ c ∈ ([3/4, 9/10] : List R), NoNewSide c eh em) :
    lowerSecant t (mixedOrdered ml hl el) (mixedOrdered mm hm em)
      (mixedOrdered mh hh eh) := by
  have m₁l := lm (1/100) (by simp)
  have m₁r := rm (1/100) (by simp)
  have m₂l := lm (3/20) (by simp)
  have m₂r := rm (3/20) (by simp)
  have h₁l := lh (7/20) (by simp)
  have h₁r := rh (7/20) (by simp)
  have h₂l := lh (3/5) (by simp)
  have h₂r := rh (3/5) (by simp)
  have h₃l := lh (13/20) (by simp)
  have h₃r := rh (13/20) (by simp)
  have e₁l := le (3/4) (by simp)
  have e₁r := re (3/4) (by simp)
  have e₂l := le (9/10) (by simp)
  have e₂r := re (9/10) (by simp)
  unfold mixedOrdered
  dsimp only
  apply lowerSecant_min ht ht'
  · apply lowerSecant_min ht ht' <;> unfold lowerSecant <;> nlinarith only [ah, ae]
  apply lowerSecant_min ht ht'
  · apply lowerSecant_switch ht ht'
    · exact le_of_lt
    · exact e₁l.ge
    · exact e₁r.ge
    · exact e₁l.above
    · exact e₁r.above
    all_goals unfold lowerSecant <;> nlinarith only [am, ah, ae]
  apply lowerSecant_switch ht ht'
  · rintro ⟨he, (⟨hm, hh⟩ | hh)⟩
    · exact ⟨he.le, Or.inl ⟨hm.le, hh.le⟩⟩
    · exact ⟨he.le, Or.inr hh.le⟩
  · rintro ⟨he, (⟨hm, hh⟩ | hh)⟩
    · exact ⟨e₂l.ge he, Or.inl ⟨m₂l.le hm, h₃l.le hh⟩⟩
    · exact ⟨e₂l.ge he, Or.inr (h₁l.le hh)⟩
  · rintro ⟨he, (⟨hm, hh⟩ | hh)⟩
    · exact ⟨e₂r.ge he, Or.inl ⟨m₂r.le hm, h₃r.le hh⟩⟩
    · exact ⟨e₂r.ge he, Or.inr (h₁r.le hh)⟩
  · rintro ⟨he, (⟨hm, hh⟩ | hh)⟩
    · exact ⟨e₂l.above he, Or.inl ⟨m₂l.below hm, h₃l.below hh⟩⟩
    · exact ⟨e₂l.above he, Or.inr (h₁l.below hh)⟩
  · rintro ⟨he, (⟨hm, hh⟩ | hh)⟩
    · exact ⟨e₂r.above he, Or.inl ⟨m₂r.below hm, h₃r.below hh⟩⟩
    · exact ⟨e₂r.above he, Or.inr (h₁r.below hh)⟩
  · apply lowerSecant_switch ht ht'
    · exact Or.imp le_of_lt le_of_lt
    · exact Or.imp m₁l.ge h₂l.ge
    · exact Or.imp m₁r.ge h₂r.ge
    · exact Or.imp m₁l.above h₂l.above
    · exact Or.imp m₁r.above h₂r.above
    · apply lowerSecant_min ht ht' <;> unfold lowerSecant <;> nlinarith only [am, ah, ae]
    · repeat' apply lowerSecant_min ht ht'
      all_goals unfold lowerSecant <;> nlinarith only [am, ah, ae]
  · repeat' apply lowerSecant_min ht ht'
    all_goals unfold lowerSecant <;> nlinarith only [am, ah, ae]

def latticeSaving (representatives : List R) : R :=
  ((representatives.mergeSort.take 3).map (1-·)).sum

theorem latticeSaving_affine {xs : List R} {f g : R → R} {w : R}
    (hmono : ∀ a ∈ xs, ∀ b ∈ xs, a ≤ b → f a ≤ f b ∧ g a ≤ g b)
    (ha : ∀ x ∈ xs, x = (1-w)*f x+w*g x) :
    latticeSaving xs = (1-w)*latticeSaving (xs.map f)+w*latticeSaving (xs.map g) := by
  unfold latticeSaving
  rw [mergeSort_map_eq (fun a ha b hb hab => (hmono a ha b hb hab).1),
      mergeSort_map_eq (fun a ha b hb hab => (hmono a ha b hb hab).2)]
  rw [← List.map_take, ← List.map_take]
  have shift (ys : List R) (hy : ∀ y ∈ ys, y = (1-w)*f y+w*g y) :
      (ys.map (1-·)).sum =
        (1-w)*((ys.map f).map (1-·)).sum+w*((ys.map g).map (1-·)).sum := by
    induction ys with
    | nil => simp
    | cons y ys ih =>
      have hy₀ := hy y (by simp)
      have hys := ih (fun z hz => hy z (by simp [hz]))
      simp only [List.map_cons, List.sum_cons]
      linear_combination hys - hy₀
  exact shift _ (fun y hy => ha y (List.mem_mergeSort.mp (List.mem_of_mem_take hy)))

def budget (eta : R) (duplicate : List (R × R)) (extra : Option R) : R :=
  let left := duplicate.map Prod.fst ++ extra.toList
  let right := duplicate.map Prod.snd ++ extra.toList
  let representatives := duplicate.map (fun p => min p.1 p.2) ++ extra.toList
  let ray := 27/2+3*eta/2+(duplicate.map (fun p => 1-(p.1+p.2)/2)).sum
             + (extra.toList.map (fun x => (1-x)/2)).sum
  let lattice := 6+4*eta-latticeSaving representatives
  let face := 36+4*eta
  let daughter := fast left + fast right + (3-(duplicate.length : R))*(13/2+eta/2)
                  + (duplicate.map (fun p => mixed p.1 p.2 eta)).sum
  face+lattice-ray-daughter

theorem budget_perm {eta : R} {ps qs : List (R × R)} {extra : Option R}
    (h : ps.Perm qs) : budget eta ps extra = budget eta qs extra := by
  unfold budget fast latticeSaving
  dsimp only
  rw [mergeSort_eq_of_perm ((h.map Prod.fst).append_right _),
    mergeSort_eq_of_perm ((h.map Prod.snd).append_right _),
    mergeSort_eq_of_perm ((h.map (fun p => min p.1 p.2)).append_right _),
    (h.map (fun p => 1-(p.1+p.2)/2)).sum_eq, h.length_eq,
    (h.map (fun p => mixed p.1 p.2 eta)).sum_eq]

def cutoffs : List R := [0, 1/100, 1/20, 3/20, 7/20, 1/2, 3/5, 13/20, 3/4, 9/10, 1]

def mapPairs (f : R → R) (ps : List (R × R)) : List (R × R) :=
  ps.map fun p => (f p.1, f p.2)

theorem budget_map_le_max {eta w : R} {ps : List (R × R)} {extra : Option R} {f g : R → R}
    (hw : 0 ≤ w) (hw' : w ≤ 1)
    (mono : let xs := eta :: ((ps.map Prod.fst ++ ps.map Prod.snd) ++ extra.toList)
      ∀ a ∈ xs, ∀ b ∈ xs, a ≤ b → f a ≤ f b ∧ g a ≤ g b)
    (align : let xs := eta :: ((ps.map Prod.fst ++ ps.map Prod.snd) ++ extra.toList)
      ∀ a ∈ xs, a = (1-w)*f a+w*g a ∧
        ∀ c ∈ (cutoffs : List R), NoNewSide c (f a) a ∧ NoNewSide c (g a) a) :
    budget eta ps extra ≤ max (budget (f eta) (mapPairs f ps) (extra.map f))
      (budget (g eta) (mapPairs g ps) (extra.map g)) := by
  let xs := eta :: ((ps.map Prod.fst ++ ps.map Prod.snd) ++ extra.toList)
  let ls := ps.map Prod.fst ++ extra.toList
  let rs := ps.map Prod.snd ++ extra.toList
  let reps := ps.map (fun p => min p.1 p.2) ++ extra.toList
  have xl : ∀ a ∈ ls, a ∈ xs := by
    intro a ha
    simp only [ls, List.mem_append] at ha
    simp only [xs, List.mem_cons, List.mem_append]
    tauto
  have xr : ∀ a ∈ rs, a ∈ xs := by
    intro a ha
    simp only [rs, List.mem_append] at ha
    simp only [xs, List.mem_cons, List.mem_append]
    tauto
  have xeta : eta ∈ xs := by simp [xs]
  have x₁ (p : R × R) (hp : p ∈ ps) : p.1 ∈ xs := xl _ (by
    exact List.mem_append_left _ (List.mem_map_of_mem hp))
  have x₂ (p : R × R) (hp : p ∈ ps) : p.2 ∈ xs := xr _ (by
    exact List.mem_append_left _ (List.mem_map_of_mem hp))
  have xmin (p : R × R) (hp : p ∈ ps) : min p.1 p.2 ∈ xs := by
    rcases le_total p.1 p.2 with h | h
    · simpa [min_eq_left h] using x₁ p hp
    · simpa [min_eq_right h] using x₂ p hp
  have xmax (p : R × R) (hp : p ∈ ps) : max p.1 p.2 ∈ xs := by
    rcases le_total p.1 p.2 with h | h
    · simpa [max_eq_right h] using x₂ p hp
    · simpa [max_eq_left h] using x₁ p hp
  have xrep : ∀ a ∈ reps, a ∈ xs := by
    intro a ha
    rcases List.mem_append.mp ha with hp | he
    · change a ∈ ps.map (fun p => min p.1 p.2) at hp
      obtain ⟨p, hps, rfl⟩ := List.mem_map.mp hp
      exact xmin p hps
    · exact xl a (List.mem_append_right _ he)
  have alf (a : R) (ha : a ∈ xs) (c : R) (hc : c ∈ (cutoffs : List R)) :
      NoNewSide c (f a) a := ((align a ha).2 c hc).1
  have alg (a : R) (ha : a ∈ xs) (c : R) (hc : c ∈ (cutoffs : List R)) :
      NoNewSide c (g a) a := ((align a ha).2 c hc).2
  have hf (p : R × R) (hp : p ∈ ps) := map_minmax
    (f := f) (fun h => (mono _ (x₁ p hp) _ (x₂ p hp) h).1)
    (fun h => (mono _ (x₂ p hp) _ (x₁ p hp) h).1)
  have hg (p : R × R) (hp : p ∈ ps) := map_minmax
    (f := g) (fun h => (mono _ (x₁ p hp) _ (x₂ p hp) h).2)
    (fun h => (mono _ (x₂ p hp) _ (x₁ p hp) h).2)
  have fl := fast_map_secant hw hw' (xs := ls)
    (fun a ha b hb h => mono a (xl a ha) b (xl b hb) h)
    (fun a ha => ⟨(align a (xl a ha)).1, alf a (xl a ha) _ (by simp [cutoffs]),
      alg a (xl a ha) _ (by simp [cutoffs])⟩)
  have fr := fast_map_secant hw hw' (xs := rs)
    (fun a ha b hb h => mono a (xr a ha) b (xr b hb) h)
    (fun a ha => ⟨(align a (xr a ha)).1, alf a (xr a ha) _ (by simp [cutoffs]),
      alg a (xr a ha) _ (by simp [cutoffs])⟩)
  have lattice := latticeSaving_affine (xs := reps)
    (fun a ha b hb h => mono a (xrep a ha) b (xrep b hb) h)
    (fun a ha => (align a (xrep a ha)).1)
  have hm (p : R × R) (hp : p ∈ ps) :
      lowerSecant w (mixed (f p.1) (f p.2) (f eta)) (mixed p.1 p.2 eta)
        (mixed (g p.1) (g p.2) (g eta)) := by
    unfold mixed
    rw [← (hf p hp).1, ← (hf p hp).2, ← (hg p hp).1, ← (hg p hp).2]
    apply mixedOrdered_secant hw hw' (align _ (xmin p hp)).1 (align _ (xmax p hp)).1
      (align _ xeta).1
    · intro c hc
      exact alf _ (xmin p hp) c (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; rcases hc with rfl | rfl <;> simp [cutoffs])
    · intro c hc
      exact alg _ (xmin p hp) c (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; rcases hc with rfl | rfl <;> simp [cutoffs])
    · intro c hc
      exact alf _ (xmax p hp) c (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; rcases hc with rfl | rfl | rfl <;> simp [cutoffs])
    · intro c hc
      exact alg _ (xmax p hp) c (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; rcases hc with rfl | rfl | rfl <;> simp [cutoffs])
    · intro c hc
      exact alf _ xeta c (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; rcases hc with rfl | rfl <;> simp [cutoffs])
    · intro c hc
      exact alg _ xeta c (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; rcases hc with rfl | rfl <;> simp [cutoffs])
  have mixedSum (qs : List (R × R)) (hq : ∀ p ∈ qs, p ∈ ps) :
      lowerSecant w ((qs.map fun p => mixed (f p.1) (f p.2) (f eta)).sum)
        ((qs.map fun p => mixed p.1 p.2 eta).sum)
        ((qs.map fun p => mixed (g p.1) (g p.2) (g eta)).sum) := by
    induction qs with
    | nil => simp [lowerSecant]
    | cons p qs ih =>
      simp only [List.map_cons, List.sum_cons]
      exact lowerSecant_add (hm p (hq p (by simp))) (ih (fun q h => hq q (by simp [h])))
  have affineSum {α : Type u} (qs : List α) (a b c : α → R)
      (hs : ∀ q ∈ qs, b q = (1-w)*a q+w*c q) :
      (qs.map b).sum = (1-w)*(qs.map a).sum+w*(qs.map c).sum := by
    induction qs with
    | nil => simp
    | cons q qs ih =>
      simp only [List.map_cons, List.sum_cons]
      exact (by linear_combination hs q (by simp) + ih (fun x hx => hs x (by simp [hx])))
  have rayPairs := affineSum ps (fun p : R × R => 1-(f p.1+f p.2)/2)
    (fun p => 1-(p.1+p.2)/2) (fun p => 1-(g p.1+g p.2)/2) (by
      intro p hp
      linear_combination -(align _ (x₁ p hp)).1/2 - (align _ (x₂ p hp)).1/2)
  have rayExtra := affineSum extra.toList (fun a => (1-f a)/2)
    (fun a => (1-a)/2) (fun a => (1-g a)/2) (by
      intro a ha
      linear_combination -(align _ (xl a (List.mem_append_right _ ha))).1/2)
  have mappedReps (h : R → R)
      (hmin : ∀ p ∈ ps, h (min p.1 p.2) = min (h p.1) (h p.2)) :
      (mapPairs h ps).map (fun p => min p.1 p.2) ++ (extra.map h).toList =
        reps.map h := by
    simp only [mapPairs, reps, Option.toList_map, List.map_append, List.map_map, Function.comp_apply]
    congr 1
    exact List.map_congr_left (fun p hp => (hmin p hp).symm)
  have reprF := mappedReps f (fun p hp => (hf p hp).1)
  have reprG := mappedReps g (fun p hp => (hg p hp).1)
  have mixedAll := mixedSum ps (fun _ h => h)
  have heta := (align _ xeta).1
  unfold budget
  dsimp only
  rw [reprF, reprG]
  simp only [mapPairs, Option.toList_map, List.map_map, Function.comp_def, List.length_map]
  unfold lowerSecant at fl fr mixedAll
  have hl := mul_le_mul_of_nonneg_left
    (le_max_left (budget (f eta) (mapPairs f ps) (extra.map f))
      (budget (g eta) (mapPairs g ps) (extra.map g))) (sub_nonneg.mpr hw')
  have hr := mul_le_mul_of_nonneg_left
    (le_max_right (budget (f eta) (mapPairs f ps) (extra.map f))
      (budget (g eta) (mapPairs g ps) (extra.map g))) hw
  unfold budget at hl hr
  rw [reprF, reprG] at hl hr
  simp only [mapPairs, Option.toList_map, List.map_map, Function.comp_def, List.length_map] at hl hr
  dsimp [ls, rs, reps] at fl fr lattice
  dsimp [reps] at hl hr ⊢
  simp only [List.map_append, List.map_map, Function.comp_def] at fl fr lattice hl hr ⊢
  have strictAffine :
      (3-(ps.length : R))*(13/2+eta/2) =
        (1-w)*((3-(ps.length : R))*(13/2+f eta/2)) +
          w*((3-(ps.length : R))*(13/2+g eta/2)) := by
    linear_combination ((3-(ps.length : R))/2) * heta
  nlinarith only [fl, fr, lattice, mixedAll, rayPairs, rayExtra, heta, hl, hr, strictAffine]

/-- One coordinate for each end of a duplicate, plus the slow rate and
the optional additional wall. -/
abbrev RateCoordinate (n : Nat) := (Fin n × Bool) ⊕ Bool

def ratePairs {n : Nat} (x : RateCoordinate n → R) : List (R × R) :=
  List.ofFn fun i : Fin n => (x (.inl (i, false)), x (.inl (i, true)))

def rateExtra {n : Nat} (hasExtra : Bool) (x : RateCoordinate n → R) : Option R :=
  if hasExtra then some (x (.inr true)) else none

def rateDomain {n : Nat} (x : RateCoordinate n → R) : Prop :=
  (∀ i, unitInterval (x i)) ∧
  ∀ i : Fin n, pairCompatible (x (.inr false)) (x (.inl (i, false)), x (.inl (i, true)))

def rateScore {n : Nat} (hasExtra : Bool) (x : RateCoordinate n → R) : R :=
  budget (x (.inr false)) (ratePairs x) (rateExtra hasExtra x)

theorem rateScore_grid {n : Nat} (hasExtra : Bool) {bound : R}
    (hgrid : ∀ x : RateCoordinate n → R, rateDomain x →
      (∀ i, x i ∈ (cutoffs : List R)) → rateScore hasExtra x ≤ bound)
    (x : RateCoordinate n → R) (hx : rateDomain x) : rateScore hasExtra x ≤ bound := by
  classical
  apply bound_from_grid (knots := (cutoffs : List R).toFinset)
    (domain := rateDomain) (score := rateScore hasExtra) (bound := bound)
    (by simp [cutoffs]) (by simp [cutoffs]) (fun _ ha => ha.1)
    (fun y hy hg => hgrid y hy fun i => List.mem_toFinset.mp (hg i)) _ x hx
  intro y hy l c u hl hu hcut hlo hhi
  let yl := moveLevel c l y
  let yu := moveLevel c u y
  have kl (a : R) (ha : a ∈ (cutoffs : List R)) (i : RateCoordinate n) :
      NoNewSide a (yl i) (y i) :=
    noNewSide_moveLevel hl hu (hcut a (List.mem_toFinset.mpr ha)) le_rfl (hl.trans hu).le
  have ku (a : R) (ha : a ∈ (cutoffs : List R)) (i : RateCoordinate n) :
      NoNewSide a (yu i) (y i) :=
    noNewSide_moveLevel hl hu (hcut a (List.mem_toFinset.mpr ha)) (hl.trans hu).le le_rfl
  refine ⟨⟨fun i => ⟨(kl 0 (by simp [cutoffs]) i).ge (hy.1 i).1,
    (kl 1 (by simp [cutoffs]) i).le (hy.1 i).2⟩, ?_⟩,
    ⟨fun i => ⟨(ku 0 (by simp [cutoffs]) i).ge (hy.1 i).1,
    (ku 1 (by simp [cutoffs]) i).le (hy.1 i).2⟩, ?_⟩, ?_⟩
  · exact fun i => perturbation_preserves_duplicate hlo
      (fun j hj => (hhi j hj).trans' (hl.trans hu).le) (hy.2 i)
  · exact fun i => perturbation_preserves_duplicate
      (fun j hj => (hlo j hj).trans (hl.trans hu).le) hhi (hy.2 i)
  let f := moveLevel c l (id : R → R)
  let g := moveLevel c u (id : R → R)
  let w := (c-l)/(u-l)
  have hw : 0 ≤ w := div_nonneg (sub_nonneg.mpr hl.le) (sub_nonneg.mpr (hl.trans hu).le)
  have hw' : w ≤ 1 := (div_le_iff₀ (sub_pos.mpr (hl.trans hu))).mpr (by linarith)
  have pairL : ratePairs yl = mapPairs f (ratePairs y) := by
    simp [ratePairs, mapPairs, List.map_ofFn, f, yl, moveLevel, Function.comp_def]
  have pairU : ratePairs yu = mapPairs g (ratePairs y) := by
    simp [ratePairs, mapPairs, List.map_ofFn, g, yu, moveLevel, Function.comp_def]
  have extraL : rateExtra hasExtra yl = (rateExtra hasExtra y).map f := by
    cases hasExtra <;> rfl
  have extraU : rateExtra hasExtra yu = (rateExtra hasExtra y).map g := by
    cases hasExtra <;> rfl
  change rateScore hasExtra y ≤ max (rateScore hasExtra yl) (rateScore hasExtra yu)
  unfold rateScore
  rw [pairL, pairU, extraL, extraU]
  change budget (y (.inr false)) (ratePairs y) (rateExtra hasExtra y) ≤
    max (budget (f (y (.inr false))) (mapPairs f (ratePairs y)) ((rateExtra hasExtra y).map f))
        (budget (g (y (.inr false))) (mapPairs g (ratePairs y)) ((rateExtra hasExtra y).map g))
  have selected (a : R)
      (ha : a ∈ y (.inr false) :: (((ratePairs y).map Prod.fst ++ (ratePairs y).map Prod.snd) ++
        (rateExtra hasExtra y).toList)) : ∃ i, y i = a := by
    simp only [List.mem_cons, List.mem_append, List.mem_map, ratePairs, List.mem_ofFn] at ha
    rcases ha with rfl | ((⟨p, ⟨i, rfl⟩, hp⟩ | ⟨p, ⟨i, rfl⟩, hp⟩) | he)
    · exact ⟨.inr false, rfl⟩
    · exact ⟨.inl (i, false), hp⟩
    · exact ⟨.inl (i, true), hp⟩
    · cases hasExtra
      · simp [rateExtra] at he
      · exact ⟨.inr true, by simpa [rateExtra, eq_comm] using he⟩
  apply budget_map_le_max hw hw'
  · dsimp only
    intro a ha b hb hab
    obtain ⟨i, rfl⟩ := selected a ha
    obtain ⟨j, rfl⟩ := selected b hb
    exact ⟨perturbation_preserves_closed_order hlo
        (fun i hi => (hl.trans hu).le.trans (hhi i hi)) hab,
      perturbation_preserves_closed_order (fun i hi => (hlo i hi).trans (hl.trans hu).le)
        hhi hab⟩
  · dsimp only
    intro a ha
    obtain ⟨i, rfl⟩ := selected a ha
    exact ⟨moveLevel_barycenter y l c u (hl.trans hu) i,
      fun a ha => ⟨kl a ha i, ku a ha i⟩⟩

theorem budgetBoundOfRateScore {bound : R}
    (hscore : ∀ {n : Nat}, n ≤ 3 → ∀ (hasExtra : Bool) (x : RateCoordinate n → R),
      rateDomain x → rateScore hasExtra x ≤ bound)
    {eta : R} {ps : List (R × R)} {extra : Option R}
    (ha : admissible eta ps extra) : budget eta ps extra ≤ bound := by
  let x : RateCoordinate ps.length → R := fun
    | .inl (i, false) => (ps.get i).1
    | .inl (i, true) => (ps.get i).2
    | .inr false => eta
    | .inr true => extra.getD 0
  have hdom : rateDomain x := by
    constructor
    · intro i
      rcases i with ⟨i,b⟩ | b
      · cases b
        · exact (ha.2.2.1 _ (List.get_mem _ _)).1
        · exact (ha.2.2.1 _ (List.get_mem _ _)).2.1
      · cases b
        · exact ha.1
        · cases extra with
          | none => change unitInterval (0 : R); exact ⟨le_rfl, zero_le_one⟩
          | some e => exact ha.2.2.2 e (by simp)
    · exact fun i => (ha.2.2.1 _ (List.get_mem _ _)).2.2
  have hp : ratePairs x = ps := by
    change (List.ofFn fun i : Fin ps.length => ((ps.get i).1, (ps.get i).2)) = ps
    simp [List.ofFn_get]
  have he : rateExtra extra.isSome x = extra := by cases extra <;> rfl
  have h := hscore ha.2.1 extra.isSome x hdom
  unfold rateScore at h
  rw [hp, he] at h
  exact h

end OrderedField

theorem maximizingWitness :
    budget (1 : Rat) [(7/20, 7/20), (7/20, 7/20), (7/20, 7/20)] (some 1) = -89/2000 := by
  decide +native

def reportedBounds : List Rat :=
  [-2, -23/25, -1203/2000, -1/4, -1/4, -363/1000, -363/1000, -89/2000]

def gridAudit : Bool :=
  grid.all fun eta =>
    let options := pairsAt eta
    (List.range 4).all fun count =>
      (nondecreasingTuples count options).all fun duplicate =>
        (none :: grid.map some).all fun extra =>
          decide (budget eta duplicate extra ≤ reportedBounds[2 * count + (if extra.isSome then 1 else 0)]!)

theorem enumeratedGridBound : gridAudit = true := by
  decide +native

theorem boundOfEnumeratedProfile {eta : Rat} {count : Nat}
    {duplicate : List (Rat × Rat)} {extra : Option Rat}
    (heta : eta ∈ grid) (hcount : count < 4)
    (hdup : duplicate ∈ nondecreasingTuples count (pairsAt eta))
    (hextra : extra ∈ (none :: grid.map some)) :
    budget eta duplicate extra ≤ reportedBounds[2 * count + (if extra.isSome then 1 else 0)]! := by
  have checked := enumeratedGridBound
  unfold gridAudit at checked
  have atEta := List.all_eq_true.mp checked eta heta
  have atCount := List.all_eq_true.mp atEta count (List.mem_range.mpr hcount)
  have atDuplicate := List.all_eq_true.mp atCount duplicate hdup
  exact of_decide_eq_true (List.all_eq_true.mp atDuplicate extra hextra)

theorem rationalGridBound {eta : Rat} {ps : List (Rat × Rat)} {extra : Option Rat}
    (heta : eta ∈ grid) (hsize : ps.length < 4)
    (hpair : ∀ p ∈ ps, p.1 ∈ grid ∧ p.2 ∈ grid ∧ pairCompatible eta p)
    (hextra : ∀ a ∈ extra.toList, a ∈ grid) :
    budget eta ps extra ≤ -89/2000 := by
  obtain ⟨qs, hqs, hperm⟩ := exists_tuple_perm (pairsAt eta) ps (fun p hp =>
    mem_pairsAt.mpr (hpair p hp))
  rw [budget_perm hperm]
  have he : extra ∈ (none :: grid.map some) := by
    cases extra with
    | none => simp
    | some a => exact List.mem_cons.mpr (Or.inr (List.mem_map_of_mem (hextra a (by simp))))
  have ha := boundOfEnumeratedProfile heta hsize hqs he
  refine ha.trans ?_
  generalize hcount : ps.length = count at hsize ⊢
  interval_cases count <;> cases extra <;> simp only [Option.isSome] <;> decide +native

theorem rationalBudgetBound {eta : Rat} {ps : List (Rat × Rat)} {extra : Option Rat}
    (ha : admissible eta ps extra) : budget eta ps extra ≤ -89/2000 := by
  apply budgetBoundOfRateScore _ ha
  intro n hn hasExtra
  apply rateScore_grid hasExtra
  intro y hy hyGrid
  unfold rateScore
  apply rationalGridBound
  · exact hyGrid _
  · simpa [ratePairs] using Nat.lt_succ_of_le hn
  · intro p hp
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hp
    exact ⟨hyGrid _, hyGrid _, hy.2 i⟩
  · intro a hmem
    cases hasExtra
    · simp [rateExtra] at hmem
    · have he : y (.inr true) = a := by simpa [rateExtra, eq_comm] using hmem
      exact he ▸ hyGrid (.inr true)

end FourPoint
