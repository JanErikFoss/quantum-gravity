import CutCast
import CutGraphRank
import CutGridCoverage
import CutInterpolation
import CutMoves

/-! The 3+2 broad-cut exponent on continuous rate profiles. -/
namespace SpinSummability.CutBudget

open FourPoint

private theorem sumFnBlend {R : Type*} [Field R] {n : ℕ} (t : R) (l r : Fin n → R) :
    (List.ofFn (fun i => blendRate t (l i) (r i))).sum =
      blendRate t (List.ofFn l).sum (List.ofFn r).sum := by
  simp only [List.sum_ofFn, blendRate, Finset.sum_add_distrib, Finset.mul_sum]

section Algebra
variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

private theorem numerator32_blend (t ul vl hl ur vr hr : R) (l r : Fin 9 → R)
    (hord : ∀ i j, blendRate t (l i) (r i) ≤ blendRate t (l j) (r j) →
      l i ≤ l j ∧ r i ≤ r j) :
    shellNumerator32 (blendRate t ul ur) (blendRate t vl vr) (blendRate t hl hr)
        (fun i => blendRate t (l i) (r i)) =
      blendRate t (shellNumerator32 ul vl hl l) (shellNumerator32 ur vr hr r) := by
  have htree : treeCost crossGraph32 (fun i => blendRate t (l i) (r i)) =
      blendRate t (treeCost crossGraph32 l) (treeCost crossGraph32 r) :=
    treeCost_blend crossGraph32 crossGraph32_rankAudit l r t hord
  have hU (j : Fin 4) :
      (![blendRate t ul ur,blendRate t vl vr,blendRate t hl hr,blendRate t hl hr] : Fin 4 → R) j =
        blendRate t ((![ul,vl,hl,hl] : Fin 4 → R) j) ((![ur,vr,hr,hr] : Fin 4 → R) j) := by
    fin_cases j <;> rfl
  simp only [shellNumerator32, htree, hU, sumFnBlend]
  unfold blendRate
  ring

theorem broadBudget32_chamber_le_max {t : R} (ht : 0 ≤ t) (hu : t ≤ 1)
    (ul vl hl Ll ur vr hr Lr : R) (l r : Fin 9 → R)
    (hcmp : ∀ i j, blendRate t (l i) (r i) ≤ blendRate t (l j) (r j) →
      l i ≤ l j ∧ r i ≤ r j)
    (hul : NoNewSide (1/2) ul (blendRate t ul ur)) (hur : NoNewSide (1/2) ur (blendRate t ul ur))
    (hvl : NoNewSide (1/2) vl (blendRate t vl vr)) (hvr : NoNewSide (1/2) vr (blendRate t vl vr))
    (hhl : NoNewSide (1/2) hl (blendRate t hl hr)) (hhr : NoNewSide (1/2) hr (blendRate t hl hr)) :
    broadBudget32 (blendRate t ul ur) (blendRate t vl vr) (blendRate t hl hr) (blendRate t Ll Lr)
        (fun i => blendRate t (l i) (r i)) ≤
      max (broadBudget32 ul vl hl Ll l) (broadBudget32 ur vr hr Lr r) := by
  have hord : SameRateOrder l r := fun i j =>
    (le_total (blendRate t (l i) (r i)) (blendRate t (l j) (r j))).imp (hcmp i j) (hcmp j i)
  have hd₁ := broadSquare32_secant ht hu ul vl hl ur vr hr l r hord hul hur hvl hvr hhl hhr
  have hd₂ := broadTriangle32_secant ht hu vl hl Ll vr hr Lr l r hord
  have hnum := numerator32_blend t ul vl hl ur vr hr l r hcmp
  have ha : shellNumerator32 (blendRate t ul ur) (blendRate t vl vr) (blendRate t hl hr)
      (fun i => blendRate t (l i) (r i)) + 3*blendRate t Ll Lr/2 =
      (1-t)*(shellNumerator32 ul vl hl l+3*Ll/2) + t*(shellNumerator32 ur vr hr r+3*Lr/2) := by
    rw [hnum]
    unfold blendRate
    ring
  have h := affine_sub_lowerSecant_le_max ht hu ha (lowerSecant_add hd₁ hd₂)
  simpa only [broadBudget32, sub_sub] using h

def score32 (x : Coordinates32 → R) : R :=
  broadBudget32 (x (.inl 0)) (x (.inl 1)) (x (.inl 2)) (x (.inl 3)) (x ∘ Sum.inr)

private theorem score32_move {x : Coordinates32 → R} {lo c hi : R} (hl : lo < c) (hr : c < hi)
    (hlo : ∀ i, x i < c → x i ≤ lo) (hhi : ∀ i, c < x i → hi ≤ x i)
    (hsideLo : ∀ i : Fin 4, i ≠ 3 → NoNewSide (1/2) (moveLevel c lo x (.inl i)) (x (.inl i)))
    (hsideHi : ∀ i : Fin 4, i ≠ 3 → NoNewSide (1/2) (moveLevel c hi x (.inl i)) (x (.inl i))) :
    score32 x ≤ max (score32 (moveLevel c lo x)) (score32 (moveLevel c hi x)) := by
  let t := (c-lo)/(hi-lo)
  let xl := moveLevel c lo x
  let xr := moveLevel c hi x
  have hgap : 0 < hi-lo := sub_pos.mpr (hl.trans hr)
  have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr hl.le) hgap.le
  have hu : t ≤ 1 := (div_le_one hgap).mpr (sub_le_sub_right hr.le _)
  have hmid (i : Coordinates32) : blendRate t (xl i) (xr i) = x i :=
    (moveLevel_barycenter x lo c hi (hl.trans hr) i).symm
  have hcmp (i j : Fin 9) (h : blendRate t (xl (.inr i)) (xr (.inr i)) ≤
      blendRate t (xl (.inr j)) (xr (.inr j))) :
      xl (.inr i) ≤ xl (.inr j) ∧ xr (.inr i) ≤ xr (.inr j) := by
    rw [hmid,hmid] at h
    exact ⟨perturbation_preserves_closed_order hlo (fun k hk => (hl.trans hr).le.trans (hhi k hk)) h,
      perturbation_preserves_closed_order (fun k hk => (hlo k hk).trans (hl.trans hr).le) hhi h⟩
  have hL (i : Fin 4) (hi : i ≠ 3) : NoNewSide (1/2) (xl (.inl i))
      (blendRate t (xl (.inl i)) (xr (.inl i))) := by rw [hmid]; exact hsideLo i hi
  have hR (i : Fin 4) (hi : i ≠ 3) : NoNewSide (1/2) (xr (.inl i))
      (blendRate t (xl (.inl i)) (xr (.inl i))) := by rw [hmid]; exact hsideHi i hi
  have h := broadBudget32_chamber_le_max ht hu (xl (.inl 0)) (xl (.inl 1)) (xl (.inl 2)) (xl (.inl 3))
    (xr (.inl 0)) (xr (.inl 1)) (xr (.inl 2)) (xr (.inl 3)) (xl ∘ Sum.inr) (xr ∘ Sum.inr) hcmp
    (hL 0 (by decide)) (hR 0 (by decide)) (hL 1 (by decide)) (hR 1 (by decide))
    (hL 2 (by decide)) (hR 2 (by decide))
  simpa only [score32, Function.comp_apply, hmid] using h

end Algebra

noncomputable section

private def outerGrid32 : Finset ℝ := (grid32.map (fun q : Rat => (q : ℝ))).toFinset

private def frozen32 : Finset Coordinates32 := {.inl 0,.inl 1,.inl 2}

private def innerGrid32 (x : Coordinates32 → ℝ) : Finset ℝ :=
  insert 0 (insert 1 (frozen32.image x))

private theorem memEraseDupsCut {α : Type*} [BEq α] [LawfulBEq α] (x : α) (as : List α) :
    x ∈ as.eraseDups ↔ x ∈ as := by
  have go (as bs : List α) :
      x ∈ List.eraseDupsBy.loop (fun a b => a == b) as bs ↔ x ∈ as ∨ x ∈ bs := by
    induction as generalizing bs with
    | nil => simp [List.eraseDupsBy.loop]
    | cons a as ih =>
      cases e : bs.any (fun b => a == b)
      · simp only [List.eraseDupsBy.loop, e, ih, List.mem_cons]
        tauto
      · obtain ⟨b,hb,he⟩ := List.any_eq_true.mp e
        have ha : a ∈ bs := (beq_iff_eq.mp he).symm ▸ hb
        simp only [List.eraseDupsBy.loop, e, ih, List.mem_cons]
        constructor
        · rintro (h | h)
          · exact Or.inl (Or.inr h)
          · exact Or.inr h
        · rintro ((rfl | hs) | hs)
          · exact Or.inr ha
          · exact Or.inl hs
          · exact Or.inr hs
  simpa only [List.eraseDups,List.eraseDupsBy,List.not_mem_nil,or_false] using go as []

private theorem innerRate32_of_cap {u v h q : Rat}
    (hq : q = 0 ∨ q = u ∨ q = v ∨ q = h ∨ q = 1)
    (hcap : q ≤ u ∨ q ≤ v ∨ q ≤ h) (hu : u ≤ 1) (hv : v ≤ 1) (hh : h ≤ 1) :
    q ∈ innerRates32 u v h := by
  simp only [innerRates32, memEraseDupsCut, List.mem_cons, List.not_mem_nil, or_false]
  rcases hq with hq | hq | hq | hq | rfl
  · exact Or.inl hq
  · exact Or.inr (Or.inl hq)
  · exact Or.inr (Or.inr (Or.inl hq))
  · exact Or.inr (Or.inr (Or.inr hq))
  · rcases hcap with hc | hc | hc
    · exact Or.inr (Or.inl (le_antisymm hc hu))
    · exact Or.inr (Or.inr (Or.inl (le_antisymm hc hv)))
    · exact Or.inr (Or.inr (Or.inr (le_antisymm hc hh)))

private theorem score32_innerGrid (x y : Coordinates32 → ℝ) (hy : rateDomain32 y)
    (hxg : ∀ i, x i ∈ outerGrid32) (hf : ∀ i ∈ frozen32, y i = x i)
    (hyg : ∀ i, y i ∈ innerGrid32 x) : score32 y ≤ -59/200 := by
  have hq (i : Coordinates32) : ∃ q : Rat, (q : ℝ) = y i := by
    have hg := hyg i
    simp only [innerGrid32, Finset.mem_insert, Finset.mem_image] at hg
    rcases hg with h | h | ⟨j,hj,he⟩
    · exact ⟨0, by simpa only [Rat.cast_zero] using h.symm⟩
    · exact ⟨1, by simpa only [Rat.cast_one] using h.symm⟩
    · rcases List.mem_map.mp (List.mem_toFinset.mp (hxg j)) with ⟨q,_,hq⟩
      exact ⟨q,hq.trans he⟩
  choose q hq using hq
  have slow (j : Coordinates32) (hj : j ∈ frozen32) : q j ∈ grid32 := by
    rcases List.mem_map.mp (List.mem_toFinset.mp (hxg j)) with ⟨a,ha,he⟩
    have h : a = q j := Rat.cast_injective (he.trans ((hf j hj).symm.trans (hq j).symm))
    exact h ▸ ha
  have hs (i : Coordinates32) : q i = 0 ∨ q i = q (.inl 0) ∨ q i = q (.inl 1) ∨
      q i = q (.inl 2) ∨ q i = 1 := by
    have hg := hyg i
    simp only [innerGrid32, Finset.mem_insert, Finset.mem_image] at hg
    rcases hg with h | h | ⟨j,hj,he⟩
    · exact Or.inl (Rat.cast_injective (by simpa only [Rat.cast_zero] using (hq i).trans h))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Rat.cast_injective
        (by simpa only [Rat.cast_one] using (hq i).trans h)))))
    · have hjq : q i = q j := Rat.cast_injective ((hq i).trans (he.symm.trans ((hf j hj).symm.trans (hq j).symm)))
      simp only [frozen32, Finset.mem_insert, Finset.mem_singleton] at hj
      rcases hj with rfl | rfl | rfl
      · exact Or.inr (Or.inl hjq)
      · exact Or.inr (Or.inr (Or.inl hjq))
      · exact Or.inr (Or.inr (Or.inr (Or.inl hjq)))
  let p := fun i : Fin 9 => q (.inr i)
  have hpc : (fun j => (p j : ℝ)) = y ∘ Sum.inr := funext (fun j => hq (.inr j))
  have hc : compatible32 (q (.inl 0)) (q (.inl 1)) (q (.inl 2)) (q (.inl 3)) p := by
    apply compatible32_of_cast
    change compatible32 (q (.inl 0) : ℝ) (q (.inl 1) : ℝ) (q (.inl 2) : ℝ)
      (q (.inl 3) : ℝ) (fun j => (p j : ℝ))
    rw [hq,hq,hq,hq,hpc]
    exact hy
  have hc' := hc
  obtain ⟨_,hu₁,_,hvh,hh₁,_,hLv,_,_,hpmax⟩ := hc'
  have hL := innerRate32_of_cap (hs (.inl 3)) (Or.inr (Or.inl hLv)) hu₁ (hvh.trans hh₁) hh₁
  have hp (i : Fin 9) : p i ∈ innerRates32 (q (.inl 0)) (q (.inl 1)) (q (.inl 2)) := by
    apply innerRate32_of_cap (hs (.inr i)) ?_ hu₁ (hvh.trans hh₁) hh₁
    have he := (hpmax i).2
    generalize hj : mixedOwner32 i = j at he
    fin_cases j
    · exact Or.inl he
    · exact Or.inr (Or.inl he)
    · exact Or.inr (Or.inr he)
    · exact Or.inr (Or.inr he)
  have hb := broadBudget32_on_rationalGrid (slow (.inl 0) (by simp [frozen32]))
    (slow (.inl 1) (by simp [frozen32])) (slow (.inl 2) (by simp [frozen32])) hL hp hc
  have hb' := (Rat.cast_le (K := ℝ)).mpr hb
  have hcast : (broadBudget32 (R := Rat) (q (.inl 0)) (q (.inl 1)) (q (.inl 2)) (q (.inl 3)) p : ℝ) =
      broadBudget32 (q (.inl 0) : ℝ) (q (.inl 1) : ℝ) (q (.inl 2) : ℝ)
        (q (.inl 3) : ℝ) (fun j => (p j : ℝ)) := castBroadBudget32 _ _ _ _ _
  rw [hcast, hq, hq, hq, hq, hpc] at hb'
  simpa only [score32, Rat.cast_neg, Rat.cast_div, Rat.cast_ofNat] using hb'

/-- The audited exponent holds at every compatible real 3+2 broad rate,
conditional on using the stated analytic-input ledger. -/
theorem score32_real_bound (z : Coordinates32 → ℝ) (hz : rateDomain32 z) : score32 z ≤ -59/200 := by
  have h0 : 0 ∈ outerGrid32 := by norm_num [outerGrid32, grid32]
  have h1 : 1 ∈ outerGrid32 := by norm_num [outerGrid32, grid32]
  have hu : 9/50 ∈ outerGrid32 := by norm_num [outerGrid32, grid32]
  have hv : 6/25 ∈ outerGrid32 := by norm_num [outerGrid32, grid32]
  have hhalf : 1/2 ∈ outerGrid32 := by norm_num [outerGrid32, grid32]
  refine bound_from_nested_grids (inner := innerGrid32) (frozen := frozen32) h0 h1
    rateDomain32_unit ?_ ?_ ?_ ?_ z hz
  · intro x hx lo c hi hl hr hk hlo hhi
    have hleft := admissible_moveLevel (rateDomain32_map h0 h1 hu hv) hx hl hr
      le_rfl (hl.trans hr).le hk hlo hhi
    have hright := admissible_moveLevel (rateDomain32_map h0 h1 hu hv) hx hl hr
      (hl.trans hr).le le_rfl hk hlo hhi
    exact ⟨hleft,hright,score32_move hl hr hlo hhi
      (fun _ _ => noNewSide_moveLevel hl hr (hk _ hhalf) le_rfl (hl.trans hr).le)
      (fun _ _ => noNewSide_moveLevel hl hr (hk _ hhalf) (hl.trans hr).le le_rfl)⟩
  · intro x _ _
    refine ⟨by simp [innerGrid32],by simp [innerGrid32],fun i hi => ?_⟩
    exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hi))
  · intro x _ hxg y hy hf hyg
    exact score32_innerGrid x y hy hxg hf hyg
  · intro x _ _ y hy hf lo c hi hl hr hk hlo hhi
    have hyk (i : Coordinates32) (hmem : i ∈ frozen32) : y i ≤ lo ∨ hi ≤ y i := by
      rw [hf i hmem]
      exact hk _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hmem)))
    have hf0 (target : ℝ) : collapseGap lo hi target 0 = 0 :=
      collapseGap_fixed (hk 0 (by simp [innerGrid32]))
    have keep (i : Fin 4) (hn : i ≠ 3) : (.inl i : Coordinates32) ∈ frozen32 := by
      fin_cases i <;> simp_all [frozen32]
    have hmoved (target : ℝ) (htlo : lo ≤ target) (hthi : target ≤ hi) :
        rateDomain32 (moveLevel c target y) := by
      let f := collapseGap lo hi target
      have ff (i : Fin 4) (hn : i ≠ 3) : f (y (.inl i)) = y (.inl i) :=
        collapseGap_fixed (hyk _ (keep i hn))
      have hd := compatible32_map_frozen f (collapseGap_mono htlo hthi) (hf0 target)
        (ff 0 (by decide)) (ff 1 (by decide)) (ff 2 (by decide)) hy
      have hfd : rateDomain32 (f ∘ y) := by
        unfold rateDomain32
        change compatible32 (f (y (.inl 0))) (f (y (.inl 1))) (f (y (.inl 2)))
          (f (y (.inl 3))) (f ∘ (y ∘ Sum.inr))
        rw [ff 0 (by decide),ff 1 (by decide),ff 2 (by decide)]
        exact hd
      exact (funext (collapseGap_eq_moveLevel y hl hr hlo hhi)) ▸ hfd
    have hside (target : ℝ) (i : Fin 4) (hn : i ≠ 3) :
        NoNewSide (1/2) (moveLevel c target y (.inl i)) (y (.inl i)) := by
      rw [← collapseGap_eq_moveLevel y hl hr hlo hhi]
      rw [collapseGap_fixed (hyk _ (keep i hn))]
      exact ⟨id,id⟩
    exact ⟨hmoved lo le_rfl (hl.trans hr).le,hmoved hi (hl.trans hr).le le_rfl,
      score32_move hl hr hlo hhi (hside lo) (hside hi)⟩

theorem broadBudget32_real_bound {u v h L : ℝ} {p : Fin 9 → ℝ}
    (hc : compatible32 u v h L p) : broadBudget32 u v h L p ≤ -59/200 := by
  let x : Coordinates32 → ℝ := Sum.elim ![u,v,h,L] p
  exact score32_real_bound x hc

end

end SpinSummability.CutBudget
