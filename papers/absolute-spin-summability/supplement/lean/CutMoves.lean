import Chambers
import CutCharts
import CutOrderedCost

/-! Admissibility survives rounding a whole occupied rate level. -/
namespace SpinSummability.CutBudget

open FourPoint

section Moves
variable {R : Type*} [LinearOrder R]

/-- On occupied levels, collapsing an empty gap apart from one level is
the same operation as moving that one level. This extension is monotone
on the whole line, including on unoccupied levels. -/
def collapseGap (lo hi target x : R) : R :=
  if lo < x ∧ x < hi then target else x

theorem collapseGap_mono {lo hi target : R} (hl : lo ≤ target) (hr : target ≤ hi) :
    Monotone (collapseGap lo hi target) := by
  intro a b hab
  unfold collapseGap
  split <;> split
  · exact le_rfl
  · rename_i ha hb
    exact hr.trans (le_of_not_gt (fun hn => hb ⟨ha.1.trans_le hab,hn⟩))
  · rename_i ha hb
    exact (le_of_not_gt (fun hn => ha ⟨hn,hab.trans_lt hb.2⟩)).trans hl
  · exact hab

theorem collapseGap_eq_moveLevel {ι : Type*} (x : ι → R) {lo c hi target : R}
    (hl : lo < c) (hr : c < hi) (hlo : ∀ i, x i < c → x i ≤ lo)
    (hhi : ∀ i, c < x i → hi ≤ x i) (i : ι) :
    collapseGap lo hi target (x i) = moveLevel c target x i := by
  rcases lt_trichotomy (x i) c with h | h | h
  · simp [collapseGap, moveLevel, h.ne, not_lt_of_ge (hlo i h)]
  · simp [collapseGap, moveLevel, h, hl, hr]
  · simp [collapseGap, moveLevel, h.ne', not_lt_of_ge (hhi i h)]

theorem collapseGap_fixed {lo hi target x : R} (hx : x ≤ lo ∨ hi ≤ x) :
    collapseGap lo hi target x = x := by
  rcases hx with h | h <;> simp [collapseGap, not_lt_of_ge h]

/-- A domain stable under monotone maps fixing the knots is stable under
either endpoint move used by `bound_from_nested_grids`. -/
theorem admissible_moveLevel {ι : Type*} {knots : Finset R} {domain : (ι → R) → Prop}
    (hmap : ∀ f : R → R, Monotone f → (∀ k ∈ knots, f k = k) →
      ∀ x, domain x → domain (f ∘ x))
    {x : ι → R} (hx : domain x) {lo c hi target : R} (hl : lo < c) (hr : c < hi)
    (hleft : lo ≤ target) (hright : target ≤ hi)
    (hknots : ∀ k ∈ knots, k ≤ lo ∨ hi ≤ k)
    (hlo : ∀ i, x i < c → x i ≤ lo) (hhi : ∀ i, c < x i → hi ≤ x i) :
    domain (moveLevel c target x) := by
  have h := hmap (collapseGap lo hi target) (collapseGap_mono hleft hright)
    (fun k hk => collapseGap_fixed (hknots k hk)) x hx
  exact (funext (collapseGap_eq_moveLevel x hl hr hlo hhi)) ▸ h

end Moves

section CutMaps
variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

omit [Field R] [IsStrictOrderedRing R] in
theorem rowMax32_map (f : R → R) (hf : Monotone f) (p : Fin 9 → R) (b : Bool) :
    rowMax32 (f ∘ p) b = f (rowMax32 p b) := by
  cases b <;> simp [rowMax32, fastRow32, ← hf.map_max, Function.comp_apply]

omit [IsStrictOrderedRing R] in
/-- All 3+2 admissibility inequalities survive simultaneous rounding,
provided only the floor and unit knots are fixed. -/
theorem compatible32_map (f : R → R) (hf : Monotone f)
    (hz : f 0 = 0) (ho : f 1 = 1) (hu : f (9/50) = 9/50) (hv : f (6/25) = 6/25)
    {u v h L : R} {p : Fin 9 → R} (hc : compatible32 u v h L p) :
    compatible32 (f u) (f v) (f h) (f L) (f ∘ p) := by
  rcases hc with ⟨ha,hb,hc,hd,he,hf₀,hf₁,hf₂,hf₃,hp⟩
  refine ⟨hu ▸ hf ha,ho ▸ hf hb,hv ▸ hf hc,hf hd,ho ▸ hf he,
    hz ▸ hf hf₀,hf hf₁,?_,?_,?_⟩
  · rw [rowMax32_map f hf]
    exact hf hf₂
  · rw [rowMax32_map f hf]
    exact hf hf₃
  · intro i
    have hU (j : Fin 4) : f ((![u,v,h,h] : Fin 4 → R) j) = (![f u,f v,f h,f h] : Fin 4 → R) j := by
      fin_cases j <;> rfl
    exact ⟨hz ▸ hf (hp i).1,hU _ ▸ hf (hp i).2⟩

omit [IsStrictOrderedRing R] in
/-- Once the three slow rates are fixed, a fast-only move needs to fix
zero but need not fix either external floor. -/
theorem compatible32_map_frozen (f : R → R) (hf : Monotone f) (hz : f 0 = 0)
    {u v h L : R} {p : Fin 9 → R} (hu : f u = u) (hv : f v = v) (hh : f h = h)
    (hc : compatible32 u v h L p) : compatible32 u v h (f L) (f ∘ p) := by
  rcases hc with ⟨hu₀,hu₁,hv₀,hvh,hh₁,hL,hLv,hLr₁,hLr₂,hp⟩
  refine ⟨hu₀,hu₁,hv₀,hvh,hh₁,hz ▸ hf hL,hv ▸ hf hLv,?_,?_,?_⟩
  · rw [rowMax32_map f hf]
    exact hf hLr₁
  · rw [rowMax32_map f hf]
    exact hf hLr₂
  · intro i
    have hU (j : Fin 4) : f ((![u,v,h,h] : Fin 4 → R) j) = (![u,v,h,h] : Fin 4 → R) j := by
      fin_cases j <;> first | exact hu | exact hv | exact hh
    exact ⟨hz ▸ hf (hp i).1,hU _ ▸ hf (hp i).2⟩

omit [Field R] [IsStrictOrderedRing R] in
/-- The limiting old-label triangle rule and the closed chart identities
also survive rounding, even when new ties are introduced. -/
theorem oldUltra41_map (f : R → R) (hf : Monotone f) {U : Fin 6 → R} (hU : oldUltra41 U) :
    oldUltra41 (f ∘ U) := by
  intro i
  rcases hU i with ⟨ha,hb,hc⟩
  simpa only [UltraFace, Function.comp_apply, ← hf.map_max] using And.intro (hf ha) (And.intro (hf hb) (hf hc))

omit [Field R] [IsStrictOrderedRing R] in
theorem closedChart41_map (f : R → R) (hf : Monotone f) {U : Fin 6 → R} {sh : Shape41}
    (hU : ClosedChart41 U sh) : ClosedChart41 (f ∘ U) sh :=
  ⟨hf hU.1,hf hU.2.1,fun i => congrArg f (hU.2.2 i)⟩

def faceMinimum41 (U : Fin 6 → R) (i : Fin 4) : R :=
  min (U (face41 i)[0]!) (min (U (face41 i)[1]!) (U (face41 i)[2]!))

def faceMaximum41 (p : Fin 6 → R) (i : Fin 4) : R :=
  max (p (face41 i)[0]!) (max (p (face41 i)[1]!) (p (face41 i)[2]!))

def compatible41 (U p : Fin 6 → R) (L : Fin 4 → R) : Prop :=
  oldUltra41 U ∧
  (∀ i, 9/100 ≤ U i ∧ U i ≤ 1 ∧ 0 ≤ p i ∧ p i ≤ U i) ∧
  (∀ i, 0 ≤ L i ∧ L i ≤ faceMinimum41 U i ∧ L i ≤ faceMaximum41 p i)

omit [IsStrictOrderedRing R] in
theorem compatible41_map (f : R → R) (hf : Monotone f)
    (hz : f 0 = 0) (ho : f 1 = 1) (hf₀ : f (9/100) = 9/100)
    {U p : Fin 6 → R} {L : Fin 4 → R} (hc : compatible41 U p L) :
    compatible41 (f ∘ U) (f ∘ p) (f ∘ L) := by
  rcases hc with ⟨hU,hp,hL⟩
  refine ⟨oldUltra41_map f hf hU, ?_, ?_⟩
  · intro i
    rcases hp i with ⟨ha,hb,hc,hd⟩
    exact ⟨hf₀ ▸ hf ha,ho ▸ hf hb,hz ▸ hf hc,hf hd⟩
  · intro i
    rcases hL i with ⟨ha,hb,hc⟩
    refine ⟨hz ▸ hf ha, ?_, ?_⟩
    · simpa only [faceMinimum41, Function.comp_apply, hf.map_min] using hf hb
    · simpa only [faceMaximum41, Function.comp_apply, hf.map_max] using hf hc

omit [IsStrictOrderedRing R] in
theorem compatible41_map_frozen (f : R → R) (hf : Monotone f) (hz : f 0 = 0)
    {U p : Fin 6 → R} {L : Fin 4 → R} (hfix : f ∘ U = U) (hc : compatible41 U p L) :
    compatible41 U (f ∘ p) (f ∘ L) := by
  rcases hc with ⟨hU,hp,hL⟩
  have hfix' (i : Fin 6) : f (U i) = U i := congrFun hfix i
  refine ⟨hU,?_,?_⟩
  · intro i
    rcases hp i with ⟨ha,hb,hc,hd⟩
    exact ⟨ha,hb,hz ▸ hf hc,hfix' i ▸ hf hd⟩
  · intro i
    rcases hL i with ⟨ha,hb,hc⟩
    refine ⟨hz ▸ hf ha,?_,?_⟩
    · simpa only [faceMinimum41, Function.comp_apply, hf.map_min,hfix'] using hf hb
    · simpa only [faceMaximum41, Function.comp_apply, hf.map_max] using hf hc

abbrev Coordinates32 := Fin 4 ⊕ Fin 9
abbrev Coordinates41 := Fin 6 ⊕ (Fin 6 ⊕ Fin 4)

def rateDomain32 (x : Coordinates32 → R) : Prop :=
  compatible32 (x (.inl 0)) (x (.inl 1)) (x (.inl 2)) (x (.inl 3)) (x ∘ Sum.inr)

def rateDomain41 (x : Coordinates41 → R) : Prop :=
  compatible41 (x ∘ Sum.inl) (fun i => x (.inr (.inl i))) (fun i => x (.inr (.inr i)))

omit [IsStrictOrderedRing R] in
theorem rateDomain32_map {knots : Finset R} (hz : 0 ∈ knots) (ho : 1 ∈ knots)
    (hu : 9/50 ∈ knots) (hv : 6/25 ∈ knots) (f : R → R) (hf : Monotone f)
    (hfix : ∀ k ∈ knots, f k = k) (x : Coordinates32 → R) (hx : rateDomain32 x) :
    rateDomain32 (f ∘ x) :=
  compatible32_map f hf (hfix _ hz) (hfix _ ho) (hfix _ hu) (hfix _ hv) hx

omit [IsStrictOrderedRing R] in
theorem rateDomain41_map {knots : Finset R} (hz : 0 ∈ knots) (ho : 1 ∈ knots)
    (hs : 9/100 ∈ knots) (f : R → R) (hf : Monotone f)
    (hfix : ∀ k ∈ knots, f k = k) (x : Coordinates41 → R) (hx : rateDomain41 x) :
    rateDomain41 (f ∘ x) :=
  compatible41_map f hf (hfix _ hz) (hfix _ ho) (hfix _ hs) hx

theorem rateDomain32_unit (x : Coordinates32 → R) (hx : rateDomain32 x) :
    ∀ i, 0 ≤ x i ∧ x i ≤ 1 := by
  rcases hx with ⟨hu,hu₁,hv,hvh,hh,hL,hLv,_,_,hp⟩
  have hu₀ : 0 ≤ x (.inl 0) := (by positivity : 0 ≤ (9 : R)/50).trans hu
  have hv₀ : 0 ≤ x (.inl 1) := (by positivity : 0 ≤ (6 : R)/25).trans hv
  have hv₁ := hvh.trans hh
  intro i
  rcases i with i | i
  · fin_cases i
    · exact ⟨hu₀,hu₁⟩
    · exact ⟨hv₀,hv₁⟩
    · exact ⟨hv₀.trans hvh,hh⟩
    · exact ⟨hL,hLv.trans hv₁⟩
  · refine ⟨(hp i).1,(hp i).2.trans ?_⟩
    generalize mixedOwner32 i = j
    fin_cases j <;> first | exact hu₁ | exact hv₁ | exact hh

theorem rateDomain41_unit (x : Coordinates41 → R) (hx : rateDomain41 x) :
    ∀ i, 0 ≤ x i ∧ x i ≤ 1 := by
  rcases hx with ⟨_,hp,hL⟩
  rintro (i | i | i)
  · exact ⟨(by positivity : 0 ≤ (9 : R)/100).trans (hp i).1,(hp i).2.1⟩
  · exact ⟨(hp i).2.2.1,(hp i).2.2.2.trans (hp i).2.1⟩
  · refine ⟨(hL i).1,(hL i).2.1.trans ?_⟩
    exact (min_le_left _ _).trans (hp (face41 i)[0]!).2.1

section LatticeMove

variable {ι : Type*} [DecidableEq ι]

theorem sortedRankCost_moveLevel (rank : Finset ι → R) (xs : List ι) (x : ι → R)
    {lo c hi : R} (hl : lo < c) (hr : c < hi)
    (hlo : ∀ i, x i < c → x i ≤ lo) (hhi : ∀ i, c < x i → hi ≤ x i) :
    let t := (c-lo)/(hi-lo)
    let cost := fun w : ι → R => prefixRankCost rank w ∅ (orderByRate w xs)
    cost x = (1-t)*cost (moveLevel c lo x)+t*cost (moveLevel c hi x) := by
  let t := (c-lo)/(hi-lo)
  let wl := moveLevel c lo x
  let wr := moveLevel c hi x
  have hmid : ∀ i, x i = (1-t)*wl i+t*wr i :=
    moveLevel_barycenter x lo c hi (hl.trans hr)
  have hord : ∀ i j, (1-t)*wl i+t*wr i ≤ (1-t)*wl j+t*wr j →
      wl i ≤ wl j ∧ wr i ≤ wr j := by
    intro i j h
    rw [← hmid i, ← hmid j] at h
    exact ⟨perturbation_preserves_closed_order hlo (fun k hk => (hl.trans hr).le.trans (hhi k hk)) h,
      perturbation_preserves_closed_order (fun k hk => (hlo k hk).trans (hl.trans hr).le) hhi h⟩
  have hblend := sortedRankCost_blend rank wl wr xs t hord
  rw [← funext hmid] at hblend
  exact hblend

theorem worstSortedRankCost_moveLevel (ranks : List (Finset ι → R)) (xs : List ι) (x : ι → R)
    {lo c hi : R} (hl : lo < c) (hr : c < hi)
    (hlo : ∀ i, x i < c → x i ≤ lo) (hhi : ∀ i, c < x i → hi ≤ x i) :
    let t := (c-lo)/(hi-lo)
    let cost := fun w : ι → R => worstSortedRankCost ranks w xs
    cost x ≤ (1-t)*cost (moveLevel c lo x)+t*cost (moveLevel c hi x) := by
  let t := (c-lo)/(hi-lo)
  let wl := moveLevel c lo x
  let wr := moveLevel c hi x
  have hmid : ∀ i, x i = (1-t)*wl i+t*wr i :=
    moveLevel_barycenter x lo c hi (hl.trans hr)
  have hord : ∀ i j, (1-t)*wl i+t*wr i ≤ (1-t)*wl j+t*wr j →
      wl i ≤ wl j ∧ wr i ≤ wr j := by
    intro i j h
    rw [← hmid i, ← hmid j] at h
    exact ⟨perturbation_preserves_closed_order hlo (fun k hk => (hl.trans hr).le.trans (hhi k hk)) h,
      perturbation_preserves_closed_order (fun k hk => (hlo k hk).trans (hl.trans hr).le) hhi h⟩
  have hgap : 0 < hi-lo := sub_pos.mpr (hl.trans hr)
  have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr hl.le) hgap.le
  have hu : t ≤ 1 := (div_le_one hgap).mpr (sub_le_sub_right hr.le _)
  have hblend := worstSortedRankCost_blend ranks wl wr xs ht hu hord
  rw [← funext hmid] at hblend
  exact hblend

end LatticeMove

end CutMaps

end SpinSummability.CutBudget
