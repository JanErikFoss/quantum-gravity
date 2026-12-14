import CutCast41
import CutGridCoverage41

/-! Real-rate reduction for the closed 4+1 atlas, including the fast and
slack coordinates on the relabelled faces. -/
namespace SpinSummability.CutBudget

open FourPoint

abbrev AtlasCoordinates41 := Fin 3 ⊕ (Fin 6 ⊕ Fin 4)

section Atlas
variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

def oldAtlas41 (sh : Shape41) (x : AtlasCoordinates41 → R) : Fin 6 → R :=
  chartRates41 sh (x (.inl 0)) (x (.inl 1)) (x (.inl 2))

def atlasDomain41 (sh : Shape41) (x : AtlasCoordinates41 → R) : Prop :=
  9/100 ≤ x (.inl 0) ∧ x (.inl 0) ≤ x (.inl 1) ∧ x (.inl 1) ≤ x (.inl 2) ∧ x (.inl 2) ≤ 1 ∧
    compatible41 (oldAtlas41 sh x) (fun i => x (.inr (.inl i))) (fun i => x (.inr (.inr i)))

def atlasScore41 (sh : Shape41) (x : AtlasCoordinates41 → R) : R :=
  atlasBudget41 worstSignedCost41 sh (x (.inl 0)) (x (.inl 1)) (x (.inl 2))
    (fun i => x (.inr (.inl i))) (fun i => x (.inr (.inr i)))

theorem atlasDomain41_unit (sh : Shape41) (x : AtlasCoordinates41 → R) (hx : atlasDomain41 sh x) :
    ∀ i, 0 ≤ x i ∧ x i ≤ 1 := by
  obtain ⟨hm,hmg,hgh,hh,hc⟩ := hx
  let y : Coordinates41 → R := Sum.elim (oldAtlas41 sh x) (fun i => x (.inr i))
  have hy : rateDomain41 y := hc
  have hx0 := (by positivity : 0 ≤ (9 : R)/100).trans hm
  intro i
  rcases i with i | i
  · fin_cases i
    · exact ⟨hx0,hmg.trans (hgh.trans hh)⟩
    · exact ⟨hx0.trans hmg,hgh.trans hh⟩
    · exact ⟨hx0.trans (hmg.trans hgh),hh⟩
  · exact rateDomain41_unit y hy (.inr i)

theorem atlasDomain41_map {knots : Finset R} (hz : 0 ∈ knots) (ho : 1 ∈ knots)
    (hs : 9/100 ∈ knots) (sh : Shape41) (f : R → R) (hf : Monotone f)
    (hfix : ∀ k ∈ knots, f k = k) (x : AtlasCoordinates41 → R) (hx : atlasDomain41 sh x) :
    atlasDomain41 sh (f ∘ x) := by
  rcases hx with ⟨hm,hmg,hgh,hh,hc⟩
  refine ⟨hfix _ hs ▸ hf hm,hf hmg,hf hgh,hfix _ ho ▸ hf hh,?_⟩
  have h := compatible41_map f hf (hfix _ hz) (hfix _ ho) (hfix _ hs) hc
  simpa only [oldAtlas41, Function.comp_apply, chartRates41_map] using h

private theorem atlasDomain41_map_frozen (sh : Shape41) (f : R → R) (hf : Monotone f)
    (hz : f 0 = 0) (x : AtlasCoordinates41 → R) (hx : atlasDomain41 sh x)
    (hfix : ∀ i : Fin 3, f (x (.inl i)) = x (.inl i)) : atlasDomain41 sh (f ∘ x) := by
  have hU : f ∘ oldAtlas41 sh x = oldAtlas41 sh x := by
    simp only [oldAtlas41, chartRates41_map, hfix]
  rcases hx with ⟨hm,hmg,hgh,hh,hc⟩
  have hmc := compatible41_map_frozen f hf hz hU hc
  unfold atlasDomain41 oldAtlas41
  simp only [Function.comp_apply, hfix]
  exact ⟨hm,hmg,hgh,hh,hmc⟩

def chartSource41 : Shape41 → Fin 6 → Fin 3
  | .star => ![2,2,2,0,1,1]
  | .square => ![0,2,2,2,2,1]
  | .diamond => ![0,2,2,2,2,2]

def weightSource41 (sh : Shape41) : Fin 10 → AtlasCoordinates41 :=
  Fin.append (fun i : Fin 6 => (Sum.inl (chartSource41 sh i) : AtlasCoordinates41))
    (fun i : Fin 4 => (Sum.inr (Sum.inr i) : AtlasCoordinates41))

theorem joined_atlas41_source (sh : Shape41) (x : AtlasCoordinates41 → R) (i : Fin 10) :
    joinedWeights41 (oldAtlas41 sh x) (fun j => x (.inr (.inr j))) i = x (weightSource41 sh i) := by
  cases sh <;> fin_cases i <;> rfl

theorem atlasScore41_move {sh : Shape41} {x : AtlasCoordinates41 → R} {lo c hi : R}
    (hl : lo < c) (hr : c < hi) (hlo : ∀ i, x i < c → x i ≤ lo) (hhi : ∀ i, c < x i → hi ≤ x i)
    (hmg : x (.inl 0) ≤ x (.inl 1)) (hgh : x (.inl 1) ≤ x (.inl 2)) :
    atlasScore41 sh x ≤ max (atlasScore41 sh (moveLevel c lo x)) (atlasScore41 sh (moveLevel c hi x)) := by
  let t := (c-lo)/(hi-lo)
  let xl := moveLevel c lo x
  let xr := moveLevel c hi x
  have hd : 0 < hi-lo := sub_pos.mpr (hl.trans hr)
  have ht : 0 < t := div_pos (sub_pos.mpr hl) hd
  have hu : t < 1 := (div_lt_one hd).mpr (sub_lt_sub_right hr _)
  have hmid (i : AtlasCoordinates41) : blendRate t (xl i) (xr i) = x i :=
    (moveLevel_barycenter x lo c hi (hl.trans hr) i).symm
  have hpres (i j : AtlasCoordinates41) (h : x i ≤ x j) : xl i ≤ xl j ∧ xr i ≤ xr j :=
    ⟨perturbation_preserves_closed_order hlo (fun k hk => (hl.trans hr).le.trans (hhi k hk)) h,
      perturbation_preserves_closed_order (fun k hk => (hlo k hk).trans (hl.trans hr).le) hhi h⟩
  have hcmp (i j : AtlasCoordinates41) (h : blendRate t (xl i) (xr i) ≤ blendRate t (xl j) (xr j)) :
      xl i ≤ xl j ∧ xr i ≤ xr j := hpres i j (by simpa only [hmid] using h)
  have hslow := worstSignedCost41_blend (xl ∘ weightSource41 sh) (xr ∘ weightSource41 sh) ht.le hu.le
    (fun i j h => hcmp (weightSource41 sh i) (weightSource41 sh j) h)
  have hm := hpres (.inl 0) (.inl 1) hmg
  have hg := hpres (.inl 1) (.inl 2) hgh
  have hb := atlasBudget41_chamber_le_max ht hu worstSignedCost41 sh
    (xl (.inl 0)) (xl (.inl 1)) (xl (.inl 2)) (xr (.inl 0)) (xr (.inl 1)) (xr (.inl 2))
    (fun i => xl (.inr (.inl i))) (fun i => xr (.inr (.inl i)))
    (fun i => xl (.inr (.inr i))) (fun i => xr (.inr (.inr i))) hm.1 hg.1 hm.2 hg.2
    (fun i j => hcmp (.inr (.inl i)) (.inr (.inl j)))
  have hs : upperSecant t
      (worstSignedCost41 (joinedWeights41 (oldAtlas41 sh xl) (fun i => xl (.inr (.inr i)))))
      (worstSignedCost41 (fun i => blendRate t
        (joinedWeights41 (oldAtlas41 sh xl) (fun j => xl (.inr (.inr j))) i)
        (joinedWeights41 (oldAtlas41 sh xr) (fun j => xr (.inr (.inr j))) i)))
      (worstSignedCost41 (joinedWeights41 (oldAtlas41 sh xr) (fun i => xr (.inr (.inr i))))) := by
    have hsL : joinedWeights41 (oldAtlas41 sh xl) (fun j => xl (.inr (.inr j))) = xl ∘ weightSource41 sh :=
      funext (joined_atlas41_source sh xl)
    have hsR : joinedWeights41 (oldAtlas41 sh xr) (fun j => xr (.inr (.inr j))) = xr ∘ weightSource41 sh :=
      funext (joined_atlas41_source sh xr)
    rw [hsL,hsR]
    exact hslow
  simpa only [atlasScore41, hmid] using hb hs

end Atlas

noncomputable section

private def outerGrid41 : Finset ℝ := ((0::slowGrid41).map (fun q : Rat => (q : ℝ))).toFinset

private def frozenAtlas41 : Finset AtlasCoordinates41 := {.inl 0,.inl 1,.inl 2}

private def innerGrid41 (x : AtlasCoordinates41 → ℝ) : Finset ℝ :=
  insert 0 (insert 1 (frozenAtlas41.image x))

private theorem innerRate41_of_cap {sh : Shape41} {q m g h : Rat}
    (hq : q = 0 ∨ q = m ∨ q = g ∨ q = h ∨ q = 1)
    (j : Fin 6) (hc : q ≤ chartRates41 sh m g h j) (hm : m ≤ g) (hg : g ≤ h) (hh : h ≤ 1) :
    q ∈ innerRates41 m g h := by
  simp only [innerRates41, List.mem_dedup, List.mem_cons, List.not_mem_nil, or_false]
  rcases hq with hq | hq | hq | hq | rfl
  · exact Or.inl hq
  · exact Or.inr (Or.inl hq)
  · exact Or.inr (Or.inr (Or.inl hq))
  · exact Or.inr (Or.inr (Or.inr hq))
  · cases sh <;> fin_cases j <;> first
    | exact Or.inr (Or.inl (le_antisymm hc (hm.trans (hg.trans hh))))
    | exact Or.inr (Or.inr (Or.inl (le_antisymm hc (hg.trans hh))))
    | exact Or.inr (Or.inr (Or.inr (le_antisymm hc hh)))

private theorem atlasScore41_innerGrid (sh : Shape41) (x y : AtlasCoordinates41 → ℝ)
    (hy : atlasDomain41 sh y) (hxg : ∀ i, x i ∈ outerGrid41)
    (hf : ∀ i ∈ frozenAtlas41, y i = x i) (hyg : ∀ i, y i ∈ innerGrid41 x) :
    atlasScore41 sh y ≤ -27/200 := by
  have exist (i : AtlasCoordinates41) : ∃ q : Rat, (q : ℝ) = y i := by
    have hh := hyg i
    simp only [innerGrid41, Finset.mem_insert, Finset.mem_image] at hh
    rcases hh with h | h | ⟨j,_,he⟩
    · exact ⟨0, by simpa only [Rat.cast_zero] using h.symm⟩
    · exact ⟨1, by simpa only [Rat.cast_one] using h.symm⟩
    · rcases List.mem_map.mp (List.mem_toFinset.mp (hxg j)) with ⟨q,_,hq⟩
      exact ⟨q,hq.trans he⟩
  choose q hq using exist
  obtain ⟨hfloor,hmg,hgh,hh,hc⟩ := hy
  have hs0 : 0 < y (.inl 0) := (by norm_num : (0 : ℝ) < 9/100).trans_le hfloor
  have hspos (i : Fin 3) : 0 < y (.inl i) := by
    fin_cases i
    · exact hs0
    · exact hs0.trans_le hmg
    · exact hs0.trans_le (hmg.trans hgh)
  have keep (i : Fin 3) : (.inl i : AtlasCoordinates41) ∈ frozenAtlas41 := by
    fin_cases i <;> simp [frozenAtlas41]
  have slow (i : Fin 3) : q (.inl i) ∈ slowGrid41 := by
    obtain ⟨a,ha,he⟩ := List.mem_map.mp (List.mem_toFinset.mp (hxg (.inl i)))
    have h : a = q (.inl i) := Rat.cast_injective (he.trans ((hf (.inl i) (keep i)).symm.trans (hq (.inl i)).symm))
    rcases List.mem_cons.mp ha with ha | ha
    · have hz : y (.inl i) = 0 := by rw [← hq, ← h, ha, Rat.cast_zero]
      exact (ne_of_gt (hspos i) hz).elim
    · exact h ▸ ha
  have axis (i : AtlasCoordinates41) : q i = 0 ∨ q i = q (.inl 0) ∨ q i = q (.inl 1) ∨
      q i = q (.inl 2) ∨ q i = 1 := by
    have hg := hyg i
    simp only [innerGrid41, Finset.mem_insert, Finset.mem_image] at hg
    rcases hg with h | h | ⟨j,hj,he⟩
    · exact Or.inl (Rat.cast_injective (by simpa only [Rat.cast_zero] using (hq i).trans h))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Rat.cast_injective
        (by simpa only [Rat.cast_one] using (hq i).trans h)))))
    · have hjq : q i = q j := Rat.cast_injective ((hq i).trans (he.symm.trans ((hf j hj).symm.trans (hq j).symm)))
      simp only [frozenAtlas41, Finset.mem_insert, Finset.mem_singleton] at hj
      rcases hj with rfl | rfl | rfl
      · exact Or.inr (Or.inl hjq)
      · exact Or.inr (Or.inr (Or.inl hjq))
      · exact Or.inr (Or.inr (Or.inr (Or.inl hjq)))
  let p := fun i : Fin 6 => q (.inr (.inl i))
  let L := fun i : Fin 4 => q (.inr (.inr i))
  let U := chartRates41 sh (q (.inl 0)) (q (.inl 1)) (q (.inl 2))
  have pcast : (fun i => (p i : ℝ)) = fun i => y (.inr (.inl i)) := funext (fun i => hq _)
  have Lcast : (fun i => (L i : ℝ)) = fun i => y (.inr (.inr i)) := funext (fun i => hq _)
  have Ucast : ((fun z : Rat => (z : ℝ)) ∘ U) = oldAtlas41 sh y := by
    unfold U oldAtlas41
    rw [chartRates41_map,hq,hq,hq]
  have hmQ : q (.inl 0) ≤ q (.inl 1) := Rat.cast_le.mp (by rw [hq,hq]; exact hmg)
  have hgQ : q (.inl 1) ≤ q (.inl 2) := Rat.cast_le.mp (by rw [hq,hq]; exact hgh)
  have hhQ : q (.inl 2) ≤ 1 := Rat.cast_le.mp (by rw [hq,Rat.cast_one]; exact hh)
  have hcQ : compatible41 U p L := by
    apply compatible41_of_cast (chartOldUltra41 sh hmQ hgQ)
    change compatible41 ((fun z : Rat => (z : ℝ)) ∘ U) (fun i => (p i : ℝ)) (fun i => (L i : ℝ))
    rw [Ucast,pcast,Lcast]
    exact hc
  have hp (i : Fin 6) := innerRate41_of_cap (axis (.inr (.inl i))) i (hcQ.2.1 i).2.2.2 hmQ hgQ hhQ
  have hL (i : Fin 4) := innerRate41_of_cap (axis (.inr (.inr i))) (face41 i)[0]!
    ((hcQ.2.2 i).2.1.trans (min_le_left _ _)) hmQ hgQ hhQ
  have hb := atlasBudget41_on_rationalGrid (slow 0) (slow 1) (slow 2) hmQ hgQ hp hL hcQ
  have hb' := (Rat.cast_le (K := ℝ)).mpr hb
  have hcast : (atlasBudget41 (R := Rat) worstSignedCost41 sh (q (.inl 0)) (q (.inl 1)) (q (.inl 2)) p L : ℝ) =
      atlasBudget41 worstSignedCost41 sh (q (.inl 0) : ℝ) (q (.inl 1) : ℝ) (q (.inl 2) : ℝ)
        (fun i => (p i : ℝ)) (fun i => (L i : ℝ)) := castAtlasBudget41 sh _ _ _ _ _
  rw [hcast,hq,hq,hq,pcast,Lcast] at hb'
  simpa only [atlasScore41,Rat.cast_neg,Rat.cast_div,Rat.cast_ofNat] using hb'

theorem atlasScore41_real_bound (sh : Shape41) (z : AtlasCoordinates41 → ℝ) (hz : atlasDomain41 sh z) :
    atlasScore41 sh z ≤ -27/200 := by
  have h0 : 0 ∈ outerGrid41 := by norm_num [outerGrid41, slowGrid41]
  have h1 : 1 ∈ outerGrid41 := by norm_num [outerGrid41, slowGrid41]
  have hs : 9/100 ∈ outerGrid41 := by norm_num [outerGrid41, slowGrid41]
  refine bound_from_nested_grids (inner := innerGrid41) (frozen := frozenAtlas41) h0 h1
    (atlasDomain41_unit sh) ?_ ?_ ?_ ?_ z hz
  · intro x hx lo c hi hl hr hk hlo hhi
    have left := admissible_moveLevel (atlasDomain41_map h0 h1 hs sh) hx hl hr le_rfl (hl.trans hr).le hk hlo hhi
    have right := admissible_moveLevel (atlasDomain41_map h0 h1 hs sh) hx hl hr (hl.trans hr).le le_rfl hk hlo hhi
    exact ⟨left,right,atlasScore41_move hl hr hlo hhi hx.2.1 hx.2.2.1⟩
  · intro x _ _
    refine ⟨by simp [innerGrid41],by simp [innerGrid41],fun i hi => ?_⟩
    exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hi))
  · intro x _ hxg y hy hf hyg
    exact atlasScore41_innerGrid sh x y hy hxg hf hyg
  · intro x _ _ y hy hfy lo c hi hl hr hk hlo hhi
    have keep (i : Fin 3) : (.inl i : AtlasCoordinates41) ∈ frozenAtlas41 := by
      fin_cases i <;> simp [frozenAtlas41]
    have hyk (i : Fin 3) : y (.inl i) ≤ lo ∨ hi ≤ y (.inl i) := by
      rw [hfy _ (keep i)]
      exact hk _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (keep i))))
    have moved (target : ℝ) (htlo : lo ≤ target) (hthi : target ≤ hi) :
        atlasDomain41 sh (moveLevel c target y) := by
      let f := collapseGap lo hi target
      have hfd := atlasDomain41_map_frozen sh f (collapseGap_mono htlo hthi)
        (collapseGap_fixed (hk 0 (by simp [innerGrid41]))) y hy (fun i => collapseGap_fixed (hyk i))
      exact (funext (collapseGap_eq_moveLevel y hl hr hlo hhi)) ▸ hfd
    exact ⟨moved lo le_rfl (hl.trans hr).le,moved hi (hl.trans hr).le le_rfl,
      atlasScore41_move hl hr hlo hhi hy.2.1 hy.2.2.1⟩

theorem chartBudget41_real_bound {sh : Shape41} {m g h : ℝ} {p : Fin 6 → ℝ} {L : Fin 4 → ℝ}
    (hfloor : 9/100 ≤ m) (hm : m ≤ g) (hg : g ≤ h) (hh : h ≤ 1)
    (hc : compatible41 (chartRates41 sh m g h) p L) :
    atlasBudget41 worstSignedCost41 sh m g h p L ≤ -27/200 := by
  let z : AtlasCoordinates41 → ℝ := Sum.elim ![m,g,h] (Sum.elim p L)
  exact atlasScore41_real_bound sh z ⟨hfloor,hm,hg,hh,hc⟩

/-- Every admissible broad 4+1 rate has a closed chart with this exponent
bound, after relabelling the old vertices and their induced face slots. -/
theorem broadAtlas41_real_bound {U p : Fin 6 → ℝ} {L : Fin 4 → ℝ}
    (hc : compatible41 U p L) :
    ∃ order ∈ vertexOrders41, ∃ sh m g h,
      U ∘ edgeOrder41 order = chartRates41 sh m g h ∧
      compatible41 (chartRates41 sh m g h) (p ∘ edgeOrder41 order) (L ∘ faceOrder41 order) ∧
      atlasBudget41 worstSignedCost41 sh m g h (p ∘ edgeOrder41 order) (L ∘ faceOrder41 order) ≤ -27/200 := by
  obtain ⟨order,ho,sh,hsh⟩ := covering_charts41 U hc.1
  let U' := U ∘ edgeOrder41 order
  let m := U' (lowIndex41 sh)
  let g := U' (midIndex41 sh)
  let h := U' (topIndex41 sh)
  have hm : m ≤ g := hsh.1
  have hg : g ≤ h := hsh.2.1
  have hEq : U' = chartRates41 sh m g h := by
    funext i
    have he := hsh.2.2 i
    cases sh <;> fin_cases i <;> exact he
  have hc' : compatible41 U' (p ∘ edgeOrder41 order) (L ∘ faceOrder41 order) := by
    apply compatible41_relabel order ho hc
    rw [show U ∘ edgeOrder41 order = U' from rfl, hEq]
    exact chartOldUltra41 sh hm hg
  have hfloor : 9/100 ≤ m := (hc'.2.1 (lowIndex41 sh)).1
  have hh : h ≤ 1 := (hc'.2.1 (topIndex41 sh)).2.1
  have hcomp := hEq ▸ hc'
  exact ⟨order,ho,sh,m,g,h,hEq,hcomp,chartBudget41_real_bound hfloor hm hg hh hcomp⟩

end

end SpinSummability.CutBudget
