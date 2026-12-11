import GrowingCutFaceWeights
import GrowingCutSharedWindows
import GrowingCutSquareFull
import Mathlib.Data.Fin.Tuple.Sort

/-! Route the physical cut-label data to the already verified full
triangle and square daughter estimates. -/
namespace SpinSummability.GrowingCut
open MeasureTheory
open scoped ENNReal

def localCutAcross (x : Fin 4 → Bool) (i j : Fin 4) : Prop :=
  ∃ k l : Fin 4, k ≠ l ∧ k ≠ i ∧ k ≠ j ∧ l ≠ i ∧ l ≠ j ∧ x k ≠ x l

instance (x : Fin 4 → Bool) (i j : Fin 4) : Decidable (localCutAcross x i j) :=
  inferInstanceAs (Decidable (∃ k l : Fin 4, k ≠ l ∧ k ≠ i ∧ k ≠ j ∧ l ≠ i ∧ l ≠ j ∧ x k ≠ x l))

def cutDaughterSides (cut : Cut) (d : OldVertex) : Fin 4 → Bool :=
  cut ∘ refinementApex d

def localCutTrue (x : Fin 4 → Bool) : ℕ := ∑ i, if x i then 1 else 0

def localCutCycleSize (x : Fin 4 → Bool) : ℕ := localCutTrue x * (4-localCutTrue x)

theorem localCutAcross_transport (x : Fin 4 → Bool) (p : Equiv.Perm (Fin 4))
    (i j : Fin 4) (h : localCutAcross (x ∘ p) i j) : localCutAcross x (p i) (p j) := by
  obtain ⟨k,l,hkl,hki,hkj,hli,hlj,h⟩ := h
  exact ⟨p k,p l,p.injective.ne hkl,p.injective.ne hki,p.injective.ne hkj,
    p.injective.ne hli,p.injective.ne hlj,h⟩

theorem localCutCycleSize_perm (x : Fin 4 → Bool) (p : Equiv.Perm (Fin 4)) :
    localCutCycleSize (x ∘ p) = localCutCycleSize x := by
  have h : localCutTrue (x ∘ p) = localCutTrue x :=
    Fintype.sum_equiv p _ _ (fun _ => rfl)
  simp only [localCutCycleSize, h]

private theorem sortedBool_four (x : Fin 4 → Bool) (h : Monotone x) :
    x = ![false,false,false,false] ∨ x = ![false,false,false,true] ∨
    x = ![false,false,true,true] ∨ x = ![false,true,true,true] ∨
    x = ![true,true,true,true] := by
  have hbad : ¬ true ≤ false := by decide
  have h01 := h (show (0 : Fin 4) ≤ 1 by decide)
  have h12 := h (show (1 : Fin 4) ≤ 2 by decide)
  have h23 := h (show (2 : Fin 4) ≤ 3 by decide)
  cases h0 : x 0 <;> cases h1 : x 1 <;> cases h2 : x 2 <;> cases h3 : x 3 <;>
    simp_all only [Bool.false_le, Bool.le_true]
  all_goals
    first
    | left; ext i; fin_cases i <;> assumption
    | right; left; ext i; fin_cases i <;> assumption
    | right; right; left; ext i; fin_cases i <;> assumption
    | right; right; right; left; ext i; fin_cases i <;> assumption
    | right; right; right; right; ext i; fin_cases i <;> assumption

private theorem trianglePatternA :
    ∀ i j : Fin 3, i ≠ j → localCutAcross (![false,false,false,true] : Fin 4 → Bool)
      i.castSucc j.castSucc := by decide

private theorem trianglePatternB :
    ∀ i j : Fin 3, i ≠ j → localCutAcross (![false,true,true,true] : Fin 4 → Bool)
      i.succ j.succ := by decide

private theorem squarePattern :
    ∀ i : Fin 4, localCutAcross (![false,false,true,true] : Fin 4 → Bool)
      (Equiv.swap 1 2 i) (Equiv.swap 1 2 (i+1)) := by decide

private theorem triangleRotate (i : Fin 3) : finRotate 4 i.castSucc = i.succ := by
  exact finRotate_of_lt i.isLt

private theorem normalizedCut_routes (x : Fin 4 → Bool) (h : Monotone x) :
    localCutCycleSize x = 0 ∨
    (localCutCycleSize x = 3 ∧ ∃ p : Equiv.Perm (Fin 4),
      ∀ i j : Fin 3, i ≠ j → localCutAcross x (p i.castSucc) (p j.castSucc)) ∨
    (localCutCycleSize x = 4 ∧ ∃ p : Equiv.Perm (Fin 4),
      ∀ i : Fin 4, localCutAcross x (p i) (p (i+1))) := by
  rcases sortedBool_four x h with h | h | h | h | h <;> subst x
  · left
    decide
  · right; left
    exact ⟨by decide, Equiv.refl _, trianglePatternA⟩
  · right; right
    exact ⟨by decide, Equiv.swap 1 2, squarePattern⟩
  · right; left
    refine ⟨by decide, finRotate 4, ?_⟩
    intro i j hij
    rw [triangleRotate, triangleRotate]
    exact trianglePatternB i j hij
  · left
    decide

/-- The complementary-pair graph routes any physical daughter to
the inactive, triangle, or square estimate. -/
theorem localCut_routes (x : Fin 4 → Bool) :
    localCutCycleSize x = 0 ∨
    (localCutCycleSize x = 3 ∧ ∃ p : Equiv.Perm (Fin 4),
      ∀ i j : Fin 3, i ≠ j → localCutAcross x (p i.castSucc) (p j.castSucc)) ∨
    (localCutCycleSize x = 4 ∧ ∃ p : Equiv.Perm (Fin 4),
      ∀ i : Fin 4, localCutAcross x (p i) (p (i+1))) := by
  let e := Tuple.sort x
  have he := localCutCycleSize_perm x e
  rcases normalizedCut_routes (x ∘ e) (Tuple.monotone_sort x) with h | ⟨h,p,hp⟩ | ⟨h,p,hp⟩
  · exact Or.inl (he ▸ h)
  · exact Or.inr (Or.inl ⟨he ▸ h, p.trans e,
      fun i j hij => localCutAcross_transport x e _ _ (hp i j hij)⟩)
  · exact Or.inr (Or.inr ⟨he ▸ h, p.trans e,
      fun i => localCutAcross_transport x e _ _ (hp i)⟩)

def crossSpinLower (b : RefinementData) (cut : Cut) (K : ℝ) : Prop :=
  ∀ e : SharedTetrahedron, crossing cut e.val →
    0 < b.internalSpin (oldEdgeOmittedTriangle e) ∧
      K ≤ (b.internalSpin (oldEdgeOmittedTriangle e) : ℝ) + 2

private theorem oldEdgeOmittedTriangle_eq (d u v k l : OldVertex)
    (hdu : d ≠ u) (hdv : d ≠ v) (huv : u ≠ v)
    (hkl : k ≠ l) (hkd : k ≠ d) (hku : k ≠ u) (hkv : k ≠ v)
    (hld : l ≠ d) (hlu : l ≠ u) (hlv : l ≠ v) :
    oldEdgeOmittedTriangle (sharedTetrahedron k l hkl) =
      omittedTriangle d u v hdu hdv huv := by
  apply Subtype.ext
  have he : (oldEdgeOmittedTriangle (sharedTetrahedron k l hkl)).val =
      ({k,l} : Finset OldVertex)ᶜ := by
    unfold oldEdgeOmittedTriangle sharedTetrahedron
    split
    · rfl
    · ext i
      simp [and_comm]
  rw [he]
  apply Eq.symm
  apply Finset.eq_of_subset_of_card_le
  · simp only [omittedTriangle, Finset.subset_iff, Finset.mem_insert, Finset.mem_singleton,
      Finset.mem_compl, not_or]
    rintro i (rfl | rfl | rfl)
    · exact ⟨hkd.symm,hld.symm⟩
    · exact ⟨hku.symm,hlu.symm⟩
    · exact ⟨hkv.symm,hlv.symm⟩
  · have h := (oldEdgeOmittedTriangle (sharedTetrahedron k l hkl)).property
    rw [he] at h
    rw [h]
    exact (omittedTriangle d u v hdu hdv huv).property.ge

theorem refinementSlotSpin_eq_local (b : RefinementData) (d : OldVertex) (i j : Fin 4) :
    refinementSlotSpin b d (sortedGroupSlot i j) = refinementRaySpin b (refinementLocalRay d i j) := by
  unfold sortedGroupSlot
  split
  · rfl
  · exact refinementLocalRay_spin_symm b d j i

/-- A complementary local cut edge has exactly its global
crossing old-edge spin, with the same EPRL phase convention. -/
theorem refinementDaughter_active_slot (b : RefinementData) (cut : Cut) (K : ℝ)
    (hK : crossSpinLower b cut K) (d : OldVertex) (z : SharedRays) (i j : Fin 4)
    (hij : i ≠ j) (h : localCutAcross (cutDaughterSides cut d) i j) :
    let data := refinementDaughter b d z
    let e := sortedGroupSlot i j
    0 < data.doubledSpin e ∧ K ≤ (data.doubledSpin e : ℝ) + 2 ∧
      data.phaseLabel e = b.gamma * (data.doubledSpin e : ℝ) / 2 := by
  obtain ⟨k,l,hkl,hki,hkj,hli,hlj,hcross⟩ := h
  let A := refinementApex d
  have hi := refinementApex_injective d
  let e := sharedTetrahedron (A k) (A l) (hi.ne hkl)
  have he : crossing cut e.val := by
    dsimp only [e, crossing, sharedTetrahedron]
    split
    · exact hcross
    · exact Ne.symm hcross
  have hs := hK e he
  have heq := oldEdgeOmittedTriangle_eq d (A i) (A j) (A k) (A l)
    (refinementApex_ne d i).symm (refinementApex_ne d j).symm (hi.ne hij)
    (hi.ne hkl) (refinementApex_ne d k) (hi.ne hki) (hi.ne hkj)
    (refinementApex_ne d l) (hi.ne hli) (hi.ne hlj)
  rw [heq] at hs
  have hl : refinementSlotSpin b d (sortedGroupSlot i j) =
      b.internalSpin (omittedTriangle d (A i) (A j) (refinementApex_ne d i).symm
        (refinementApex_ne d j).symm (hi.ne hij)) := by
    rw [refinementSlotSpin_eq_local]
    simp only [refinementLocalRay, dif_neg hij.symm, refinementRaySpin_apex]
    rfl
  change 0 < refinementSlotSpin b d (sortedGroupSlot i j) ∧
    K ≤ (refinementSlotSpin b d (sortedGroupSlot i j) : ℝ) + 2 ∧ _
  rw [hl]
  exact ⟨hs.1,hs.2,rfl⟩

theorem sortedGroupSlot_relabel (p : Equiv.Perm (Fin 4)) (i j : Fin 4) :
    orderedDaughterSlot (daughterNodePerm p) (sortedGroupSlot i j) =
      sortedGroupSlot (p i) (p j) := by
  unfold sortedGroupSlot
  split
  · exact orderedDaughterSlot_of_succ p i j
  · rename_i h
    rw [orderedDaughterSlot_of_succ]
    by_cases hi : i = j
    · simp [hi, sortedGroupSlot]
    · have hh : p i ≠ p j := p.injective.ne hi
      rcases lt_or_gt_of_ne hh with hl | hl
      · simp [sortedGroupSlot,hl,not_lt_of_ge hl.le]
      · simp [sortedGroupSlot,hl,not_lt_of_ge hl.le]

/-- Every wired daughter has the complete unmarked Lorentz Haar
bound of its cut-exposed triangle, square, or inactive graph. -/
theorem refinementDaughter_cut_bound (γ : ℝ) {a : ℝ} (ha : 4/5 < a) (ha' : a < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (b : RefinementData) (cut : Cut) (K : ℝ), b.gamma = γ →
      1 ≤ K → crossSpinLower b cut K → ∀ d z,
      ‖coherentDaughterAmplitude lorentzChartHaar (refinementDaughter b d z)‖ ≤
        C * K ^ (-(localCutCycleSize (cutDaughterSides cut d) : ℝ)) := by
  obtain ⟨T,hT,htri⟩ := coherentDaughter_triangle_full_shell γ
  obtain ⟨Q,hQ,hsq⟩ := coherentDaughter_square_full_shell γ
  let C := refinementRadialConstant a + T.toReal + Q.toReal
  have hR := refinementRadialConstant_nonneg a
  have ht₀ : 0 ≤ T.toReal := ENNReal.toReal_nonneg
  have hq₀ : 0 ≤ Q.toReal := ENNReal.toReal_nonneg
  refine ⟨C, by dsimp [C]; linarith, ?_⟩
  intro b cut K hγ hK hl d z
  let data := refinementDaughter b d z
  have hbound (p : Equiv.Perm (Fin 4)) (D : ℝ≥0∞) (hD : D < ⊤) (r : ℝ)
      (h : (∫⁻ y, ENNReal.ofReal ‖coherentDaughterIntegrand (data.relabel p) y‖
        ∂daughterGroupVolume) ≤ D * ENNReal.ofReal (K^r)) :
      ‖coherentDaughterAmplitude lorentzChartHaar data‖ ≤ D.toReal * K^r := by
    have he := coherentDaughter_lintegral_relabel data p (S := Set.univ) MeasurableSet.univ
    simp only [Set.preimage_univ, Measure.restrict_univ] at he
    have hi := (coherentDaughterAmplitude_le_abs_lintegral data).trans (he.ge.trans h)
    have hn : 0 ≤ K^r := Real.rpow_nonneg (by linarith) _
    have hh := ENNReal.toReal_mono (ENNReal.mul_ne_top hD.ne ENNReal.ofReal_ne_top) hi
    simpa only [ENNReal.toReal_ofReal (norm_nonneg _), ENNReal.toReal_mul, ENNReal.toReal_ofReal hn]
      using hh
  rcases localCut_routes (cutDaughterSides cut d) with h | ⟨h,p,hp⟩ | ⟨h,p,hp⟩
  · rw [h]
    simp only [Nat.cast_zero, neg_zero, Real.rpow_zero, mul_one]
    exact (refinementDaughter_uniform b d z ha ha').trans (by dsimp [C]; linarith)
  · have hd (i j : Fin 3) (hij : i ≠ j) :
        let e := sortedGroupSlot i.castSucc j.castSucc
        0 < (data.relabel p).doubledSpin e ∧ K ≤ ((data.relabel p).doubledSpin e : ℝ) + 2 ∧
          (data.relabel p).phaseLabel e = γ * ((data.relabel p).doubledSpin e : ℝ) / 2 := by
      have hh := refinementDaughter_active_slot b cut K hl d z (p i.castSucc) (p j.castSucc)
        (p.injective.ne ((Fin.castSucc_injective 3).ne hij)) (hp i j hij)
      simpa only [data, DaughterData.relabel, sortedGroupSlot_relabel, hγ] using hh
    rw [h]
    push_cast
    exact (hbound p T hT (-3) (htri K hK _ hd)).trans
      (mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) (Real.rpow_nonneg (by linarith) _))
  · have hd : squareShellData γ K (data.relabel p) := by
      intro i
      have hn : i ≠ i+1 := by fin_cases i <;> decide
      have hh := refinementDaughter_active_slot b cut K hl d z (p i) (p (i+1))
        (p.injective.ne hn) (hp i)
      simpa only [squareCycleSlot, data, DaughterData.relabel, sortedGroupSlot_relabel, hγ] using hh
    rw [h]
    push_cast
    exact (hbound p Q hQ (-4) (hsq K hK _ hd)).trans
      (mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) (Real.rpow_nonneg (by linarith) _))

theorem refinementRayIntegrand_cut_bound (γ : ℝ) {a : ℝ} (ha : 4/5 < a) (ha' : a < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (b : RefinementData) (cut : Cut) (K : ℝ), b.gamma = γ →
      1 ≤ K → crossSpinLower b cut K → ∀ z,
      ‖refinementRayIntegrand b z‖ ≤ C^5 *
        K ^ (-(∑ d : OldVertex, (localCutCycleSize (cutDaughterSides cut d) : ℝ))) := by
  obtain ⟨C,hC,h⟩ := refinementDaughter_cut_bound γ ha ha'
  refine ⟨C,hC,?_⟩
  intro b cut K hγ hK hl z
  unfold refinementRayIntegrand
  rw [norm_prod]
  calc
    _ ≤ ∏ d : OldVertex, C * K^(-(localCutCycleSize (cutDaughterSides cut d) : ℝ)) :=
      Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun d _ => h b cut K hγ hK hl d z
    _ = _ := by
      rw [Finset.prod_mul_distrib, ← Real.rpow_sum_of_pos (by linarith),
        ← Finset.sum_neg_distrib]
      simp

private theorem crossingEdges_card_sum (cut : Cut) :
    (crossingEdges cut).card = ∑ i : OldVertex, ∑ j : OldVertex,
      if i < j ∧ cut i ≠ cut j then 1 else 0 := by
  unfold crossingEdges oldEdges
  rw [Finset.filter_filter, Finset.card_filter, ← Finset.univ_product_univ, Finset.sum_product]
  rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
/-- Each crossing face contributes one active wedge to each of
its three daughters. Verified without compiled decisions. -/
theorem cutDaughter_cycle_sum (cut : Cut) :
    (∑ d : OldVertex, localCutCycleSize (cutDaughterSides cut d)) =
      3 * (crossingEdges cut).card := by
  rw [crossingEdges_card_sum]
  revert cut
  decide

/-- Cut-specialized bound for the wired coherent coefficient.
No Haar or magnetic estimate remains an input to the retained term. -/
theorem coherentRefinementCoefficient_cut_bound (γ : ℝ) {a : ℝ}
    (ha : 4/5 < a) (ha' : a < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (b : RefinementData) (cut : Cut) (K L B : ℝ), b.gamma = γ →
      1 ≤ K → 1 ≤ L → crossSpinLower b cut K → (∀ t, (b.oldSpin t : ℝ) ≤ B) →
      ‖coherentRefinementCoefficient b‖ ≤ refinementDimension b *
        (C^5 * K ^ (-((3*(crossingEdges cut).card : ℕ) : ℝ)) *
          (∏ t, tetraVolumeWeight b t L B) +
          refinementRadialConstant a^5 * Real.sqrt (Real.exp (-L))) := by
  obtain ⟨C,hC,h⟩ := refinementRayIntegrand_cut_bound γ ha ha'
  refine ⟨C,hC,?_⟩
  intro b cut K L B hγ hK hL hc hB
  refine coherentRefinementCoefficient_retained_le b ha ha' hL hB (by positivity) ?_
  intro z _
  have hb := h b cut K hγ hK hc z
  rw [← Nat.cast_sum, cutDaughter_cycle_sum] at hb
  exact hb

end SpinSummability.GrowingCut
