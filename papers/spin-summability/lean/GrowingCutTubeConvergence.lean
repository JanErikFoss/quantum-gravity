import GrowingCutDyadic

/-! Pass from the summable dyadic envelopes to the max-dependent
tube domain and its finite union over the fifteen cuts. -/
namespace SpinSummability.GrowingCut

def oldLabelMax (v : SharedTetrahedron → ℕ) : ℕ := Finset.univ.sup v

def growingCutTube (cut : Cut) (U η : ℝ) : Set (SharedTetrahedron → ℕ) :=
  {v | ∀ e : SharedTetrahedron, ¬ crossing cut e.val →
    (v e : ℝ) ≤ U*(1+(oldLabelMax v : ℝ))^η}

noncomputable def coherentOldLabelMass (b : RefinementData) (v : SharedTetrahedron → ℕ) : ℝ :=
  ‖coherentRefinementCoefficient (refinementWithOldLabels b v)‖

private theorem oldLabelMax_eq_zero {v : SharedTetrahedron → ℕ} (h : oldLabelMax v = 0) :
    v = 0 := by
  funext e
  exact Nat.eq_zero_of_le_zero ((Finset.le_sup (f := v) (Finset.mem_univ e)).trans_eq h)

private theorem oldLabelMax_reaches (v : SharedTetrahedron → ℕ) :
    ∃ e, oldLabelMax v = v e := by
  have h : (Finset.univ : Finset SharedTetrahedron).Nonempty :=
    ⟨⟨(0,1),by decide⟩,Finset.mem_univ _⟩
  obtain ⟨e,_,he⟩ := Finset.exists_mem_eq_sup Finset.univ h v
  exact ⟨e,he⟩

private def positiveAdmissibleTube (b : RefinementData) (cut : Cut) (U η : ℝ) :
    Set (SharedTetrahedron → ℕ) :=
  {v | v ∈ growingCutTube cut U η ∧
    refinementSpinAdmissible (refinementWithOldLabels b v) ∧ 0 < oldLabelMax v}

private noncomputable def decodeAdmissibleShell (b : RefinementData) (cut : Cut) (U η : ℝ)
    (v : Σ m : ℕ, ↥(refinementOldShell b cut (2^m) (growingDyadicWidth U η m))) :
    SharedTetrahedron → ℕ :=
  fun e => (v.2.val e).val

private noncomputable def encodeAdmissibleTube (b : RefinementData) (cut : Cut)
    (U η : ℝ) (hU : 0 ≤ U) (hη : 0 ≤ η) (v : positiveAdmissibleTube b cut U η) :
    Σ m : ℕ, ↥(refinementOldShell b cut (2^m) (growingDyadicWidth U η m)) := by
  classical
  let n := v.val
  let m := Nat.log 2 (oldLabelMax n)
  have hmax : 2^m ≤ oldLabelMax n := Nat.pow_log_le_self 2 (Nat.ne_of_gt v.property.2.2)
  have hlt : oldLabelMax n < 2*2^m := by
    have hh := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (oldLabelMax n)
    simpa only [← show Nat.log 2 (oldLabelMax n) = m from rfl, pow_succ, mul_comm] using hh
  let x (e : SharedTetrahedron) : Fin (2*2^m) := ⟨n e,(Finset.le_sup (Finset.mem_univ e)).trans_lt hlt⟩
  have hx : (fun e => (x e).val) = n := rfl
  refine ⟨m,x,?_⟩
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _, ?_, ?_, ?_⟩
  · obtain ⟨e,he⟩ := oldLabelMax_reaches n
    exact ⟨e,hmax.trans_eq he⟩
  · intro e he
    rw [hx, refinementWithOldLabels_spin]
    have ht := v.property.1 e he
    unfold growingDyadicWidth
    refine Nat.le_floor (ht.trans ?_)
    apply mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) _ hη) hU
    change (1:ℝ) + (oldLabelMax n : ℝ) ≤ 1 + 2*(((2:ℕ)^m : ℕ):ℝ)
    have hltR : (oldLabelMax n : ℝ) ≤ (((2:ℕ)*2^m : ℕ):ℝ) := by exact_mod_cast hlt.le
    rw [Nat.cast_mul, Nat.cast_ofNat] at hltR
    linarith only [hltR]
  · rw [hx]
    exact v.property.2.1

private theorem decode_encode_tube (b : RefinementData) (cut : Cut) (U η : ℝ)
    (hU : 0 ≤ U) (hη : 0 ≤ η) (v : positiveAdmissibleTube b cut U η) :
    decodeAdmissibleShell b cut U η (encodeAdmissibleTube b cut U η hU hη v) = v.val := rfl

set_option maxHeartbeats 600000 in
/-- Absolute summability of the coherent coefficients in the
actual max-dependent tube, including the zero-spin assignment. -/
theorem coherentRefinement_growingTube_summable (b : RefinementData) (cut : Cut)
    (U η : ℝ) (hU : 0 ≤ U) (hη : 0 ≤ η)
    (hs : ((crossingEdges cut).card = 4 ∧ η < 1/24) ∨
      ((crossingEdges cut).card = 6 ∧ η < 2/19)) :
    Summable ((growingCutTube cut U η).indicator (coherentOldLabelMass b)) := by
  classical
  let B := Finset.univ.sup b.oldSpin
  have hB (t : SharedTetrahedron) : b.oldSpin t ≤ B := Finset.le_sup (Finset.mem_univ t)
  let F := coherentOldLabelMass b ∘ decodeAdmissibleShell b cut U η
  have hF : Summable F := by
    refine (summable_sigma_of_nonneg (fun x => norm_nonneg _)).2 ⟨fun _ => Summable.of_finite, ?_⟩
    have hfin := summable_growingDyadic_shells b cut B hB U η hU hη hs
    refine hfin.congr fun m => ?_
    rw [tsum_fintype]
    exact (Finset.sum_coe_sort (refinementOldShell b cut (2^m) (growingDyadicWidth U η m))
      (fun v => ‖coherentRefinementCoefficient (refinementWithOldLabels b (fun e => (v e).val))‖)).symm
  let e := encodeAdmissibleTube b cut U η hU hη
  have he : Function.Injective e := by
    intro x y h
    apply Subtype.ext
    simpa only [e, decode_encode_tube] using congrArg (decodeAdmissibleShell b cut U η) h
  have hpos : Summable ((positiveAdmissibleTube b cut U η).indicator (coherentOldLabelMass b)) := by
    apply summable_subtype_iff_indicator.mp
    refine (hF.comp_injective he).congr fun v => ?_
    change coherentOldLabelMass b
      (decodeAdmissibleShell b cut U η (encodeAdmissibleTube b cut U η hU hη v)) =
        coherentOldLabelMass b v.val
    rw [decode_encode_tube]
  let zeroPoint : Set (SharedTetrahedron → ℕ) := {0}
  have hz : Summable (zeroPoint.indicator (coherentOldLabelMass b)) := by
    apply summable_of_finite_support
    apply (Set.finite_singleton (0 : SharedTetrahedron → ℕ)).subset
    intro v hv
    by_contra hh
    exact hv (Set.indicator_of_notMem hh _)
  apply (hpos.add hz).of_nonneg_of_le
  · intro v
    exact Set.indicator_nonneg (fun _ _ => norm_nonneg _) _
  · intro v
    change _ ≤ (positiveAdmissibleTube b cut U η).indicator (coherentOldLabelMass b) v +
      zeroPoint.indicator (coherentOldLabelMass b) v
    by_cases hv : v ∈ growingCutTube cut U η
    · rw [Set.indicator_of_mem hv]
      by_cases hm : 0 < oldLabelMax v
      · by_cases ha : refinementSpinAdmissible (refinementWithOldLabels b v)
        · rw [Set.indicator_of_mem (show v ∈ positiveAdmissibleTube b cut U η from ⟨hv,ha,hm⟩)]
          exact le_add_of_nonneg_right (Set.indicator_nonneg (fun _ _ => norm_nonneg _) _)
        · change ‖coherentRefinementCoefficient (refinementWithOldLabels b v)‖ ≤ _
          rw [coherentRefinementCoefficient_eq_zero_of_not_admissible _ ha, norm_zero]
          exact add_nonneg (Set.indicator_nonneg (fun _ _ => norm_nonneg _) _)
            (Set.indicator_nonneg (fun _ _ => norm_nonneg _) _)
      · have he := oldLabelMax_eq_zero (Nat.eq_zero_of_not_pos hm)
        rw [Set.indicator_of_mem (show v ∈ zeroPoint from he)]
        exact le_add_of_nonneg_left (Set.indicator_nonneg (fun _ _ => norm_nonneg _) _)
    · rw [Set.indicator_of_notMem hv]
      exact add_nonneg (Set.indicator_nonneg (fun _ _ => norm_nonneg _) _)
        (Set.indicator_nonneg (fun _ _ => norm_nonneg _) _)

/-- Each cut may have its own width constant and exponent. The
union can overlap and does not require disjoint tube sectors. -/
theorem coherentRefinement_allGrowingTubes_summable (b : RefinementData) (U η : Cut → ℝ)
    (hU : ∀ c ∈ cutRepresentatives, 0 ≤ U c)
    (hη : ∀ c ∈ cutRepresentatives, 0 ≤ η c)
    (hwidth : ∀ c ∈ cutRepresentatives,
      ((crossingEdges c).card = 4 → η c < 1/24) ∧
      ((crossingEdges c).card = 6 → η c < 2/19)) :
    Summable (({v | ∃ c ∈ cutRepresentatives, v ∈ growingCutTube c (U c) (η c)} :
      Set (SharedTetrahedron → ℕ)).indicator (coherentOldLabelMass b)) := by
  classical
  let F (c : Cut) := (growingCutTube c (U c) (η c)).indicator (coherentOldLabelMass b)
  have hF (c : Cut) (hc : c ∈ cutRepresentatives) : Summable (F c) := by
    apply coherentRefinement_growingTube_summable b c (U c) (η c) (hU c hc) (hη c hc)
    rcases cut_representatives_kernel.2.2.2 c hc with h | h
    · exact Or.inl ⟨h,(hwidth c hc).1 h⟩
    · exact Or.inr ⟨h,(hwidth c hc).2 h⟩
  have hsum (S : Finset Cut) (hS : S ⊆ cutRepresentatives) : Summable (fun v => ∑ c ∈ S, F c v) := by
    induction S using Finset.induction_on with
    | empty => simpa only [Finset.sum_empty] using (summable_zero : Summable (fun _ : SharedTetrahedron → ℕ => (0:ℝ)))
    | @insert c S hc ih =>
      have hsub : S ⊆ cutRepresentatives := (Finset.subset_insert _ _).trans hS
      simpa only [Finset.sum_insert hc] using (hF c (hS (Finset.mem_insert_self _ _))).add (ih hsub)
  have H := hsum cutRepresentatives (Finset.Subset.refl _)
  apply H.of_nonneg_of_le
  · intro v
    exact Set.indicator_nonneg (fun _ _ => norm_nonneg _) _
  · intro v
    by_cases h : ∃ c ∈ cutRepresentatives, v ∈ growingCutTube c (U c) (η c)
    · obtain ⟨c,hc,hv⟩ := h
      rw [Set.indicator_of_mem (show v ∈ {v | ∃ c ∈ cutRepresentatives,
        v ∈ growingCutTube c (U c) (η c)} from ⟨c,hc,hv⟩)]
      have he : F c v = coherentOldLabelMass b v := Set.indicator_of_mem hv _
      rw [← he]
      have hnon (d : Cut) : 0 ≤ F d v := by
        unfold F
        exact Set.indicator_nonneg (fun _ _ => norm_nonneg _) _
      exact Finset.single_le_sum (fun d _ => hnon d) hc
    · have hn : v ∉ {v | ∃ c ∈ cutRepresentatives, v ∈ growingCutTube c (U c) (η c)} := h
      rw [Set.indicator_of_notMem hn]
      apply Finset.sum_nonneg
      intro c _
      apply Set.indicator_nonneg
      intro _ _
      exact norm_nonneg _

end SpinSummability.GrowingCut
