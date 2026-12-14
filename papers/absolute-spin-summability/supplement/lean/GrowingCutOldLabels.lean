import GrowingCutFaceVolume
import GrowingCutAdmissibility

/-! Express the necessary physical support inequalities in the
old-edge coordinates used by the cut shells. -/
namespace SpinSummability.GrowingCut

def oldPairSpin (b : RefinementData) (i j : OldVertex) : ℕ :=
  if h : i ≠ j then b.internalSpin (oldEdgeOmittedTriangle (sharedTetrahedron i j h)) else 0

@[simp] theorem oldPairSpin_diag (b : RefinementData) (i : OldVertex) :
    oldPairSpin b i i = 0 := by simp [oldPairSpin]

theorem oldPairSpin_comm (b : RefinementData) (i j : OldVertex) :
    oldPairSpin b i j = oldPairSpin b j i := by
  by_cases h : i = j
  · subst j
    rfl
  · simp only [oldPairSpin, dif_pos h, dif_pos (Ne.symm h)]
    rw [sharedTetrahedron_swap]

theorem oldPairSpin_edge (b : RefinementData) (e : SharedTetrahedron) :
    oldPairSpin b e.val.1 e.val.2 = b.internalSpin (oldEdgeOmittedTriangle e) := by
  have h := e.property
  simp only [oldPairSpin, dif_pos (ne_of_lt h), sharedTetrahedron, dif_pos h]

private theorem canonicalAddress_surj_fiber (t : SharedTetrahedron) (x : SharedRayAddress)
    (hx : x.val.1 = t) : ∃ j, canonicalAddress t j = x := by
  obtain ⟨⟨u,j⟩,h⟩ := canonicalAddress_bijective.surjective x
  change canonicalAddress u j = x at h
  have ht : u = t := (canonicalAddress_tetrahedron u j).symm.trans
    ((congrArg (fun y : SharedRayAddress => y.val.1) h).trans hx)
  exact ⟨j, ht ▸ h⟩

private theorem rowSpin_polygon (b : RefinementData) (hb : refinementSpinAdmissible b)
    (t : SharedTetrahedron) (A : Fin 4 → SharedRayAddress)
    (hA : ∀ i, (A i).val.1 = t) (hinj : Function.Injective A) (j : Fin 4) :
    2 * refinementRaySpin b (A j) ≤ ∑ i, refinementRaySpin b (A i) := by
  classical
  let p (i : Fin 4) := (canonicalAddress_surj_fiber t (A i) (hA i)).choose
  have hp (i : Fin 4) : canonicalAddress t (p i) = A i :=
    (canonicalAddress_surj_fiber t (A i) (hA i)).choose_spec
  have hi : Function.Injective p := by
    intro i k hik
    exact hinj ((hp i).symm.trans (hik ▸ hp k))
  have he := Fintype.sum_equiv (Equiv.ofBijective p ⟨hi,Finite.surjective_of_injective hi⟩)
    (fun i => refinementRaySpin b (A i)) (fun i => refinementRaySpin b (canonicalAddress t i))
    (fun i => congrArg (refinementRaySpin b) (hp i).symm)
  rw [he, ← hp j, ← Finset.sum_erase_add _ _ (Finset.mem_univ (p j))]
  have h := hb t (p j)
  omega

theorem refinementSpinAdmissible_triangle (b : RefinementData) (hb : refinementSpinAdmissible b)
    (B : ℕ) (hB : ∀ t, b.oldSpin t ≤ B) (i j k : OldVertex) :
    oldPairSpin b i j ≤ oldPairSpin b i k + oldPairSpin b k j + B := by
  by_cases hij : i = j
  · subst j
    simp
  by_cases hik : i = k
  · subst k
    simp
  by_cases hkj : k = j
  · subst k
    simp
  let T : Finset OldVertex := {i,j,k}
  have hc : T.card = 3 := (omittedTriangle i j k hij hik (Ne.symm hkj)).property
  have hc' : Tᶜ.card = 2 := by rw [Finset.card_compl, hc]; rfl
  obtain ⟨u,v,huv,hpair⟩ := Finset.card_eq_two.mp hc'
  have hu : u ∉ T := Finset.mem_compl.mp (by rw [hpair]; simp)
  have hv : v ∉ T := Finset.mem_compl.mp (by rw [hpair]; simp)
  have hue (x : OldVertex) (hx : x ∈ T) : x ≠ u := fun h => hu (h ▸ hx)
  have hve (x : OldVertex) (hx : x ∈ T) : x ≠ v := fun h => hv (h ▸ hx)
  have hi : i ∈ T := by simp [T]
  have hj : j ∈ T := by simp [T]
  have hk : k ∈ T := by simp [T]
  let t := sharedTetrahedron u v huv
  let P (x : OldVertex) (hx : x ∈ T) := sharedApexRay u v x huv (hue x hx) (hve x hx)
  let A : Fin 4 → SharedRayAddress := ![P k hk, P j hj, P i hi, sharedOldRay t]
  have hA₁ (x : Fin 4) : (A x).val.1 = t := by fin_cases x <;> rfl
  have hA₂ : Function.Injective A := by
    intro x y hxy
    have ho := congrArg (fun z : SharedRayAddress => z.val.2) hxy
    fin_cases x <;> fin_cases y <;> dsimp [A,P,sharedApexRay,sharedOldRay] at ho <;>
      simp_all
  have he₀ : refinementRaySpin b (A 0) = oldPairSpin b i j := by
    change refinementRaySpin b (P k hk) = _
    rw [show P k hk = sharedApexRay u v k huv (hue k hk) (hve k hk) from rfl,
      refinementRaySpin_apex, oldPairSpin, dif_pos hij,
      oldEdgeOmittedTriangle_eq u v k i j huv (hue k hk).symm (hve k hk).symm hij
        (hue i hi) (hve i hi) hik (hue j hj) (hve j hj) (Ne.symm hkj)]
  have he₁ : refinementRaySpin b (A 1) = oldPairSpin b i k := by
    change refinementRaySpin b (P j hj) = _
    rw [show P j hj = sharedApexRay u v j huv (hue j hj) (hve j hj) from rfl,
      refinementRaySpin_apex, oldPairSpin, dif_pos hik,
      oldEdgeOmittedTriangle_eq u v j i k huv (hue j hj).symm (hve j hj).symm hik
        (hue i hi) (hve i hi) hij (hue k hk) (hve k hk) hkj]
  have he₂ : refinementRaySpin b (A 2) = oldPairSpin b k j := by
    change refinementRaySpin b (P i hi) = _
    rw [show P i hi = sharedApexRay u v i huv (hue i hi) (hve i hi) from rfl,
      refinementRaySpin_apex, oldPairSpin, dif_pos hkj,
      oldEdgeOmittedTriangle_eq u v i k j huv (hue i hi).symm (hve i hi).symm hkj
        (hue k hk) (hve k hk) (Ne.symm hik) (hue j hj) (hve j hj) (Ne.symm hij)]
  have he₃ : refinementRaySpin b (A 3) = b.oldSpin t := rfl
  have h := rowSpin_polygon b hb t A hA₁ hA₂ 0
  rw [Fin.sum_univ_four, he₀, he₁, he₂, he₃] at h
  have hBound := hB t
  omega

def withinCutSpinBound (b : RefinementData) (cut : Cut) (w : ℕ) : Prop :=
  ∀ e : SharedTetrahedron, ¬ crossing cut e.val →
    b.internalSpin (oldEdgeOmittedTriangle e) ≤ w

theorem withinCutSpinBound_pair (b : RefinementData) (cut : Cut) (w : ℕ)
    (h : withinCutSpinBound b cut w) (i j : OldVertex) (hij : cut i = cut j) :
    oldPairSpin b i j ≤ w := by
  by_cases he : i = j
  · subst j
    simp
  · have hh : ¬ crossing cut (sharedTetrahedron i j he).val := by
      unfold sharedTetrahedron
      split <;> simp_all [crossing]
    rw [oldPairSpin, dif_pos he]
    exact h _ hh

private def cutFirst (cut : Cut) (e : SharedTetrahedron) : OldVertex :=
  if cut e.val.1 then e.val.2 else e.val.1

private def cutSecond (cut : Cut) (e : SharedTetrahedron) : OldVertex :=
  if cut e.val.1 then e.val.1 else e.val.2

private theorem cutFirst_side (cut : Cut) (e : SharedTetrahedron) (h : crossing cut e.val) :
    cut (cutFirst cut e) = false := by
  unfold cutFirst crossing at *
  cases ha : cut e.val.1 <;> cases hb : cut e.val.2 <;> simp_all

private theorem cutSecond_side (cut : Cut) (e : SharedTetrahedron) (h : crossing cut e.val) :
    cut (cutSecond cut e) = true := by
  unfold cutSecond crossing at *
  cases ha : cut e.val.1 <;> cases hb : cut e.val.2 <;> simp_all

private theorem cutEdge_spin (b : RefinementData) (cut : Cut) (e : SharedTetrahedron) :
    oldPairSpin b (cutFirst cut e) (cutSecond cut e) =
      b.internalSpin (oldEdgeOmittedTriangle e) := by
  unfold cutFirst cutSecond
  by_cases h : cut e.val.1
  · simpa only [if_pos h, oldPairSpin_comm b e.val.2 e.val.1] using oldPairSpin_edge b e
  · simpa only [if_neg h] using oldPairSpin_edge b e

/-- Replacing either endpoint within its class costs at most w+B. -/
theorem crossingSpin_le_add_width (b : RefinementData) (cut : Cut) (B w : ℕ)
    (hb : refinementSpinAdmissible b) (hB : ∀ t, b.oldSpin t ≤ B)
    (hw : withinCutSpinBound b cut w) (e f : SharedTetrahedron)
    (he : crossing cut e.val) (hf : crossing cut f.val) :
    b.internalSpin (oldEdgeOmittedTriangle e) ≤
      b.internalSpin (oldEdgeOmittedTriangle f) + 2*(w+B) := by
  let i := cutFirst cut e
  let j := cutSecond cut e
  let u := cutFirst cut f
  let v := cutSecond cut f
  have h₁ : cut i = cut u := (cutFirst_side cut e he).trans (cutFirst_side cut f hf).symm
  have h₂ : cut v = cut j := (cutSecond_side cut f hf).trans (cutSecond_side cut e he).symm
  have h₃ := withinCutSpinBound_pair b cut w hw i u h₁
  have h₄ := withinCutSpinBound_pair b cut w hw v j h₂
  have ht₁ := refinementSpinAdmissible_triangle b hb B hB i j u
  have ht₂ := refinementSpinAdmissible_triangle b hb B hB u j v
  rw [← cutEdge_spin b cut e, ← cutEdge_spin b cut f]
  change oldPairSpin b i j ≤ oldPairSpin b u v + _
  omega

/-- Beyond the boundary and tube width, a maximum spin must
occur on a crossing face and forces all crossing spins large. -/
theorem crossingSpin_lower_of_max (b : RefinementData) (cut : Cut) (B w K : ℕ)
    (hb : refinementSpinAdmissible b) (hB : ∀ t, b.oldSpin t ≤ B)
    (hw : withinCutSpinBound b cut w) (hK : w < K)
    (hmax : ∃ e : SharedTetrahedron, K ≤ b.internalSpin (oldEdgeOmittedTriangle e))
    (f : SharedTetrahedron) (hf : crossing cut f.val) :
    K ≤ b.internalSpin (oldEdgeOmittedTriangle f) + 2*(w+B) := by
  obtain ⟨e,he⟩ := hmax
  have hx : crossing cut e.val := by
    by_contra hn
    exact (not_lt_of_ge (he.trans (hw e hn))) hK
  exact he.trans (crossingSpin_le_add_width b cut B w hb hB hw e f hx hf)

/-- Use the ten old pairs rather than the complementary triples
to vary the internal labels with all boundary data held fixed. -/
noncomputable def refinementWithOldLabels (b : RefinementData) (v : SharedTetrahedron → ℕ) :
    RefinementData :=
  { b with internalSpin := v ∘ (Equiv.ofBijective _ oldEdgeOmittedTriangle_bijective).symm }

@[simp] theorem refinementWithOldLabels_spin (b : RefinementData) (v : SharedTetrahedron → ℕ)
    (e : SharedTetrahedron) :
    (refinementWithOldLabels b v).internalSpin (oldEdgeOmittedTriangle e) = v e := by
  change v ((Equiv.ofBijective _ oldEdgeOmittedTriangle_bijective).symm
    ((Equiv.ofBijective _ oldEdgeOmittedTriangle_bijective) e)) = _
  rw [Equiv.symm_apply_apply]

/-- One reference label can vary across the full shell. The other
nine labels are recorded by offsets or by their within-class values. -/
theorem oldLabelAssignment_card_le (cut : Cut) (ref : SharedTetrahedron)
    (K w B : ℕ) (A : Finset (SharedTetrahedron → Fin (2*K)))
    (hwidth : ∀ f ∈ A, ∀ i, ¬ crossing cut i.val → (f i).val ≤ w)
    (hcross : ∀ f ∈ A, ∀ i, crossing cut i.val →
      (f i).val ≤ (f ref).val + 2*(w+B) ∧ (f ref).val ≤ (f i).val + 2*(w+B)) :
    A.card ≤ (2*K) * (4*(w+B)+1)^9 := by
  classical
  let I := { i : SharedTetrahedron // i ≠ ref }
  have hI : Fintype.card I = 9 := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, sharedTetrahedron_card]
  let E (v : ↥A) (i : I) : ℕ :=
    if crossing cut i.val.val then (v.val i.val).val + 2*(w+B) - (v.val ref).val
    else (v.val i.val).val
  have hE (v : ↥A) (i : I) : E v i < 4*(w+B)+1 := by
    unfold E
    split
    · rename_i h
      have ht := (hcross v.val v.property i.val h).1
      omega
    · rename_i h
      have ht := hwidth v.val v.property i.val h
      omega
  let F (v : ↥A) : Fin (2*K) × (I → Fin (4*(w+B)+1)) :=
    (v.val ref, fun i => ⟨E v i, hE v i⟩)
  have hinj : Function.Injective F := by
    intro f g h
    have href : f.val ref = g.val ref := congrArg Prod.fst h
    have hh : (f.val ref).val = (g.val ref).val := congrArg Fin.val href
    apply Subtype.ext
    funext i
    by_cases hi : i = ref
    · simpa only [hi] using href
    · let j : I := ⟨i,hi⟩
      have hz : E f j = E g j := congrArg (fun w => (w.2 j).val) h
      apply Fin.ext
      by_cases hc : crossing cut i.val
      · have hz' : (f.val i).val + 2*(w+B) - (f.val ref).val =
            (g.val i).val + 2*(w+B) - (g.val ref).val := by simpa only [E,j,if_pos hc] using hz
        have h₁ := (hcross f.val f.property i hc).2
        have h₂ := (hcross g.val g.property i hc).2
        omega
      · simpa only [E,j,if_neg hc] using hz
  simpa only [Fintype.card_coe, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, hI]
    using Fintype.card_le_of_injective F hinj

noncomputable def refinementOldShell (b : RefinementData) (cut : Cut) (K w : ℕ) :
    Finset (SharedTetrahedron → Fin (2*K)) := by
  classical
  exact Finset.univ.filter fun v =>
    (∃ e : SharedTetrahedron, K ≤ (v e).val) ∧
    withinCutSpinBound (refinementWithOldLabels b (fun e => (v e).val)) cut w ∧
    refinementSpinAdmissible (refinementWithOldLabels b (fun e => (v e).val))

/-- The admissible part of a dyadic shell has one free reference
label and nine intervals of width controlled by w+B. -/
theorem refinementOldShell_card_le (b : RefinementData) (cut : Cut) (K w B : ℕ)
    (hB : ∀ t, b.oldSpin t ≤ B) (hK : w < K) :
    (refinementOldShell b cut K w).card ≤ (2*K)*(4*(w+B)+1)^9 := by
  classical
  let A := refinementOldShell b cut K w
  by_cases he : A.Nonempty
  · obtain ⟨v,hv⟩ := he
    have hvp := (Finset.mem_filter.mp hv).2
    obtain ⟨ref,href⟩ := hvp.1
    have href' : crossing cut ref.val := by
      by_contra hn
      have hh := hvp.2.1 ref hn
      rw [refinementWithOldLabels_spin] at hh
      exact (not_lt_of_ge (href.trans hh)) hK
    apply oldLabelAssignment_card_le cut ref K w B A
    · intro x hx i hi
      have hp := (Finset.mem_filter.mp hx).2
      simpa only [refinementWithOldLabels_spin] using hp.2.1 i hi
    · intro x hx i hi
      have hp := (Finset.mem_filter.mp hx).2
      let b' := refinementWithOldLabels b (fun e => (x e).val)
      have hB' : ∀ t, b'.oldSpin t ≤ B := hB
      constructor
      · simpa only [b',refinementWithOldLabels_spin] using
          crossingSpin_le_add_width b' cut B w hp.2.2 hB' hp.2.1 i ref hi href'
      · simpa only [b',refinementWithOldLabels_spin] using
          crossingSpin_le_add_width b' cut B w hp.2.2 hB' hp.2.1 ref i href' hi
  · change A.card ≤ _
    rw [Finset.not_nonempty_iff_eq_empty.mp he, Finset.card_empty]
    exact Nat.zero_le _

theorem refinementOldShell_crossSpinLower (b : RefinementData) (cut : Cut) (K w B : ℕ)
    (hB : ∀ t, b.oldSpin t ≤ B) (hK : w < K) (hwidth : 4*(w+B) ≤ K)
    (hK₂ : 2 ≤ K) (v : SharedTetrahedron → Fin (2*K))
    (hv : v ∈ refinementOldShell b cut K w) :
    crossSpinLower (refinementWithOldLabels b (fun e => (v e).val)) cut ((K : ℝ)/2) := by
  classical
  let d := refinementWithOldLabels b (fun e => (v e).val)
  have hp := (Finset.mem_filter.mp hv).2
  have hmax : ∃ e, K ≤ d.internalSpin (oldEdgeOmittedTriangle e) := by simpa [d] using hp.1
  intro e he
  have hr := crossingSpin_lower_of_max d cut B w K hp.2.2 hB hp.2.1 hK hmax e he
  let N := d.internalSpin (oldEdgeOmittedTriangle e)
  have hn : K ≤ 2*N := by change K ≤ N + 2*(w+B) at hr; omega
  have hpN : 0 < N := by omega
  have hnR : (K : ℝ) ≤ 2*(N : ℝ) := by exact_mod_cast hn
  exact ⟨hpN,by change (K:ℝ)/2 ≤ (N:ℝ)+2; linarith⟩

theorem crossingLabel_count (cut : Cut) :
    (Finset.univ.filter (fun e : SharedTetrahedron => crossing cut e.val)).card =
      (crossingEdges cut).card := by
  refine Finset.card_bij (fun e _ => e.val) ?_ ?_ ?_
  · intro e he
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.property⟩, (Finset.mem_filter.mp he).2⟩
  · intro e he f hf h
    exact Subtype.ext h
  · intro e he
    have hp := Finset.mem_filter.mp he
    refine ⟨⟨e,(Finset.mem_filter.mp hp.1).2⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp.2⟩,rfl⟩

/-- A product of dimension powers separates into the crossing
and within-cluster scales on every admissible shell. -/
theorem refinementOldShell_facePower_le (b : RefinementData) (cut : Cut) (K w : ℕ)
    (v : SharedTetrahedron → Fin (2*K)) (hv : v ∈ refinementOldShell b cut K w)
    {r : ℝ} (hr : 0 ≤ r) :
    (∏ f : OmittedTriangle, (1 + ((refinementWithOldLabels b (fun e => (v e).val)).internalSpin f : ℝ))^r)
      ≤ ((2*(K : ℝ))^r) ^ (crossingEdges cut).card *
        (((w : ℝ)+1)^r) ^ (10-(crossingEdges cut).card) := by
  classical
  let d := refinementWithOldLabels b (fun e => (v e).val)
  have hp := (Finset.mem_filter.mp hv).2
  let F (e : SharedTetrahedron) : ℝ := (1 + ((v e).val : ℝ))^r
  have hprod : (∏ f : OmittedTriangle, (1 + (d.internalSpin f : ℝ))^r) = ∏ e, F e := by
    refine (Fintype.prod_bijective _ oldEdgeOmittedTriangle_bijective F _ (fun e => ?_)).symm
    simp [F,d]
  rw [hprod, ← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun e : SharedTetrahedron =>
    crossing cut e.val)]
  have hC : (Finset.univ.filter (fun e : SharedTetrahedron => ¬ crossing cut e.val)).card =
      10-(crossingEdges cut).card := by
    rw [Finset.filter_not, Finset.card_sdiff_of_subset (Finset.filter_subset _ _),
      Finset.card_univ, sharedTetrahedron_card, crossingLabel_count]
  apply mul_le_mul
  · rw [← crossingLabel_count cut, ← Finset.prod_const]
    apply Finset.prod_le_prod (fun e _ => Real.rpow_nonneg (by positivity) _)
    intro e _
    apply Real.rpow_le_rpow (by positivity) _ hr
    have he : 1 + (v e).val ≤ 2*K := by have hh := (v e).isLt; omega
    exact_mod_cast he
  · rw [← hC, ← Finset.prod_const]
    apply Finset.prod_le_prod (fun e _ => Real.rpow_nonneg (by positivity) _)
    intro e he
    apply Real.rpow_le_rpow (by positivity) _ hr
    have hc := hp.2.1 e (Finset.mem_filter.mp he).2
    have he' : (v e).val ≤ w := by simpa only [refinementWithOldLabels_spin] using hc
    have hh : 1 + (v e).val ≤ w+1 := by omega
    exact_mod_cast hh
  · exact Finset.prod_nonneg (fun e _ => Real.rpow_nonneg (by positivity) _)
  · positivity

/-- The finite shell majorant, before the dyadic substitutions
for the tube width and discarded-ray logarithmic parameter. -/
theorem refinementOldShell_sum_le (b : RefinementData) {a : ℝ}
    (ha : 4/5 < a) (ha' : a < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (cut : Cut) (K w B : ℕ) (L : ℝ),
      (∀ t, b.oldSpin t ≤ B) → w < K → 4*(w+B) ≤ K → 2 ≤ K → 1 ≤ L →
    let A := ∏ t : SharedTetrahedron, (b.oldSpin t + 1 : ℝ)
    let s := (crossingEdges cut).card
    let P (r : ℝ) := ((2*(K : ℝ))^r)^s * (((w : ℝ)+1)^r)^(10-s)
    let W := ((800*(2*(B : ℝ)^2+12)^2)*L^2)^10
    (∑ v ∈ refinementOldShell b cut K w,
      ‖coherentRefinementCoefficient (refinementWithOldLabels b (fun e => (v e).val))‖) ≤
      ((2*K)*(4*(w+B)+1)^9 : ℕ) *
        (C^5*((K : ℝ)/2)^(-((3*s : ℕ) : ℝ)) * (A*W*P (5/2)) +
          (A*P 4) * (refinementRadialConstant a^5 * Real.sqrt (Real.exp (-L)))) := by
  classical
  obtain ⟨C,hC,h⟩ := coherentRefinementCoefficient_cut_face_bound b.gamma ha ha'
  refine ⟨C,hC,?_⟩
  intro cut K w B L hB hK hwidth hK₂ hL A s P W
  let M := C^5*((K : ℝ)/2)^(-((3*s : ℕ) : ℝ)) * (A*W*P (5/2)) +
          (A*P 4) * (refinementRadialConstant a^5 * Real.sqrt (Real.exp (-L)))
  have hM : 0 ≤ M := by
    have hrad := refinementRadialConstant_nonneg a
    dsimp [M,A,P,W]
    positivity
  have hterm (v : SharedTetrahedron → Fin (2*K)) (hv : v ∈ refinementOldShell b cut K w) :
      ‖coherentRefinementCoefficient (refinementWithOldLabels b (fun e => (v e).val))‖ ≤ M := by
    let d := refinementWithOldLabels b (fun e => (v e).val)
    have h₁ : 1 ≤ (K : ℝ)/2 := by
      have hh : (2:ℝ) ≤ K := by exact_mod_cast hK₂
      linarith
    have hcross := refinementOldShell_crossSpinLower b cut K w B hB hK hwidth hK₂ v hv
    have hB' (t : SharedTetrahedron) : (d.oldSpin t : ℝ) ≤ B := by
      change (b.oldSpin t : ℝ) ≤ B
      exact_mod_cast hB t
    refine (h d cut ((K : ℝ)/2) L B rfl h₁ hL hcross hB').trans ?_
    change C^5 * ((K : ℝ)/2)^(-((3*s : ℕ) : ℝ)) *
      (A*W*(∏ f : OmittedTriangle, (1+(d.internalSpin f : ℝ))^(5/2 : ℝ))) +
      refinementDimension d * (refinementRadialConstant a^5 * Real.sqrt (Real.exp (-L))) ≤ M
    unfold M
    apply add_le_add
    · apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply mul_le_mul_of_nonneg_left _ (by dsimp [A,W]; positivity)
      exact refinementOldShell_facePower_le b cut K w v hv (by norm_num)
    · apply mul_le_mul_of_nonneg_right _ (by have hrad := refinementRadialConstant_nonneg a; positivity)
      rw [refinementDimension_eq]
      change A * (∏ f : OmittedTriangle, ((d.internalSpin f : ℝ)+1)^4) ≤ A * P 4
      apply mul_le_mul_of_nonneg_left _ (by dsimp [A]; positivity)
      calc
        _ = ∏ f : OmittedTriangle, (1+(d.internalSpin f : ℝ))^(4:ℝ) := by
          apply Finset.prod_congr rfl
          intro f _
          rw [add_comm (1:ℝ), show (4:ℝ) = (4:ℕ) from rfl, Real.rpow_natCast]
        _ ≤ _ := refinementOldShell_facePower_le b cut K w v hv (r := 4) (by norm_num)
  calc
    _ ≤ ∑ _v ∈ refinementOldShell b cut K w, M := Finset.sum_le_sum hterm
    _ = ((refinementOldShell b cut K w).card : ℝ)*M := by simp [nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast refinementOldShell_card_le b cut K w B hB hK) hM

set_option maxRecDepth 8192 in
theorem cut_representatives_kernel :
    cutRepresentatives.card = 15 ∧
    (cutRepresentatives.filter fun cut => (crossingEdges cut).card = 4).card = 5 ∧
    (cutRepresentatives.filter fun cut => (crossingEdges cut).card = 6).card = 10 ∧
    (∀ cut ∈ cutRepresentatives, (crossingEdges cut).card = 4 ∨ (crossingEdges cut).card = 6) := by
  decide

end SpinSummability.GrowingCut
