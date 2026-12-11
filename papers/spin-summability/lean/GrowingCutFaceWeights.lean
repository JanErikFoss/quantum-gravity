import GrowingCutGluing

/-! Normalized wedge coefficients carry one explicit dimension at a face
and one for each occurrence of that face in a shared coherent resolution. -/
namespace SpinSummability.GrowingCut

abbrev RefinementFace := SharedTetrahedron ⊕ OmittedTriangle

def refinementRayFace (t : SharedRayAddress) : RefinementFace :=
  match h : t.val.2 with
  | none => .inl t.val.1
  | some r =>
      have hr := t.property r (by simp [h])
      .inr (omittedTriangle t.val.1.val.1 t.val.1.val.2 r
        (ne_of_lt t.val.1.property) hr.1.symm hr.2.symm)

def refinementFaceSpin (b : RefinementData) : RefinementFace → ℕ :=
  Sum.elim b.oldSpin b.internalSpin

theorem refinementRaySpin_eq_face (b : RefinementData) (t : SharedRayAddress) :
    refinementRaySpin b t = refinementFaceSpin b (refinementRayFace t) := by
  obtain ⟨⟨v, _ | r⟩, h⟩ := t <;> rfl

def refinementFaceMultiplicity : RefinementFace → ℕ :=
  Sum.elim (fun _ => 1) (fun _ => 3)

private theorem sharedPair_injective : Function.Injective (fun t : SharedTetrahedron =>
    ({t.val.1,t.val.2} : Finset OldVertex)) := by
  intro ⟨⟨a,b⟩, hab⟩ ⟨⟨c,d⟩, hcd⟩ he
  change ({a,b} : Finset OldVertex) = {c,d} at he
  have ha : a = c ∨ a = d := by
    have : a ∈ ({c,d} : Finset OldVertex) := by rw [← he]; simp
    simpa using this
  have hb : b = c ∨ b = d := by
    have : b ∈ ({c,d} : Finset OldVertex) := by rw [← he]; simp
    simpa using this
  change a < b at hab
  change c < d at hcd
  apply Subtype.ext
  change (a,b) = (c,d)
  rcases ha with ha | ha <;> rcases hb with hb | hb
  · exact False.elim ((ne_of_lt hab) (ha.trans hb.symm))
  · exact Prod.ext ha hb
  · exact False.elim ((not_lt_of_ge hcd.le) (ha ▸ hb ▸ hab))
  · exact False.elim ((ne_of_lt hab) (ha.trans hb.symm))

private theorem refinementRayFace_old_iff (t : SharedRayAddress) (v : SharedTetrahedron) :
    refinementRayFace t = .inl v ↔ t = sharedOldRay v := by
  obtain ⟨⟨q, _ | r⟩, h⟩ := t
  · simp [refinementRayFace, sharedOldRay]
  · simp [refinementRayFace, sharedOldRay]

private theorem refinementRayFace_apex_shape (t : SharedRayAddress) (f : OmittedTriangle)
    (ht : refinementRayFace t = .inr f) :
    ∃ r, t.val.2 = some r ∧ f.val.erase r = {t.val.1.val.1,t.val.1.val.2} ∧ r ∈ f.val := by
  obtain ⟨⟨q, _ | r⟩, h⟩ := t
  · simp [refinementRayFace] at ht
  · have hr : r ≠ q.val.1 ∧ r ≠ q.val.2 := h r (by simp)
    have he : ({q.val.1,q.val.2,r} : Finset OldVertex) = f.val := by
      have hv : omittedTriangle q.val.1 q.val.2 r (ne_of_lt q.property) hr.1.symm hr.2.symm = f :=
        Sum.inr.inj ht
      exact congrArg Subtype.val hv
    refine ⟨r,rfl, ?_, ?_⟩
    · rw [← he]
      ext x
      simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro ⟨hn, hcases⟩
        rcases hcases with h | h | h
        · exact Or.inl h
        · exact Or.inr h
        · exact False.elim (hn h)
      · intro hh
        rcases hh with hh | hh
        · exact ⟨fun hh' => hr.1 (hh'.symm.trans hh), Or.inl hh⟩
        · exact ⟨fun hh' => hr.2 (hh'.symm.trans hh), Or.inr (Or.inl hh)⟩
    · rw [← he]
      simp

private theorem refinementRayFace_apex_value (d q r : OldVertex) (h : d ≠ q)
    (hdr : r ≠ d) (hqr : r ≠ q) :
    refinementRayFace (sharedApexRay d q r h hdr hqr) =
      .inr (omittedTriangle d q r h hdr.symm hqr.symm) := by
  by_cases hl : d < q
  · simp only [refinementRayFace, sharedApexRay, sharedTetrahedron, dif_pos hl]
  · rw [sharedApexRay_swap d q r h hdr hqr, omittedTriangle_swap_left]
    have hlt : q < d := lt_of_le_of_ne (le_of_not_gt hl) h.symm
    simp only [refinementRayFace, sharedApexRay, sharedTetrahedron, dif_pos hlt]

/-- Over an internal face, a ray address is determined by the
one vertex of its omitted triple not omitted from its tetrahedron. -/
theorem refinementRayFace_fiber_card (g : RefinementFace) :
    (Finset.univ.filter (fun t => refinementRayFace t = g)).card = refinementFaceMultiplicity g := by
  cases g with
  | inl v =>
    have hF : Finset.univ.filter (fun t => refinementRayFace t = .inl v) = {sharedOldRay v} := by
      ext t
      simp [refinementRayFace_old_iff]
    rw [hF]
    rfl
  | inr f =>
    change _ = 3
    refine Eq.trans ?_ f.property
    have hshape (t : SharedRayAddress) (ht : t ∈ Finset.univ.filter
        (fun t => refinementRayFace t = .inr f)) :=
      refinementRayFace_apex_shape t f (Finset.mem_filter.mp ht).2
    let v (t : SharedRayAddress) := t.val.2.getD 0
    have hv (t : SharedRayAddress) (ht : t ∈ Finset.univ.filter
        (fun t => refinementRayFace t = .inr f)) :
        t.val.2 = some (v t) ∧ f.val.erase (v t) = {t.val.1.val.1,t.val.1.val.2} ∧
        v t ∈ f.val := by
      obtain ⟨r, hr, he, hm⟩ := hshape t ht
      have hd : v t = r := by simp [v, hr]
      rw [hd]
      exact ⟨hr,he,hm⟩
    refine Finset.card_bij (fun t _ => v t) (fun t ht => (hv t ht).2.2) ?_ ?_
    · intro t ht u hu he
      change v t = v u at he
      obtain ⟨ht₁,ht₂,_⟩ := hv t ht
      obtain ⟨hu₁,hu₂,_⟩ := hv u hu
      rw [he,hu₂] at ht₂
      exact Subtype.ext (Prod.ext (sharedPair_injective ht₂.symm) (ht₁.trans (by rw [he,hu₁])))
    · intro r hr
      have hc : (f.val.erase r).card = 2 := by have hh := f.property; rw [Finset.card_erase_of_mem hr]; omega
      obtain ⟨d,q,hdq,hpair⟩ := Finset.card_eq_two.mp hc
      have hd (x : OldVertex) (hx : x ∈ ({d,q} : Finset OldVertex)) : r ≠ x := by
        rw [← hpair] at hx
        exact (Finset.mem_erase.mp hx).1.symm
      let t := sharedApexRay d q r hdq (hd d (by simp)) (hd q (by simp))
      have he : ({d,q,r} : Finset OldVertex) = f.val := by
        rw [← Finset.insert_erase hr, hpair]
        ext x
        simp [or_comm, or_left_comm]
      refine ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
      rw [refinementRayFace_apex_value]
      exact congrArg Sum.inr (Subtype.ext he)

theorem refinementDimension_eq (b : RefinementData) :
    refinementDimension b = (∏ t : SharedTetrahedron, (b.oldSpin t + 1 : ℝ)) *
      ∏ f : OmittedTriangle, (b.internalSpin f + 1 : ℝ)^4 := by
  let W (g : RefinementFace) : ℝ := refinementFaceSpin b g + 1
  have h :
      (∏ t : SharedRayAddress, (refinementRaySpin b t + 1 : ℝ)) =
        (∏ t : SharedTetrahedron, (b.oldSpin t + 1 : ℝ)) *
        ∏ f : OmittedTriangle, (b.internalSpin f + 1 : ℝ)^3 := by
    calc
      _ = ∏ t : SharedRayAddress, W (refinementRayFace t) := by
        simp only [W, refinementRaySpin_eq_face]
      _ = ∏ g : RefinementFace, ∏ t with refinementRayFace t = g, W g :=
        (Finset.prod_fiberwise' Finset.univ refinementRayFace W).symm
      _ = ∏ g : RefinementFace, W g ^ refinementFaceMultiplicity g := by
        simp only [Finset.prod_const, refinementRayFace_fiber_card]
      _ = _ := by
        rw [Fintype.prod_sum_type]
        simp [W, refinementFaceSpin, refinementFaceMultiplicity]
  calc
    refinementDimension b = (∏ t : SharedTetrahedron, (b.oldSpin t + 1 : ℝ)) *
        ((∏ f : OmittedTriangle, (b.internalSpin f + 1 : ℝ)) *
          ∏ f : OmittedTriangle, (b.internalSpin f + 1 : ℝ)^3) := by
      rw [refinementDimension, h]
      ac_rfl
    _ = _ := ?_
  rw [← Finset.prod_mul_distrib]
  apply congrArg (_ * ·)
  apply Finset.prod_congr rfl
  intro f _
  ring

/-- The two old vertices on an apex triangle are complementary
to the three omitted vertices used to wire the daughter data. -/
def oldEdgeOmittedTriangle (e : SharedTetrahedron) : OmittedTriangle :=
  ⟨({e.val.1,e.val.2} : Finset OldVertex)ᶜ, by
    have h : ({e.val.1,e.val.2} : Finset OldVertex).card = 2 :=
      Finset.card_eq_two.mpr ⟨_,_,ne_of_lt e.property,rfl⟩
    rw [Finset.card_compl, h]
    rfl⟩

theorem oldEdgeOmittedTriangle_bijective : Function.Bijective oldEdgeOmittedTriangle := by
  constructor
  · intro d e h
    apply sharedPair_injective
    have hh := congrArg (fun f : OmittedTriangle => f.valᶜ) h
    change ({d.val.1,d.val.2} : Finset OldVertex)ᶜᶜ =
      ({e.val.1,e.val.2} : Finset OldVertex)ᶜᶜ at hh
    simpa only [compl_compl] using hh
  · intro f
    have h : f.valᶜ.card = 2 := by
      rw [Finset.card_compl]
      have hf := f.property
      have h5 : Fintype.card OldVertex = 5 := rfl
      omega
    obtain ⟨d,q,hdq,he⟩ := Finset.card_eq_two.mp h
    refine ⟨sharedTetrahedron d q hdq, Subtype.ext ?_⟩
    have hh : ({d,q} : Finset OldVertex)ᶜ = f.val := by rw [← he, compl_compl]
    rcases lt_or_gt_of_ne hdq with hl | hl
    · simpa only [oldEdgeOmittedTriangle, sharedTetrahedron, dif_pos hl] using hh
    · have hs : ({q,d} : Finset OldVertex) = {d,q} := by ext v; simp [or_comm]
      simpa only [oldEdgeOmittedTriangle, sharedTetrahedron, dif_neg (not_lt_of_ge hl.le), hs] using hh

theorem refinementDimension_oldEdges (b : RefinementData) :
    refinementDimension b = (∏ t : SharedTetrahedron, (b.oldSpin t + 1 : ℝ)) *
      ∏ e : SharedTetrahedron, (b.internalSpin (oldEdgeOmittedTriangle e) + 1 : ℝ)^4 := by
  rw [refinementDimension_eq]
  congr 1
  exact (Fintype.prod_bijective _ oldEdgeOmittedTriangle_bijective _ _ (fun _ => rfl)).symm

end SpinSummability.GrowingCut
