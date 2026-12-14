import GrowingCutMagneticDaughter
import GrowingCutSharedWindows
import GrowingCutTubeConvergence

/-! Match the two ends of each physical wedge to the global
boundary and shared-ray addresses. -/
namespace SpinSummability.GrowingCut
open MeasureTheory
open scoped Matrix

abbrev OrientedDaughterEnd := {e : DaughterSlot // e.1 ≠ e.2}
abbrev RefinementEnd := OldVertex × OrientedDaughterEnd
abbrev PhysicalRayEnd := (OldVertex × Fin 4) ⊕ (SharedRayAddress × Bool)

def wedgeEnd (e : DaughterWedge) (f : Bool) : OrientedDaughterEnd :=
  if f then ⟨e.val,(Finset.mem_filter.mp e.property).2.ne⟩
  else ⟨(e.val.2,e.val.1),(Finset.mem_filter.mp e.property).2.ne.symm⟩

theorem wedgeEnd_bijective :
    Function.Bijective (fun e : DaughterWedge × Bool => wedgeEnd e.1 e.2) := by
  constructor
  · rintro ⟨e,_ | _⟩ ⟨f,_ | _⟩ h
    all_goals have he := (Finset.mem_filter.mp e.property).2
    all_goals have hf := (Finset.mem_filter.mp f.property).2
    · have h' : e.val.swap = f.val.swap := congrArg Subtype.val h
      exact Prod.ext (Subtype.ext (Prod.swap_injective h')) rfl
    · have h' : e.val.swap = f.val := congrArg Subtype.val h
      have h₁ : e.val.2 = f.val.1 := congrArg Prod.fst h'
      have h₂ : e.val.1 = f.val.2 := congrArg Prod.snd h'
      exact False.elim ((not_lt_of_ge he.le) (h₁ ▸ h₂ ▸ hf))
    · have h' : f.val.swap = e.val := (congrArg Subtype.val h).symm
      have h₁ : f.val.2 = e.val.1 := congrArg Prod.fst h'
      have h₂ : f.val.1 = e.val.2 := congrArg Prod.snd h'
      exact False.elim ((not_lt_of_ge hf.le) (h₁ ▸ h₂ ▸ he))
    · have h' : e.val = f.val := congrArg (fun x : OrientedDaughterEnd => x.val) h
      exact Prod.ext (Subtype.ext h') rfl
  · rintro ⟨⟨i,j⟩,h⟩
    rcases lt_or_gt_of_ne h with hij | hji
    · exact ⟨(⟨(i,j), Finset.mem_filter.mpr ⟨Finset.mem_univ _,hij⟩⟩,true),rfl⟩
    · exact ⟨(⟨(j,i), Finset.mem_filter.mpr ⟨Finset.mem_univ _,hji⟩⟩,false),rfl⟩

noncomputable def wedgeEndEquiv : DaughterWedge × Bool ≃ OrientedDaughterEnd :=
  Equiv.ofBijective _ wedgeEnd_bijective

/-- The outward end either lies on the fixed boundary tetrahedron
or on a shared tetrahedron of that daughter. -/
def orientedEndRoute (d : OldVertex) :
    ∀ i j : Fin 5, i ≠ j → PhysicalRayEnd :=
  Fin.cases (fun j => Fin.cases (fun h => False.elim (h rfl))
    (fun k _ => .inl (d,k)) j)
    (fun p j _ =>
      let t := incidenceOutwardAddress d p j
      .inr (t,decide (d = t.val.1.val.1)))

def refinementEndRoute (e : RefinementEnd) : PhysicalRayEnd :=
  orientedEndRoute e.1 e.2.val.1 e.2.val.2 e.2.property

private theorem incidenceOutwardAddress_pair (d : OldVertex) (p : Fin 4) (j : Fin 5) :
    (incidenceOutwardAddress d p j).val.1 =
      sharedTetrahedron d (refinementApex d p) (refinementApex_ne _ _).symm := by
  refine Fin.cases ?_ (fun k => ?_) j
  · rfl
  · change (refinementLocalRay d p k).val.1 = _
    unfold refinementLocalRay
    dsimp only
    split <;> rfl

private theorem incidenceOutwardAddress_option (d : OldVertex) (p : Fin 4) (q : Fin 5)
    (h : q ≠ p.succ) :
    (incidenceOutwardAddress d p q).val.2 =
      Fin.cases none (fun i => some (refinementApex d i)) q := by
  refine Fin.cases ?_ (fun i hi => ?_) q h
  · intro _
    rfl
  · have hne : i ≠ p := fun he => hi (congrArg Fin.succ he)
    change (refinementLocalRay d p i).val.2 = some (refinementApex d i)
    simp only [refinementLocalRay, dif_neg hne, sharedApexRay]

private theorem optionApex_injective (d : OldVertex) :
    Function.Injective (Fin.cases (none : Option OldVertex)
      (fun i : Fin 4 => some (refinementApex d i))) := by
  intro u v
  refine Fin.cases ?_ (fun i => ?_) u <;> refine Fin.cases ?_ (fun j => ?_) v
  · intro _
    rfl
  · intro h
    cases h
  · intro h
    cases h
  · intro h
    exact congrArg Fin.succ (refinementApex_injective _ (Option.some.inj h))

private theorem sharedTetrahedron_members (d q : OldVertex) (h : d ≠ q) :
    let t := sharedTetrahedron d q h
    (d = t.val.1 ∧ q = t.val.2) ∨ (d = t.val.2 ∧ q = t.val.1) := by
  unfold sharedTetrahedron
  split
  · exact Or.inl ⟨rfl,rfl⟩
  · exact Or.inr ⟨rfl,rfl⟩

private theorem incidenceAddress_daughter (d : OldVertex) (p : Fin 4) (j : Fin 5) :
    let t := (incidenceOutwardAddress d p j).val.1
    (if decide (d = t.val.1) then t.val.1 else t.val.2) = d := by
  dsimp only
  rw [incidenceOutwardAddress_pair]
  let t := sharedTetrahedron d (refinementApex d p) (refinementApex_ne _ _).symm
  change (if decide (d = t.val.1) then t.val.1 else t.val.2) = d
  obtain ⟨hd,_⟩ | ⟨hd,_⟩ := sharedTetrahedron_members d (refinementApex d p) (refinementApex_ne _ _).symm
  · change d = t.val.1 at hd
    rw [if_pos (decide_eq_true hd)]
    exact hd.symm
  · change d = t.val.2 at hd
    have hn : d ≠ t.val.1 := fun he => (ne_of_lt t.property).symm (hd.symm.trans he)
    rw [if_neg (by simp [hn])]
    exact hd.symm

private theorem incidenceAddress_other (d : OldVertex) (p : Fin 4) (j : Fin 5) :
    let t := (incidenceOutwardAddress d p j).val.1
    (if decide (d = t.val.1) then t.val.2 else t.val.1) = refinementApex d p := by
  dsimp only
  rw [incidenceOutwardAddress_pair]
  let t := sharedTetrahedron d (refinementApex d p) (refinementApex_ne _ _).symm
  change (if decide (d = t.val.1) then t.val.2 else t.val.1) = _
  obtain ⟨hd,hq⟩ | ⟨hd,hq⟩ := sharedTetrahedron_members d (refinementApex d p) (refinementApex_ne _ _).symm
  · change d = t.val.1 at hd
    rw [if_pos (decide_eq_true hd)]
    exact hq.symm
  · change d = t.val.2 at hd
    have hn : d ≠ t.val.1 := fun he => (ne_of_lt t.property).symm (hd.symm.trans he)
    rw [if_neg (by simp [hn])]
    exact hq.symm

theorem refinementEndRoute_injective : Function.Injective refinementEndRoute := by
  rintro ⟨d,⟨⟨i,j⟩,hij⟩⟩ ⟨b,⟨⟨p,q⟩,hpq⟩⟩ h
  revert hij hpq
  refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun p => ?_) p
  · refine Fin.cases ?_ (fun j => ?_) j <;> refine Fin.cases ?_ (fun q => ?_) q
    · intro h _
      exact False.elim (h rfl)
    · intro h _
      exact False.elim (h rfl)
    · intro _ h
      exact False.elim (h rfl)
    · intro a₁ a₂ he
      have h' : (d,j) = (b,q) := Sum.inl.inj he
      obtain rfl := congrArg Prod.fst h'
      obtain rfl := congrArg Prod.snd h'
      rfl
  · refine Fin.cases ?_ (fun j => ?_) j
    · intro h _
      exact False.elim (h rfl)
    · intro a b h
      exact False.elim (Sum.noConfusion h)
  · refine Fin.cases ?_ (fun q => ?_) q
    · intro _ h
      exact False.elim (h rfl)
    · intro a b h
      exact False.elim (Sum.noConfusion h)
  · intro hi hp h
    let t := incidenceOutwardAddress d i j
    let s := incidenceOutwardAddress b p q
    have he : (t,decide (d = t.val.1.val.1)) = (s,decide (b = s.val.1.val.1)) :=
      Sum.inr.inj h
    have ht : t = s := congrArg Prod.fst he
    have hb : decide (d = t.val.1.val.1) = decide (b = s.val.1.val.1) := congrArg Prod.snd he
    have hd : d = b := by
      rw [← incidenceAddress_daughter d i j, ← incidenceAddress_daughter b p q]
      change (if decide (d = t.val.1.val.1) then t.val.1.val.1 else t.val.1.val.2) = _
      rw [hb,ht]
    subst b
    have hi' : i = p := by
      apply refinementApex_injective d
      rw [← incidenceAddress_other d i j, ← incidenceAddress_other d p q]
      change (if decide (d = t.val.1.val.1) then t.val.1.val.2 else t.val.1.val.1) = _
      rw [hb,ht]
    subst p
    have hj : j = q := by
      apply optionApex_injective d
      have hh : t.val.2 = s.val.2 := congrArg (fun z : SharedRayAddress => z.val.2) ht
      unfold t s at hh
      rw [incidenceOutwardAddress_option _ _ _ hi.symm, incidenceOutwardAddress_option _ _ _ hp.symm] at hh
      exact hh
    subst q
    rfl

theorem refinementEndRoute_bijective : Function.Bijective refinementEndRoute := by
  have hE := Fintype.card_congr wedgeEndEquiv
  have hW : Fintype.card DaughterWedge = 10 :=
    (Fintype.card_coe _).trans daughterSlots_card
  have hT : Fintype.card SharedTetrahedron = 10 := by decide
  have hR := Fintype.card_congr (Equiv.ofBijective _ canonicalAddress_bijective)
  simp only [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin, hW, hT] at hE hR
  apply (Fintype.bijective_iff_injective_and_card _).2
  exact ⟨refinementEndRoute_injective, by
    simp [RefinementEnd, PhysicalRayEnd, OldVertex, hE.symm, hR.symm]⟩

noncomputable def refinementEndEquiv : RefinementEnd ≃ PhysicalRayEnd :=
  Equiv.ofBijective _ refinementEndRoute_bijective

def physicalRayEndSpin (b : RefinementData) : PhysicalRayEnd → ℕ
  | .inl (d,j) => b.oldSpin (refinementOldRay d j).val.1
  | .inr (t,_) => refinementRaySpin b t

noncomputable def physicalRayEndSpinor (b : RefinementData) (z : SharedRays) :
    PhysicalRayEnd → Spinor
  | .inl (d,j) => spinRayUnitSection (b.boundaryRay d (refinementOldRay d j).val.1)
  | .inr (t,true) => spinRayUnitSection (z t)
  | .inr (t,false) => coherentSpinorUndual (spinRayUnitSection (z t))

theorem refinementEndRoute_spinor (b : RefinementData) (z : SharedRays) (e : RefinementEnd) :
    refinementOutward b e.1 z e.2.val = physicalRayEndSpinor b z (refinementEndRoute e) := by
  obtain ⟨d,⟨⟨i,j⟩, hij⟩⟩ := e
  revert hij
  refine Fin.cases ?_ (fun p => ?_) i
  · refine Fin.cases ?_ (fun k _ => ?_) j
    · intro h
      exact False.elim (h rfl)
    · rfl
  · intro h
    let t := incidenceOutwardAddress d p j
    have he : refinementOutward b d z (p.succ,j) = orientedRefinementRay d z t := by
      unfold t
      refine Fin.cases ?_ (fun k => ?_) j <;> rfl
    rw [he]
    change orientedRefinementRay d z t = physicalRayEndSpinor b z (.inr (t, decide (d = t.val.1.val.1)))
    by_cases hn : d = t.val.1.val.1
    · simp [orientedRefinementRay, physicalRayEndSpinor, hn]
    · simp [orientedRefinementRay, physicalRayEndSpinor, hn]

theorem refinementEndRoute_spin (b : RefinementData) (e : RefinementEnd) :
    refinementSlotSpin b e.1 e.2.val = physicalRayEndSpin b (refinementEndRoute e) := by
  obtain ⟨d,⟨⟨i,j⟩, hij⟩⟩ := e
  revert hij
  refine Fin.cases ?_ (fun p => ?_) i
  · refine Fin.cases ?_ (fun k _ => ?_) j
    · intro h
      exact False.elim (h rfl)
    · rfl
  · intro h
    change refinementSlotSpin b d (p.succ,j) = refinementRaySpin b (incidenceOutwardAddress d p j)
    refine Fin.cases ?_ (fun k => ?_) j <;> rfl

private theorem refinementSlotSpin_swap (b : RefinementData) (d : OldVertex) (e : DaughterSlot) :
    refinementSlotSpin b d e.swap = refinementSlotSpin b d e := by
  rcases e with ⟨i,j⟩
  refine Fin.cases ?_ (fun p => ?_) i <;> refine Fin.cases ?_ (fun q => ?_) j
  · rfl
  · rfl
  · rfl
  · exact refinementLocalRay_spin_symm b d q p

theorem wedgeEnd_route_spin (b : RefinementData) (d : OldVertex) (e : DaughterWedge) (f : Bool) :
    refinementSlotSpin b d e.val = physicalRayEndSpin b (refinementEndRoute (d,wedgeEnd e f)) := by
  rw [← refinementEndRoute_spin]
  cases f
  · exact (refinementSlotSpin_swap b d e.val).symm
  · rfl

/-- The magnetic coefficient at a routed endpoint, transported
along the exact equality of face labels. -/
noncomputable def routedMagneticIndex (b : RefinementData) (v : RefinementMagneticIndex b)
    (r : PhysicalRayEnd) : Fin (physicalRayEndSpin b r + 1) := by
  let p := refinementEndEquiv.symm r
  let e := wedgeEndEquiv.symm p.2
  have h₀ : wedgeEnd e.1 e.2 = p.2 := wedgeEndEquiv.apply_symm_apply p.2
  have h₁ : refinementEndRoute (p.1,p.2) = r := refinementEndEquiv.apply_symm_apply r
  have h := wedgeEnd_route_spin b p.1 e.1 e.2
  rw [h₀,h₁] at h
  exact Fin.cast (congrArg (·+1) h) (if e.2 then (v p.1 e.1).1 else (v p.1 e.1).2)

theorem routedMagneticIndex_on_wedge (b : RefinementData) (v : RefinementMagneticIndex b)
    (d : OldVertex) (e : DaughterWedge) (f : Bool) :
    routedMagneticIndex b v (refinementEndRoute (d,wedgeEnd e f)) =
      Fin.cast (congrArg (·+1) (wedgeEnd_route_spin b d e f))
        (if f then (v d e).1 else (v d e).2) := by
  apply Fin.ext
  unfold routedMagneticIndex
  simp only [Fin.val_cast]
  have h₀ : refinementEndEquiv.symm (refinementEndRoute (d,wedgeEnd e f)) = (d,wedgeEnd e f) :=
    refinementEndEquiv.symm_apply_apply _
  rw [h₀]
  have h₁ : wedgeEndEquiv.symm (wedgeEnd e f) = (e,f) := wedgeEndEquiv.symm_apply_apply (e,f)
  have hfst : (wedgeEndEquiv.symm (wedgeEnd e f)).1 = e := congrArg Prod.fst h₁
  have hsnd : (wedgeEndEquiv.symm (wedgeEnd e f)).2 = f := congrArg Prod.snd h₁
  simp only [hsnd]
  cases f
  · simp only [Bool.false_eq_true, if_false]
    exact congrArg (fun g : DaughterWedge => ((v d g).2 : ℕ)) hfst
  · simp only [if_true]
    exact congrArg (fun g : DaughterWedge => ((v d g).1 : ℕ)) hfst

private theorem cast_magneticKet {n m : ℕ} (h : n = m) (z : Spinor) (i : Fin (n+1)) :
    magneticKet m z (Fin.cast (congrArg (·+1) h) i) = magneticKet n z i := by
  subst m
  rfl

/-- Regroup the exact ray product into the twenty fixed boundary
ends and the forty paired shared leg addresses. -/
theorem magneticRefinementRayProduct_routed (b : RefinementData)
    (v : RefinementMagneticIndex b) (z : SharedRays) :
    magneticRefinementRayProduct b v z =
      ∏ r : PhysicalRayEnd, magneticKet (physicalRayEndSpin b r) (physicalRayEndSpinor b z r)
        (routedMagneticIndex b v r) := by
  let F (r : PhysicalRayEnd) := magneticKet (physicalRayEndSpin b r)
    (physicalRayEndSpinor b z r) (routedMagneticIndex b v r)
  change _ = ∏ r, F r
  rw [← Equiv.prod_comp refinementEndEquiv F, Fintype.prod_prod_type]
  unfold magneticRefinementRayProduct daughterMagneticRayProduct
  apply Finset.prod_congr rfl
  intro d _
  have he : (∏ x : OrientedDaughterEnd, F (refinementEndRoute (d,x))) =
      ∏ x : DaughterWedge × Bool, F (refinementEndRoute (d,wedgeEnd x.1 x.2)) :=
    (Equiv.prod_comp wedgeEndEquiv (fun x => F (refinementEndRoute (d,x)))).symm
  change _ = ∏ x : OrientedDaughterEnd, F (refinementEndRoute (d,x))
  rw [he, Fintype.prod_prod_type]
  apply Finset.prod_congr rfl
  intro e _
  rw [Fintype.prod_bool]
  unfold F
  rw [routedMagneticIndex_on_wedge, routedMagneticIndex_on_wedge]
  rw [cast_magneticKet (wedgeEnd_route_spin b d e true),
      cast_magneticKet (wedgeEnd_route_spin b d e false)]
  rw [← refinementEndRoute_spinor, ← refinementEndRoute_spinor]
  rfl

noncomputable def magneticBoundaryProduct (b : RefinementData) (v : RefinementMagneticIndex b) : ℂ :=
  ∏ t : OldVertex × Fin 4, magneticKet (physicalRayEndSpin b (.inl t))
    (spinRayUnitSection (b.boundaryRay t.1 (refinementOldRay t.1 t.2).val.1))
    (routedMagneticIndex b v (.inl t))

noncomputable def signedSharedRay (b : RefinementData) (v : RefinementMagneticIndex b)
    (t : SharedRayAddress) (z : SpinRay) : ℂ :=
  magneticRayKet (refinementRaySpin b t) z (routedMagneticIndex b v (.inr (t,true))) *
    magneticKet (refinementRaySpin b t) (coherentSpinorUndual (spinRayUnitSection z))
      (routedMagneticIndex b v (.inr (t,false)))

noncomputable def weightedSharedRay (b : RefinementData) (v : RefinementMagneticIndex b)
    (t : SharedRayAddress) (z : SpinRay) : ℂ :=
  (↑(refinementRaySpin b t+1 : ℕ) : ℂ) * signedSharedRay b v t z

noncomputable def signedSharedPair (b : RefinementData) (v : RefinementMagneticIndex b)
    (t : SharedRayAddress) : ℂ :=
  let i := routedMagneticIndex b v (.inr (t,true))
  let j := routedMagneticIndex b v (.inr (t,false))
  if j.rev = i then (-1:ℂ)^j.rev.val else 0

theorem weightedSharedRay_integral (b : RefinementData) (v : RefinementMagneticIndex b)
    (t : SharedRayAddress) :
    (∫ z, weightedSharedRay b v t z ∂spinRayProb) = signedSharedPair b v t := by
  unfold weightedSharedRay signedSharedRay signedSharedPair
  simp only [← mul_assoc]
  exact coherentResolution_oriented_leg (refinementRaySpin b t) _ _

theorem weightedSharedRay_integrable (b : RefinementData) (v : RefinementMagneticIndex b)
    (t : SharedRayAddress) : Integrable (weightedSharedRay b v t) spinRayProb := by
  let n := refinementRaySpin b t
  let i : Fin (n+1) := routedMagneticIndex b v (.inr (t,true))
  let j : Fin (n+1) := routedMagneticIndex b v (.inr (t,false))
  refine ((coherentResolutionEntry_integrable n j.rev i).const_mul ((-1:ℂ)^j.rev.val)).congr ?_
  filter_upwards with z
  change (-1:ℂ)^j.rev.val * coherentResolutionEntry n j.rev i z =
    (↑(n+1:ℕ):ℂ) * (magneticRayKet n z i *
      magneticKet n (coherentSpinorUndual (spinRayUnitSection z)) j)
  rw [magneticKet_undual_entry]
  unfold coherentResolutionEntry magneticRayKet magneticKet
  ring

theorem magneticRefinementRayProduct_split (b : RefinementData) (v : RefinementMagneticIndex b)
    (z : SharedRays) :
    magneticRefinementRayProduct b v z =
      magneticBoundaryProduct b v * ∏ t : SharedRayAddress, signedSharedRay b v t (z t) := by
  rw [magneticRefinementRayProduct_routed, Fintype.prod_sum_type]
  congr 1
  rw [Fintype.prod_prod_type]
  simp_rw [Fintype.prod_bool]
  rfl

noncomputable def apexLinearDimension (b : RefinementData) : ℂ :=
  ∏ f : OmittedTriangle, (↑(b.internalSpin f+1:ℕ):ℂ)

theorem weighted_magRay_integral (b : RefinementData) (v : RefinementMagneticIndex b) :
    (refinementDimension b : ℂ) * (∫ z, magneticRefinementRayProduct b v z ∂refinementRayMeasure) =
      apexLinearDimension b * (magneticBoundaryProduct b v * ∏ t, signedSharedPair b v t) := by
  let D : ℂ := ∏ t : SharedRayAddress, (↑(refinementRaySpin b t+1:ℕ):ℂ)
  have hd : (refinementDimension b : ℂ) = apexLinearDimension b * D := by
    unfold refinementDimension apexLinearDimension D
    push_cast
    rfl
  rw [hd, mul_assoc, ← integral_const_mul]
  congr 1
  have h (z : SharedRays) : D * magneticRefinementRayProduct b v z =
      magneticBoundaryProduct b v * ∏ t : SharedRayAddress, weightedSharedRay b v t (z t) := by
    rw [magneticRefinementRayProduct_split]
    unfold weightedSharedRay D
    rw [Finset.prod_mul_distrib]
    ring
  simp_rw [h]
  rw [integral_const_mul]
  congr 1
  change (∫ z, ∏ t : SharedRayAddress, weightedSharedRay b v t (z t)
    ∂Measure.pi (fun _ : SharedRayAddress => spinRayProb)) = _
  rw [integral_fintype_prod_eq_prod]
  simp_rw [weightedSharedRay_integral]

/-- The magnetic contraction of the five full daughter tables.
Each shared ray has one signed pairing and each internal face
has one linear weight. -/
noncomputable def magneticRefinementContraction (b : RefinementData) : ℂ :=
  apexLinearDimension b * ∑ v : RefinementMagneticIndex b,
    magneticRefinementDaughterProduct b v *
      (magneticBoundaryProduct b v * ∏ t, signedSharedPair b v t)

theorem coherentRefinementCoefficient_eq_magneticContraction (b : RefinementData) :
    coherentRefinementCoefficient b = magneticRefinementContraction b := by
  rw [coherentRefinementCoefficient_magnetic_expansion]
  unfold magneticRefinementContraction
  rw [Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro v _
  rw [mul_left_comm (refinementDimension b : ℂ), mul_left_comm (apexLinearDimension b),
    weighted_magRay_integral]

/-- Absolute convergence for the explicitly contracted
physical magnetic tables on the union of the growing tubes. -/
theorem magneticRefinement_allGrowingTubes_summable (b : RefinementData) (U η : Cut → ℝ)
    (hU : ∀ c ∈ cutRepresentatives, 0 ≤ U c)
    (hη : ∀ c ∈ cutRepresentatives, 0 ≤ η c)
    (hwidth : ∀ c ∈ cutRepresentatives,
      ((crossingEdges c).card = 4 → η c < 1/24) ∧
      ((crossingEdges c).card = 6 → η c < 2/19)) :
    Summable (({v | ∃ c ∈ cutRepresentatives, v ∈ growingCutTube c (U c) (η c)} :
      Set (SharedTetrahedron → ℕ)).indicator
        (fun v => ‖magneticRefinementContraction (refinementWithOldLabels b v)‖)) := by
  refine (coherentRefinement_allGrowingTubes_summable b U η hU hη hwidth).congr fun v => ?_
  let S : Set (SharedTetrahedron → ℕ) :=
    {v | ∃ c ∈ cutRepresentatives, v ∈ growingCutTube c (U c) (η c)}
  change S.indicator (coherentOldLabelMass b) v =
    S.indicator (fun v => ‖magneticRefinementContraction (refinementWithOldLabels b v)‖) v
  by_cases h : v ∈ S
  · rw [Set.indicator_of_mem h, Set.indicator_of_mem h]
    unfold coherentOldLabelMass
    rw [coherentRefinementCoefficient_eq_magneticContraction]
  · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h]

end SpinSummability.GrowingCut
