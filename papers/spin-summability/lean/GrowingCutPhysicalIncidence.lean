import GrowingCutPhysicalSpinAction
import GrowingCutDaughterRelabel

/-! Physical compact incidence. The invariant antilinear dual
turns the outgoing bra into a linear functional of an outward
ket, with no change to the radial norm bound. -/
namespace SpinSummability.GrowingCut
open MeasureTheory
open scoped Matrix

noncomputable def coherentSpinorDual (z : Spinor) : Spinor :=
  (-(starRingEnd ℂ) z.2, (starRingEnd ℂ) z.1)

noncomputable def coherentSpinorUndual (z : Spinor) : Spinor :=
  ((starRingEnd ℂ) z.2, -(starRingEnd ℂ) z.1)

theorem coherentSpinorDual_undual (z : Spinor) :
    coherentSpinorDual (coherentSpinorUndual z) = z := by
  simp [coherentSpinorDual, coherentSpinorUndual]

theorem coherentSpinorUndual_rotate (g : SpinRotation) (z : Spinor) :
    coherentSpinorUndual (spinRotate g z) = spinRotate g (coherentSpinorUndual z) := by
  simp only [spinRotate_eq, coherentSpinorUndual, map_add, map_mul, map_neg, Complex.conj_conj]
  congr 1 <;> ring

theorem coherentSpinorUndual_size (z : Spinor) :
    spinorSize (coherentSpinorUndual z) = spinorSize z := by
  simp [spinorSize, coherentSpinorUndual, add_comm]

noncomputable def magneticKetDual {n : ℕ} (v : MagneticVector n) : MagneticVector n :=
  fun i => (-1 : ℂ)^i.val * star (v i.rev)

theorem magneticKet_dual (n : ℕ) (z : Spinor) :
    magneticKetDual (magneticKet n z) = magneticKet n (coherentSpinorDual z) := by
  funext i
  have hi : i.val ≤ n := by omega
  have hv : i.rev.val = n - i.val := by
    rw [Fin.val_rev]
    omega
  have hcomp : n - (n-i.val) = i.val := by omega
  unfold magneticKetDual magneticKet coherentComponents spinorMonomial coherentSpinorDual
  simp only [hv, hcomp, StarMul.star_mul, star_pow, Complex.star_def, Complex.conj_ofReal]
  rw [← neg_one_mul ((starRingEnd ℂ) z.2), mul_pow]
  rw [Nat.choose_symm hi]
  ring

theorem magneticKetDual_norm {n : ℕ} (v : MagneticVector n) :
    magneticVectorNorm (magneticKetDual v) = magneticVectorNorm v := by
  unfold magneticVectorNorm
  simp only [magneticKetDual, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_star]
  congr 1
  exact Equiv.sum_comp Fin.revPerm (fun i : Fin (n+1) => ‖v i‖^2)

theorem magneticKet_norm_unit (n : ℕ) (z : Spinor) (hz : spinorSize z = 1) :
    magneticVectorNorm (magneticKet n z) = 1 := by
  have hi : spinorHermitian z z = (spinorSize z : ℂ) := by
    unfold spinorHermitian spinorSize
    rw [mul_comm (star z.1) z.1, mul_comm (star z.2) z.2]
    simp only [Complex.star_def, Complex.mul_conj, ← Complex.sq_norm, Complex.ofReal_add]
  unfold magneticVectorNorm
  rw [← magneticPair_self_re, magneticPair_coherent, hi, hz]
  simp

/-- Extract the Euclidean norm of a linear functional from
its bound on arbitrary magnetic vectors, by testing its conjugate. -/
theorem magneticFunctional_norm_le {n : ℕ} (ℓ : MagneticVector n) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ v : MagneticVector n, ‖∑ j, ℓ j * v j‖ ≤ C * magneticVectorNorm v) :
    magneticVectorNorm ℓ ≤ C := by
  let v : MagneticVector n := fun j => star (ℓ j)
  have hv : magneticVectorNorm v = magneticVectorNorm ℓ := by simp [magneticVectorNorm, v]
  have he : (∑ j, ℓ j * v j) = (↑((magneticVectorNorm ℓ)^2) : ℂ) := by
    simp only [v, Complex.star_def, Complex.mul_conj, ← Complex.sq_norm,
      magneticVectorNorm, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _), Complex.ofReal_sum]
  have hh := h v
  rw [hv, he, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)] at hh
  by_contra! hn
  nlinarith [mul_pos (sub_pos.mpr hn) (hC.trans_lt hn)]

/-- Matrix form of the physical Lorentz wedge. It is linear in
the incoming magnetic vector and conjugate-linear in the outgoing
one, with the verified radial constant. -/
theorem coherentLorentzWedge_magnetic_matrix (n : ℕ) (ρ : ℝ) (g : LorentzSpin)
    {a : ℝ} (ha : 0 ≤ a) (ha' : a < 1) :
    ∃ K : Matrix (Fin (n+1)) (Fin (n+1)) ℂ,
      (∀ u v, magneticPair (magneticKet n u) (K *ᵥ magneticKet n v) =
        coherentLorentzWedge n ρ g u v) ∧
      (∀ u v, ‖magneticPair u (K *ᵥ v)‖ ≤ physicalWedgeRadialConstant a * Real.exp (-a*lorentzRapidity g) *
        (magneticVectorNorm u * magneticVectorNorm v)) := by
  obtain ⟨k,l,h⟩ := coherentLorentzWedge_reduce_to_boost n ρ g
  let b := spinRotationTranspose l⁻¹
  let c := spinRotationTranspose k
  let A := physicalSpinAction n b
  let B := physicalSpinAction n c
  let Z := Matrix.diagonal (fun i : Fin (n+1) => chartBoostDiagonal n i ρ (lorentzRapidity g))
  have hdiag (u v : MagneticVector n) : magneticPair u (Z *ᵥ v) =
      physicalAxisMagneticPair n ρ (lorentzRapidity g) u v := by
    simp only [magneticPair, physicalAxisMagneticPair, Z, Matrix.mulVec_diagonal, mul_assoc]
  have he (u v : MagneticVector n) :
      magneticPair u ((Aᴴ * (Z * B)) *ᵥ v) =
        physicalAxisMagneticPair n ρ (lorentzRapidity g) (A *ᵥ u) (B *ᵥ v) := by
    rw [← Matrix.mulVec_mulVec, magneticPair_adjoint, ← Matrix.mulVec_mulVec, hdiag]
  refine ⟨Aᴴ * (Z * B), ?_, ?_⟩
  · intro u v
    rw [he]
    change physicalAxisMagneticPair n ρ (lorentzRapidity g)
      (physicalSpinMatrix n b *ᵥ magneticKet n u) (physicalSpinMatrix n c *ᵥ magneticKet n v) = _
    rw [physicalSpinMatrix_action, physicalSpinMatrix_action, physicalAxisMagneticPair_coherent]
    exact (h u v).symm
  · intro u v
    rw [he]
    simpa only [A,B,physicalSpinAction_norm_preserving] using physicalAxisMagneticPair_radial n ρ ha ha'
      (A *ᵥ u) (B *ᵥ v)

/-- Incoming slot: the fixed outgoing endpoint yields a linear
functional with norm bounded by one radial factor. -/
theorem coherentLorentzWedge_incoming_functional (n : ℕ) (ρ : ℝ) (g : LorentzSpin)
    {a : ℝ} (ha : 0 ≤ a) (ha' : a < 1) (u : Spinor) (hu : spinorSize u = 1) :
    ∃ ℓ : MagneticVector n,
      (∀ v, coherentLorentzWedge n ρ g u v = ∑ i, ℓ i * magneticKet n v i) ∧
      magneticVectorNorm ℓ ≤ physicalWedgeRadialConstant a * Real.exp (-a*lorentzRapidity g) := by
  obtain ⟨K,hK,hb⟩ := coherentLorentzWedge_magnetic_matrix n ρ g ha ha'
  let ℓ := (fun j => star (magneticKet n u j)) ᵥ* K
  have he (w : MagneticVector n) : magneticPair (magneticKet n u) (K *ᵥ w) = ∑ i, ℓ i * w i :=
    Matrix.dotProduct_mulVec _ _ _
  have hC : 0 ≤ physicalWedgeRadialConstant a * Real.exp (-a*lorentzRapidity g) :=
    mul_nonneg ((Real.exp_pos _).le.trans (le_max_left _ _)) (Real.exp_pos _).le
  refine ⟨ℓ, fun v => (hK u v).symm.trans (he (magneticKet n v)), magneticFunctional_norm_le ℓ hC ?_⟩
  intro w
  rw [← he]
  simpa only [magneticKet_norm_unit n u hu, one_mul] using hb (magneticKet n u) w

/-- Outgoing bra: use the undual of the coherent spinor as the
linear slot. No conjugation of the physical wedge is needed. -/
theorem coherentLorentzWedge_outgoing_functional (n : ℕ) (ρ : ℝ) (g : LorentzSpin)
    {a : ℝ} (ha : 0 ≤ a) (ha' : a < 1) (v : Spinor) (hv : spinorSize v = 1) :
    ∃ ℓ : MagneticVector n,
      (∀ u, coherentLorentzWedge n ρ g u v = ∑ i, ℓ i * magneticKet n (coherentSpinorUndual u) i) ∧
      magneticVectorNorm ℓ ≤ physicalWedgeRadialConstant a * Real.exp (-a*lorentzRapidity g) := by
  obtain ⟨K,hK,hb⟩ := coherentLorentzWedge_magnetic_matrix n ρ g ha ha'
  let V := K *ᵥ magneticKet n v
  let ℓ (i : Fin (n+1)) := (-1 : ℂ)^i.rev.val * V i.rev
  have he (w : MagneticVector n) : magneticPair (magneticKetDual w) V = ∑ i, ℓ i * w i := by
    unfold magneticPair magneticKetDual
    have hrev := Equiv.sum_comp Fin.revPerm (fun i : Fin (n+1) => star ((-1 : ℂ)^i.val * star (w i.rev)) * V i)
    rw [← hrev]
    apply Finset.sum_congr rfl
    intro i _
    simp only [Fin.revPerm_apply, Fin.rev_rev, StarMul.star_mul, star_star, star_pow, star_neg, star_one, ℓ]
    ring
  have hC : 0 ≤ physicalWedgeRadialConstant a * Real.exp (-a*lorentzRapidity g) :=
    mul_nonneg ((Real.exp_pos _).le.trans (le_max_left _ _)) (Real.exp_pos _).le
  refine ⟨ℓ, ?_, magneticFunctional_norm_le ℓ hC ?_⟩
  · intro u
    rw [← he, magneticKet_dual, coherentSpinorDual_undual]
    exact (hK u v).symm
  · intro w
    rw [← he]
    simpa only [magneticKetDual_norm, magneticKet_norm_unit n v hv, mul_one] using hb (magneticKetDual w) (magneticKet n v)


/-- One physical wedge with a single moving endpoint at an
incidence, after the other rotations and the base positions
have been fixed. -/
structure PhysicalIncidentWedge where
  n : ℕ
  phase : ℝ
  relativeGroup : LorentzSpin
  moving : Spinor
  fixed : Spinor
  moving_unit : spinorSize moving = 1
  fixed_unit : spinorSize fixed = 1
  movingIsOutgoing : Bool

noncomputable def PhysicalIncidentWedge.outward (d : PhysicalIncidentWedge) : Spinor :=
  if d.movingIsOutgoing then coherentSpinorUndual d.moving else d.moving

theorem PhysicalIncidentWedge.outward_unit (d : PhysicalIncidentWedge) :
    spinorSize d.outward = 1 := by
  unfold PhysicalIncidentWedge.outward
  split
  · rw [coherentSpinorUndual_size, d.moving_unit]
  · exact d.moving_unit

noncomputable def PhysicalIncidentWedge.evaluate (d : PhysicalIncidentWedge) (k : SpinRotation) : ℂ :=
  if d.movingIsOutgoing then
    coherentLorentzWedge d.n d.phase d.relativeGroup (spinRotate k d.moving) d.fixed
  else
    coherentLorentzWedge d.n d.phase d.relativeGroup d.fixed (spinRotate k d.moving)

theorem PhysicalIncidentWedge.evaluate_measurable (d : PhysicalIncidentWedge) :
    Measurable d.evaluate := by
  unfold PhysicalIncidentWedge.evaluate
  split
  · have h : Measurable (fun k : SpinRotation => (d.relativeGroup, (spinRotate k d.moving, d.fixed))) :=
      measurable_const.prodMk ((spinRotate_fixed_spinor_measurable _).prodMk measurable_const)
    have hh := (coherentLorentzWedge_joint_measurable d.n d.phase).comp h
    exact hh
  · have h : Measurable (fun k : SpinRotation => (d.relativeGroup, (d.fixed, spinRotate k d.moving))) :=
      measurable_const.prodMk (measurable_const.prodMk (spinRotate_fixed_spinor_measurable _))
    have hh := (coherentLorentzWedge_joint_measurable d.n d.phase).comp h
    exact hh

noncomputable def PhysicalIncidentWedge.radialFactor (a : ℝ) (d : PhysicalIncidentWedge) : ℝ :=
  physicalWedgeRadialConstant a * Real.exp (-a*lorentzRapidity d.relativeGroup)

theorem PhysicalIncidentWedge.functional (d : PhysicalIncidentWedge) {a : ℝ} (ha : 0 ≤ a) (ha' : a < 1) :
    ∃ ℓ : MagneticVector d.n,
      (∀ k : SpinRotation, d.evaluate k = ∑ i, ℓ i * magneticKet d.n (spinRotate k d.outward) i) ∧
      magneticVectorNorm ℓ ≤ d.radialFactor a := by
  by_cases ho : d.movingIsOutgoing = true
  · obtain ⟨ℓ,h,hb⟩ := coherentLorentzWedge_outgoing_functional d.n d.phase d.relativeGroup ha ha'
      d.fixed d.fixed_unit
    refine ⟨ℓ, fun k => ?_, hb⟩
    simpa only [PhysicalIncidentWedge.evaluate, PhysicalIncidentWedge.outward, ho, if_true,
      coherentSpinorUndual_rotate] using h (spinRotate k d.moving)
  · obtain ⟨ℓ,h,hb⟩ := coherentLorentzWedge_incoming_functional d.n d.phase d.relativeGroup ha ha'
      d.fixed d.fixed_unit
    refine ⟨ℓ, fun k => ?_, hb⟩
    simpa only [PhysicalIncidentWedge.evaluate, PhysicalIncidentWedge.outward, if_neg ho] using
      h (spinRotate k d.moving)

/-- The physical product of oriented wedges obeys the compact
projector bound. In the polar factorization of a daughter the
moving endpoints see the dual rotation, whose Haar law is the
same. The product is averaged before any rotation-dependent tests. -/
theorem physicalIncidentWedges_compact_average_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (d : ι → PhysicalIncidentWedge) {a : ℝ} (ha : 0 ≤ a) (ha' : a < 1) :
    ‖∫ k, ∏ i, (d i).evaluate (spinRotationDual k) ∂spinRotationHaar‖ ≤
      (∏ i, (d i).radialFactor a) *
        Real.sqrt (∑ b, ‖(physicalInvariantProjector (fun i => (d i).n) *ᵥ
          tensorLegKet (fun i => (d i).n) (fun i => magneticKet (d i).n (d i).outward)) b‖ ^ 2) := by
  let F (k : SpinRotation) := ∏ i, (d i).evaluate k
  have hF : Measurable F := Finset.measurable_prod _ fun i _ => (d i).evaluate_measurable
  have he : (∫ k, F (spinRotationDual k) ∂spinRotationHaar) = ∫ k, F k ∂spinRotationHaar := by
    rw [← integral_map spinRotationDual_measurable.aemeasurable hF.aestronglyMeasurable,
      spinRotationDual_haar]
  change ‖∫ k, F (spinRotationDual k) ∂spinRotationHaar‖ ≤ _
  rw [he]
  choose ℓ hℓ hnorm using (fun i => (d i).functional ha ha')
  unfold F
  simp_rw [hℓ]
  refine (physicalInvariantProjector_coherent_incidence_le (fun i => (d i).n) ℓ
    (fun i => (d i).outward)).trans ?_
  apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
  exact Finset.prod_le_prod (fun _ _ => magneticVectorNorm_nonneg _) (fun i _ => hnorm i)


def daughterIncidenceNeighbor (p j : Fin 4) : Fin 5 := p.succ.succAbove j

def daughterIncidenceSlot (p j : Fin 4) : DaughterSlot :=
  let q := daughterIncidenceNeighbor p j
  if p.succ < q then (p.succ,q) else (q,p.succ)

theorem daughterIncidenceSlot_mem (p j : Fin 4) : daughterIncidenceSlot p j ∈ daughterSlots := by
  have hn : daughterIncidenceNeighbor p j ≠ p.succ := Fin.succAbove_ne _ _
  rw [daughterSlots, Finset.mem_filter]
  refine ⟨Finset.mem_univ _, ?_⟩
  by_cases h : p.succ < daughterIncidenceNeighbor p j
  · simpa only [daughterIncidenceSlot, if_pos h] using h
  · simpa only [daughterIncidenceSlot, if_neg h] using lt_of_le_of_ne (le_of_not_gt h) hn

theorem daughterIncidenceSlot_injective (p : Fin 4) : Function.Injective (daughterIncidenceSlot p) := by
  intro j k he
  let q := daughterIncidenceNeighbor p
  apply Fin.succAbove_right_injective (p := p.succ)
  change q j = q k
  change (if p.succ < q j then (p.succ,q j) else (q j,p.succ)) =
    (if p.succ < q k then (p.succ,q k) else (q k,p.succ)) at he
  by_cases hj : p.succ < q j <;> by_cases hk : p.succ < q k
  · exact congrArg Prod.snd (by simpa only [if_pos hj, if_pos hk] using he)
  · rw [if_pos hj, if_neg hk] at he
    exact ((Fin.succAbove_ne p.succ j) (congrArg Prod.snd he)).elim
  · rw [if_neg hj, if_pos hk] at he
    exact ((Fin.succAbove_ne p.succ j) (congrArg Prod.fst he)).elim
  · exact congrArg Prod.fst (by simpa only [if_neg hj, if_neg hk] using he)

def daughterIncidenceSlots (p : Fin 4) : Finset DaughterSlot :=
  Finset.univ.image (daughterIncidenceSlot p)

theorem daughterIncidenceSlots_subset (p : Fin 4) : daughterIncidenceSlots p ⊆ daughterSlots := by
  intro e he
  obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp he
  exact daughterIncidenceSlot_mem p j

theorem daughterIncidenceSlots_of_endpoint (p : Fin 4) (e : DaughterSlot) (he : e ∈ daughterSlots)
    (hp : e.1 = p.succ ∨ e.2 = p.succ) : e ∈ daughterIncidenceSlots p := by
  have hlt := (Finset.mem_filter.mp he).2
  rcases hp with h | h
  · obtain ⟨j,hj⟩ := Fin.exists_succAbove_eq (y := p.succ) (x := e.2) (h ▸ hlt.ne')
    apply Finset.mem_image.mpr
    refine ⟨j,Finset.mem_univ _,?_⟩
    simp only [daughterIncidenceSlot, daughterIncidenceNeighbor]
    rw [hj, ← h, if_pos hlt]
  · obtain ⟨j,hj⟩ := Fin.exists_succAbove_eq (y := p.succ) (x := e.1) (h ▸ hlt.ne)
    apply Finset.mem_image.mpr
    refine ⟨j,Finset.mem_univ _,?_⟩
    simp only [daughterIncidenceSlot, daughterIncidenceNeighbor]
    rw [hj, ← h, if_neg (not_lt_of_ge hlt.le)]

private theorem daughterCompactPosition_update_same (k : DaughterRotation)
    (p : Fin 4) (u : SpinRotation) :
    daughterCompactPosition (Function.update k p u) p.succ = u := by
  simp [daughterCompactPosition]

private theorem daughterCompactPosition_update_ne (k : DaughterRotation)
    (p : Fin 4) (u : SpinRotation) (q : Fin 5) (h : q ≠ p.succ) :
    daughterCompactPosition (Function.update k p u) q = daughterCompactPosition k q := by
  revert h
  refine Fin.cases (fun _ => rfl) (fun j h => ?_) q
  exact Function.update_of_ne (fun hj => h (congrArg Fin.succ hj)) u k

noncomputable def physicalDaughterIncidence (data : DaughterData) (x : DaughterBase)
    (k : DaughterRotation) (p j : Fin 4) : PhysicalIncidentWedge :=
  let q := daughterIncidenceNeighbor p j
  let e := daughterIncidenceSlot p j
  let qk := spinRotationDual (daughterCompactPosition k q)
  if p.succ < q then
    ⟨data.doubledSpin e, data.phaseLabel e,
      (daughterBasePosition x p.succ)⁻¹ * daughterBasePosition x q,
      data.incoming e, spinRotate qk (data.outgoing e), data.incoming_unit e,
      (spinRotate_size _ _).trans (data.outgoing_unit e), false⟩
  else
    ⟨data.doubledSpin e, data.phaseLabel e,
      (daughterBasePosition x q)⁻¹ * daughterBasePosition x p.succ,
      data.outgoing e, spinRotate qk (data.incoming e), data.outgoing_unit e,
      (spinRotate_size _ _).trans (data.incoming_unit e), true⟩

set_option maxHeartbeats 600000 in
theorem physicalDaughterIncidence_evaluate (data : DaughterData) (x : DaughterBase)
    (k : DaughterRotation) (p j : Fin 4) (u : SpinRotation) :
    (physicalDaughterIncidence data x k p j).evaluate (spinRotationDual u) =
      daughterWedgeAt data (daughterCoordinates (x,Function.update k p u)) (daughterIncidenceSlot p j) := by
  let q := daughterIncidenceNeighbor p j
  have hn : q ≠ p.succ := Fin.succAbove_ne _ _
  let e := daughterIncidenceSlot p j
  change (physicalDaughterIncidence data x k p j).evaluate _ = daughterWedgeAt data _ e
  have hs (h : p.succ < q) : daughterIncidenceSlot p j = (p.succ,q) := if_pos h
  have ht (h : ¬ p.succ < q) : daughterIncidenceSlot p j = (q,p.succ) := if_neg h
  have hb : daughterCompactPosition (Function.update k p u) q = daughterCompactPosition k q :=
    daughterCompactPosition_update_ne k p u q hn
  have hp := daughterCompactPosition_update_same k p u
  by_cases h : p.succ < q
  · change _ = daughterWedgeAt data _ (daughterIncidenceSlot p j)
    rw [hs h]
    simp only [daughterWedgeAt, daughterPosition_split, coherentLorentzWedge_relative_split, hp, hb]
    have hh : p.succ < daughterIncidenceNeighbor p j := h
    simp only [physicalDaughterIncidence, if_pos hh, PhysicalIncidentWedge.evaluate, Bool.false_eq_true, if_false]
    rw [hs h]
  · change _ = daughterWedgeAt data _ (daughterIncidenceSlot p j)
    rw [ht h]
    simp only [daughterWedgeAt, daughterPosition_split, coherentLorentzWedge_relative_split, hp, hb]
    have hh : ¬ p.succ < daughterIncidenceNeighbor p j := h
    simp only [physicalDaughterIncidence, if_neg hh, PhysicalIncidentWedge.evaluate, if_true]
    rw [ht h]


private theorem daughterPosition_update_ne (x : DaughterBase) (k : DaughterRotation)
    (p : Fin 4) (u : SpinRotation) (q : Fin 5) (h : q ≠ p.succ) :
    daughterPosition (daughterCoordinates (x,Function.update k p u)) q =
      daughterPosition (daughterCoordinates (x,k)) q := by
  simp only [daughterPosition_split, daughterCompactPosition_update_ne k p u q h]

noncomputable def daughterNonincidentProduct (data : DaughterData) (x : DaughterBase)
    (k : DaughterRotation) (p : Fin 4) : ℂ :=
  ∏ e ∈ daughterSlots \ daughterIncidenceSlots p, daughterWedgeAt data (daughterCoordinates (x,k)) e

theorem coherentDaughterIntegrand_at_incidence (data : DaughterData) (x : DaughterBase)
    (k : DaughterRotation) (p : Fin 4) (u : SpinRotation) :
    coherentDaughterIntegrand data (daughterCoordinates (x,Function.update k p u)) =
      daughterNonincidentProduct data x k p *
        ∏ j : Fin 4, (physicalDaughterIncidence data x k p j).evaluate (spinRotationDual u) := by
  let w := daughterCoordinates (x,Function.update k p u)
  change (∏ e ∈ daughterSlots, daughterWedgeAt data w e) = _
  have hsplit := (Finset.prod_sdiff (f := daughterWedgeAt data w) (daughterIncidenceSlots_subset p)).symm
  have hnon : (∏ e ∈ daughterSlots \ daughterIncidenceSlots p, daughterWedgeAt data w e) =
      daughterNonincidentProduct data x k p := by
    apply Finset.prod_congr rfl
    intro e he
    have hm := (Finset.mem_sdiff.mp he)
    have hn₁ : e.1 ≠ p.succ := fun h => hm.2 (daughterIncidenceSlots_of_endpoint p e hm.1 (Or.inl h))
    have hn₂ : e.2 ≠ p.succ := fun h => hm.2 (daughterIncidenceSlots_of_endpoint p e hm.1 (Or.inr h))
    simp only [w, daughterWedgeAt, daughterPosition_update_ne x k p u e.1 hn₁,
      daughterPosition_update_ne x k p u e.2 hn₂]
  have hinc : (∏ e ∈ daughterIncidenceSlots p, daughterWedgeAt data w e) =
      ∏ j : Fin 4, (physicalDaughterIncidence data x k p j).evaluate (spinRotationDual u) := by
    simp_rw [physicalDaughterIncidence_evaluate]
    unfold daughterIncidenceSlots
    rw [Finset.prod_image (daughterIncidenceSlot_injective p).injOn]
  rw [hsplit, hnon, hinc]

/-- At an actual unfixed node of the ten-wedge daughter, hold the
base positions and the other compact rotations fixed. Averaging its
compact variable supplies the physical invariant projection. -/
theorem coherentDaughter_compact_incidence_le (data : DaughterData) (x : DaughterBase)
    (k : DaughterRotation) (p : Fin 4) {a : ℝ} (ha : 0 ≤ a) (ha' : a < 1) :
    let d := physicalDaughterIncidence data x k p
    ‖∫ u, coherentDaughterIntegrand data (daughterCoordinates (x,Function.update k p u))
      ∂spinRotationHaar‖ ≤
      ‖daughterNonincidentProduct data x k p‖ * (∏ j, (d j).radialFactor a) *
        Real.sqrt (∑ b, ‖(physicalInvariantProjector (fun j => (d j).n) *ᵥ
          tensorLegKet (fun j => (d j).n) (fun j => magneticKet (d j).n (d j).outward)) b‖ ^ 2) := by
  simp only [coherentDaughterIntegrand_at_incidence, integral_const_mul, norm_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (physicalIncidentWedges_compact_average_le
    (physicalDaughterIncidence data x k p) ha ha') (norm_nonneg _)


noncomputable def daughterIncidenceRadialFactor (a : ℝ) (x : DaughterBase) (e : DaughterSlot) : ℝ :=
  physicalWedgeRadialConstant a *
    Real.exp (-a * relativeRapidity (daughterBasePosition x e.1) (daughterBasePosition x e.2))

theorem daughterIncidenceRadialFactor_nonneg (a : ℝ) (x : DaughterBase) (e : DaughterSlot) :
    0 ≤ daughterIncidenceRadialFactor a x e :=
  mul_nonneg ((Real.exp_pos _).le.trans (le_max_left _ _)) (Real.exp_pos _).le

theorem physicalDaughterIncidence_radialFactor (data : DaughterData) (a : ℝ) (x : DaughterBase)
    (k : DaughterRotation) (p j : Fin 4) :
    (physicalDaughterIncidence data x k p j).radialFactor a =
      daughterIncidenceRadialFactor a x (daughterIncidenceSlot p j) := by
  by_cases h : p.succ < daughterIncidenceNeighbor p j
  · simp only [physicalDaughterIncidence, daughterIncidenceRadialFactor, daughterIncidenceSlot,
      PhysicalIncidentWedge.radialFactor, relativeRapidity, if_pos h]
  · simp only [physicalDaughterIncidence, daughterIncidenceRadialFactor, daughterIncidenceSlot,
      PhysicalIncidentWedge.radialFactor, relativeRapidity, if_neg h]

theorem daughterNonincidentProduct_radial (data : DaughterData) (x : DaughterBase)
    (k : DaughterRotation) (p : Fin 4) {a : ℝ} (ha : 0 ≤ a) (ha' : a < 1) :
    ‖daughterNonincidentProduct data x k p‖ ≤
      ∏ e ∈ daughterSlots \ daughterIncidenceSlots p, daughterIncidenceRadialFactor a x e := by
  unfold daughterNonincidentProduct
  rw [norm_prod]
  apply Finset.prod_le_prod (fun _ _ => norm_nonneg _)
  intro e _
  let y := daughterCoordinates (x,k)
  have hw := coherentLorentzWedge_radial_le (data.doubledSpin e) (data.phaseLabel e)
    ((daughterPosition y e.1)⁻¹ * daughterPosition y e.2) (data.outgoing e) (data.incoming e)
    (data.outgoing_unit e) (data.incoming_unit e) ha ha'
  have hr : relativeRapidity (daughterPosition y e.1) (daughterPosition y e.2) =
      relativeRapidity (daughterBasePosition x e.1) (daughterBasePosition x e.2) := by
    simp only [y, daughterPosition_split, relativeRapidity_right_compact]
  change ‖daughterWedgeAt data y e‖ ≤ daughterIncidenceRadialFactor a x e
  rw [daughterIncidenceRadialFactor, ← hr]
  exact hw

theorem daughterIncidenceRadialFactor_prod (a : ℝ) (x : DaughterBase) :
    (∏ e ∈ daughterSlots, daughterIncidenceRadialFactor a x e) =
      physicalWedgeRadialConstant a ^ 10 * daughterBaseRadial a x := by
  unfold daughterIncidenceRadialFactor
  rw [Finset.prod_mul_distrib, Finset.prod_const, daughterSlots_card, ← Real.exp_sum]
  unfold daughterBaseRadial completeRadialKernel
  congr 2
  rw [← Finset.mul_sum, ← daughterSlots_twice_sum _
    (fun i j => relativeRapidity_symm (daughterBasePosition x i) (daughterBasePosition x j))
    (fun i => relativeRapidity_self _)]
  ring

/-- The full radial envelope survives the projection insertion
at a shared-tetrahedron incidence. The remaining compact
variables are arbitrary, and no rotation-dependent condition
has been put inside this average. -/
theorem coherentDaughter_compact_incidence_radial (data : DaughterData) (x : DaughterBase)
    (k : DaughterRotation) (p : Fin 4) {a : ℝ} (ha : 0 ≤ a) (ha' : a < 1) :
    let d := physicalDaughterIncidence data x k p
    ‖∫ u, coherentDaughterIntegrand data (daughterCoordinates (x,Function.update k p u))
      ∂spinRotationHaar‖ ≤
      (physicalWedgeRadialConstant a ^ 10 * daughterBaseRadial a x) *
        Real.sqrt (∑ b, ‖(physicalInvariantProjector (fun j => (d j).n) *ᵥ
          tensorLegKet (fun j => (d j).n) (fun j => magneticKet (d j).n (d j).outward)) b‖ ^ 2) := by
  let F := daughterIncidenceRadialFactor a x
  have hProd : (∏ j : Fin 4, (physicalDaughterIncidence data x k p j).radialFactor a) =
      ∏ e ∈ daughterIncidenceSlots p, F e := by
    simp_rw [physicalDaughterIncidence_radialFactor]
    unfold daughterIncidenceSlots
    rw [Finset.prod_image (daughterIncidenceSlot_injective p).injOn]
  refine (coherentDaughter_compact_incidence_le data x k p ha ha').trans ?_
  apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
  rw [hProd, ← daughterIncidenceRadialFactor_prod]
  calc
    _ ≤ (∏ e ∈ daughterSlots \ daughterIncidenceSlots p, F e) * ∏ e ∈ daughterIncidenceSlots p, F e :=
      mul_le_mul_of_nonneg_right (daughterNonincidentProduct_radial data x k p ha ha')
        (Finset.prod_nonneg fun e _ => daughterIncidenceRadialFactor_nonneg a x e)
    _ = _ := Finset.prod_sdiff (daughterIncidenceSlots_subset p)

end SpinSummability.GrowingCut
