import GrowingCutCycleAssembly

/-! Collect the ten shared-tetrahedron volume gains by physical face. -/
namespace SpinSummability.GrowingCut

noncomputable def internalRayVolumeFactor (b : RefinementData) (t : SharedRayAddress) : ℝ :=
  match refinementRayFace t with
  | .inl _ => 1
  | .inr f => (Real.sqrt (1 + (b.internalSpin f : ℝ)))⁻¹

theorem internalRayVolumeFactor_nonneg (b : RefinementData) (t : SharedRayAddress) :
    0 ≤ internalRayVolumeFactor b t := by
  unfold internalRayVolumeFactor
  split <;> positivity

private theorem orderedAddress_old (b : RefinementData) (t : SharedTetrahedron) :
    canonicalAddress t (canonicalOrdering b t 3) = sharedOldRay t := by
  rw [canonicalOrdering_last]
  apply Subtype.ext
  refine Prod.ext (canonicalAddress_tetrahedron t 0) ?_
  change (canonicalAddress t 0).val.2 = none
  rw [canonicalAddress_option, daughterIncidenceNeighbor,
    Fin.succAbove_ne_zero_zero (Fin.succ_ne_zero _)]
  rfl

private theorem orderedAddress_internal (b : RefinementData) (t : SharedTetrahedron)
    (i : Fin 4) (hi : i ≠ 3) :
    ∃ f, refinementRayFace (canonicalAddress t (canonicalOrdering b t i)) = .inr f := by
  let q := canonicalAddress t (canonicalOrdering b t i)
  cases h : refinementRayFace q with
  | inr f => exact ⟨f,rfl⟩
  | inl v =>
    have hq : q = sharedOldRay v := (refinementRayFace_old_iff q v).mp h
    have hv : t = v := by
      simpa only [q, canonicalAddress_tetrahedron] using
        (congrArg (fun x : SharedRayAddress => x.val.1) hq : q.val.1 = v)
    subst v
    have hh : canonicalAddress t (canonicalOrdering b t i) =
        canonicalAddress t (canonicalOrdering b t 3) := hq.trans (orderedAddress_old b t).symm
    have hj : canonicalOrdering b t i = canonicalOrdering b t 3 :=
      congrArg Prod.snd (canonicalAddress_bijective.injective hh :
        (t,canonicalOrdering b t i) = (t,canonicalOrdering b t 3))
    exact False.elim (hi ((canonicalOrdering b t).injective hj))

private theorem orderedAddress_volumeFactor (b : RefinementData) (t : SharedTetrahedron)
    (i : Fin 4) (hi : i ≠ 3) :
    internalRayVolumeFactor b (canonicalAddress t (canonicalOrdering b t i)) =
      (Real.sqrt (1 + (canonicalOrderedSpins b t (canonicalOrdering b t) i : ℝ)))⁻¹ := by
  obtain ⟨f,hf⟩ := orderedAddress_internal b t i hi
  unfold internalRayVolumeFactor canonicalOrderedSpins
  rw [refinementRaySpin_eq_face, hf]
  rfl

private theorem tetraVolumeWeight_le_legProduct (b : RefinementData) (t : SharedTetrahedron)
    (L B : ℝ) :
    tetraVolumeWeight b t L B ≤ ((800*(2*B^2+12)^2)*L^2) *
      ∏ i : Fin 4, internalRayVolumeFactor b (canonicalAddress t (canonicalOrdering b t i)) := by
  let n := canonicalOrderedSpins b t (canonicalOrdering b t)
  let A := 1+(n 0 : ℝ)
  let M := 1+(n 1 : ℝ)
  let S := 1+(n 2 : ℝ)
  let D := (800*(2*B^2+12)^2)*L^2
  have hA : 0 < A := by positivity
  have hM : 0 < M := by positivity
  have hS : 0 < S := by positivity
  have hm : M ≤ A := by
    have hs := (canonicalOrdering_sorted b t).1
    change 1 + (canonicalOrderedSpins b t (canonicalOrdering b t) 1 : ℝ) ≤
      1 + (canonicalOrderedSpins b t (canonicalOrdering b t) 0 : ℝ)
    have hr : (canonicalOrderedSpins b t (canonicalOrdering b t) 1 : ℝ) ≤
      (canonicalOrderedSpins b t (canonicalOrdering b t) 0 : ℝ) := by exact_mod_cast hs
    linarith
  have hold : internalRayVolumeFactor b (canonicalAddress t (canonicalOrdering b t 3)) = 1 := by
    rw [orderedAddress_old]
    rfl
  rw [Fin.prod_univ_four, orderedAddress_volumeFactor b t 0 (by decide),
    orderedAddress_volumeFactor b t 1 (by decide), orderedAddress_volumeFactor b t 2 (by decide), hold, mul_one]
  change D/(A*Real.sqrt S) ≤ D * ((Real.sqrt A)⁻¹*(Real.sqrt M)⁻¹*(Real.sqrt S)⁻¹)
  have he : (Real.sqrt A)⁻¹*(Real.sqrt M)⁻¹*(Real.sqrt S)⁻¹ =
      (Real.sqrt A * Real.sqrt M * Real.sqrt S)⁻¹ := by simp only [mul_inv_rev]; ac_rfl
  rw [he, ← div_eq_mul_inv]
  apply div_le_div_of_nonneg_left (by positivity) (by positivity)
  have hh := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hm) (Real.sqrt_nonneg A)
  rw [← pow_two, Real.sq_sqrt hA.le] at hh
  exact mul_le_mul_of_nonneg_right hh (Real.sqrt_nonneg S)

private theorem orderedAddress_bijective (b : RefinementData) :
    Function.Bijective (fun a : SharedTetrahedron × Fin 4 =>
      canonicalAddress a.1 (canonicalOrdering b a.1 a.2)) := by
  let e (a : SharedTetrahedron × Fin 4) := (a.1,canonicalOrdering b a.1 a.2)
  have he : Function.Bijective e := by
    constructor
    · rintro ⟨t,i⟩ ⟨q,j⟩ h
      have hh : t = q := congrArg Prod.fst h
      subst q
      exact Prod.ext rfl ((canonicalOrdering b t).injective (congrArg Prod.snd h))
    · rintro ⟨t,j⟩
      exact ⟨(t,(canonicalOrdering b t).symm j),Prod.ext rfl (Equiv.apply_symm_apply _ _)⟩
  exact canonicalAddress_bijective.comp he

theorem internalRayVolumeFactor_prod (b : RefinementData) :
    (∏ t : SharedRayAddress, internalRayVolumeFactor b t) =
      ∏ f : OmittedTriangle, ((Real.sqrt (1 + (b.internalSpin f : ℝ)))⁻¹)^3 := by
  let W (f : RefinementFace) : ℝ :=
    Sum.elim (fun _ => 1) (fun f => (Real.sqrt (1+(b.internalSpin f : ℝ)))⁻¹) f
  have he (t : SharedRayAddress) : internalRayVolumeFactor b t = W (refinementRayFace t) := by
    cases hh : refinementRayFace t <;> simp [internalRayVolumeFactor, W, hh]
  simp only [he]
  rw [← Finset.prod_fiberwise' _ _ W]
  simp only [Finset.prod_const, refinementRayFace_fiber_card]
  rw [Fintype.prod_sum_type]
  simp [W, refinementFaceMultiplicity]

theorem sharedTetrahedron_card : Fintype.card SharedTetrahedron = 10 := by decide

theorem tetraVolumeWeight_prod_le (b : RefinementData) (L B : ℝ) :
    (∏ t, tetraVolumeWeight b t L B) ≤
      ((800*(2*B^2+12)^2)*L^2)^10 *
        ∏ f : OmittedTriangle, ((Real.sqrt (1 + (b.internalSpin f : ℝ)))⁻¹)^3 := by
  let D := (800*(2*B^2+12)^2)*L^2
  let G (p : SharedTetrahedron × Fin 4) :=
    canonicalAddress p.1 (canonicalOrdering b p.1 p.2)
  calc
    _ ≤ ∏ t : SharedTetrahedron, D * ∏ i : Fin 4, internalRayVolumeFactor b (G (t,i)) :=
      Finset.prod_le_prod (fun t _ => by unfold tetraVolumeWeight; positivity)
        (fun t _ => tetraVolumeWeight_le_legProduct b t L B)
    _ = D^10 * ∏ p : SharedTetrahedron × Fin 4, internalRayVolumeFactor b (G p) := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
        sharedTetrahedron_card, ← Finset.prod_product', Finset.univ_product_univ]
    _ = _ := by
      rw [Fintype.prod_bijective G (orderedAddress_bijective b) _ (internalRayVolumeFactor b)
        (fun _ => rfl), internalRayVolumeFactor_prod]

/-- Three resolution occurrences per internal face subtract three
half powers from the exact fourth-power face dimension. -/
theorem refinementDimension_mul_tetraVolume_le (b : RefinementData) (L B : ℝ) :
    refinementDimension b * (∏ t, tetraVolumeWeight b t L B) ≤
      (∏ t : SharedTetrahedron, (b.oldSpin t + 1 : ℝ)) *
      ((800*(2*B^2+12)^2)*L^2)^10 *
        ∏ f : OmittedTriangle, (1 + (b.internalSpin f : ℝ)) ^ (5/2 : ℝ) := by
  have hd : 0 ≤ refinementDimension b := by unfold refinementDimension; positivity
  refine (mul_le_mul_of_nonneg_left (tetraVolumeWeight_prod_le b L B) hd).trans_eq ?_
  rw [refinementDimension_eq]
  let W (f : OmittedTriangle) : ℝ := 1+(b.internalSpin f : ℝ)
  have he (f : OmittedTriangle) : (W f)^4 * ((Real.sqrt (W f))⁻¹)^3 = (W f)^(5/2 : ℝ) := by
    have hp : 0 ≤ W f := by dsimp [W]; positivity
    have hp' : 0 < W f := by dsimp [W]; positivity
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hp, ← Real.rpow_natCast (W f ^ (-(1/2 : ℝ))) 3,
      ← Real.rpow_mul hp, ← Real.rpow_natCast (W f) 4, ← Real.rpow_add hp']
    congr 1
    norm_num
  let A := ∏ t : SharedTetrahedron, (b.oldSpin t + 1 : ℝ)
  let D := ((800*(2*B^2+12)^2)*L^2)^10
  simp only [add_comm (b.internalSpin _ : ℝ) 1]
  change (A * ∏ f, (W f)^4) * (D * ∏ f, ((Real.sqrt (W f))⁻¹)^3) = _
  calc
    _ = A*D * ((∏ f, (W f)^4) * ∏ f, ((Real.sqrt (W f))⁻¹)^3) := by ac_rfl
    _ = _ := by rw [← Finset.prod_mul_distrib]; simp_rw [he]; rfl

/-- The cut coefficient in the exact weights used for the
summability budget. The rejected contribution keeps the
full face dimensions and is separately exponential. -/
theorem coherentRefinementCoefficient_cut_face_bound (γ : ℝ) {a : ℝ}
    (ha : 4/5 < a) (ha' : a < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (b : RefinementData) (cut : Cut) (K L B : ℝ), b.gamma = γ →
      1 ≤ K → 1 ≤ L → crossSpinLower b cut K → (∀ t, (b.oldSpin t : ℝ) ≤ B) →
      ‖coherentRefinementCoefficient b‖ ≤
        C^5 * K ^ (-((3*(crossingEdges cut).card : ℕ) : ℝ)) *
          ((∏ t : SharedTetrahedron, (b.oldSpin t + 1 : ℝ)) *
            ((800*(2*B^2+12)^2)*L^2)^10 *
              ∏ f : OmittedTriangle, (1+(b.internalSpin f : ℝ))^(5/2 : ℝ)) +
        refinementDimension b * (refinementRadialConstant a^5 * Real.sqrt (Real.exp (-L))) := by
  obtain ⟨C,hC,h⟩ := coherentRefinementCoefficient_cut_bound γ ha ha'
  refine ⟨C,hC,?_⟩
  intro b cut K L B hγ hK hL hc hB
  refine (h b cut K L B hγ hK hL hc hB).trans ?_
  rw [mul_add]
  apply add_le_add_left
  rw [mul_left_comm (refinementDimension b)]
  exact mul_le_mul_of_nonneg_left (refinementDimension_mul_tetraVolume_le b L B) (by positivity)

end SpinSummability.GrowingCut
