import GrowingCutIncidenceProjectors

/-! Pass from fixed coherent boundary rays to general fixed boundary data. -/
namespace SpinSummability.GrowingCut
open MeasureTheory
open scoped Matrix BigOperators

/-- The tensor coherent states span the entire magnetic space. This uses
the already verified resolution of identity, not a new spanning hypothesis. -/
theorem coherentTensorKet_span {ι : Type*} [Fintype ι] (n : ι → ℕ) :
    Submodule.span ℂ (Set.range (coherentTensorKet n)) = ⊤ := by
  classical
  let J := CoherentMagneticTuple n
  let S := Submodule.span ℂ (Set.range (coherentTensorKet n))
  change S = ⊤
  by_contra h
  obtain ⟨φ, hφ, hS⟩ := S.exists_le_ker_of_lt_top (lt_top_iff_ne_top.mpr h)
  let δ (a : J) : J → ℂ := Pi.single a 1
  have expand (w : J → ℂ) : (∑ a, w a • δ a) = w := by
    ext i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, δ, Pi.single_apply]
    rw [Finset.sum_eq_single i]
    · simp
    · intro a _ ha
      simp [Ne.symm ha]
    · simp
  have apply_expand (w : J → ℂ) : φ w = ∑ a, w a * φ (δ a) := by
    conv_lhs => rw [← expand w]
    simp
  have hzero (z : ι → SpinRay) : φ (coherentTensorKet n z) = 0 :=
    hS (Submodule.subset_span ⟨z, rfl⟩)
  have hz (b : J) : φ (δ b) = 0 := by
    let F (z : ι → SpinRay) := ∑ a, coherentTensorEntry n a b z * φ (δ a)
    have hF (z : ι → SpinRay) : F z = 0 := by
      unfold F
      simp_rw [coherentTensorEntry_eq_ket]
      have hf : (∑ a, coherentTensorDimension n *
          (coherentTensorKet n z a * star (coherentTensorKet n z b)) * φ (δ a)) =
          (coherentTensorDimension n * star (coherentTensorKet n z b)) *
            ∑ a, coherentTensorKet n z a * φ (δ a) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro a _
        ring
      rw [hf, ← apply_expand, hzero, mul_zero]
    have hi : (∫ z, F z ∂coherentTensorRayMeasure (ι := ι)) = φ (δ b) := by
      unfold F
      rw [integral_finset_sum _ (fun a _ => (coherentTensorEntry_integrable n a b).mul_const _)]
      simp_rw [integral_mul_const, coherentResolution_tensor]
      simp [eq_comm]
    rw [← hi]
    simp [hF]
  apply hφ
  apply LinearMap.ext
  intro w
  change φ w = 0
  rw [apply_expand]
  simp [hz]

theorem physicalInvariantProjector_orthogonal {ι : Type*} [Fintype ι] [DecidableEq ι]
    (n : ι → ℕ) :
    (physicalInvariantProjector n)ᴴ = physicalInvariantProjector n ∧
      physicalInvariantProjector n * physicalInvariantProjector n =
        physicalInvariantProjector n := by
  unfold physicalInvariantProjector
  exact ⟨spinHaarAverage_selfAdjoint _ (compactTensorAction_inv n _
      (fun i => physicalSpinAction_inv (n i))),
    spinHaarAverage_idempotent _
      (compactTensorAction_continuous n _ (fun i => physicalSpinAction_continuous (n i)))⟩

theorem physicalInvariantProjector_fixed_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (n : ι → ℕ) (w : CoherentMagneticTuple n → ℂ) :
    physicalInvariantProjector n *ᵥ w = w ↔
      ∀ g, compactTensorAction n (fun i => physicalSpinAction (n i)) g *ᵥ w = w :=
  spinHaarAverage_fixed_iff _
    (compactTensorAction_continuous n _ (fun i => physicalSpinAction_continuous (n i))) w

abbrev BoundaryLeg := OldVertex × Fin 4

def refinementBoundarySpin (b : RefinementData) (t : BoundaryLeg) : ℕ :=
  physicalRayEndSpin b (.inl t)

abbrev RefinementBoundaryIndex (b : RefinementData) :=
  CoherentMagneticTuple (refinementBoundarySpin b)

abbrev RefinementBoundaryTensor (b : RefinementData) :=
  RefinementBoundaryIndex b → ℂ

noncomputable def refinementBoundaryIndex (b : RefinementData)
    (v : RefinementMagneticIndex b) : RefinementBoundaryIndex b :=
  fun t => routedMagneticIndex b v (.inl t)

/-- The fully projected amplitude is linear in the complete boundary tensor.
Each daughter's four shared nodes and its fixed boundary node are projected. -/
noncomputable def boundaryTensorContraction (b : RefinementData)
    (w : RefinementBoundaryTensor b) : ℂ :=
  apexLinearDimension b * ∑ v : RefinementMagneticIndex b,
    (∏ d : OldVertex, allProjectedMagneticDaughter (refinementSlotSpin b d)
      (fun e => b.gamma * (refinementSlotSpin b d e : ℝ) / 2) (v d)) *
        (w (refinementBoundaryIndex b v) * ∏ t, signedSharedPair b v t)

theorem boundaryTensorContraction_add (b : RefinementData) (u w : RefinementBoundaryTensor b) :
    boundaryTensorContraction b (u+w) =
      boundaryTensorContraction b u + boundaryTensorContraction b w := by
  simp only [boundaryTensorContraction, Pi.add_apply, add_mul, mul_add, Finset.sum_add_distrib]

theorem boundaryTensorContraction_smul (b : RefinementData) (a : ℂ)
    (w : RefinementBoundaryTensor b) :
    boundaryTensorContraction b (a • w) = a * boundaryTensorContraction b w := by
  unfold boundaryTensorContraction
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro v _
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

def boundaryAddress (t : BoundaryLeg) : OldVertex × SharedTetrahedron :=
  (t.1, (refinementOldRay t.1 t.2).val.1)

theorem boundaryAddress_injective : Function.Injective boundaryAddress := by
  rintro ⟨d,i⟩ ⟨e,j⟩ he
  have hd : d = e := congrArg Prod.fst he
  subst e
  have hs : sharedTetrahedron d (refinementApex d i) (refinementApex_ne _ _).symm =
      sharedTetrahedron d (refinementApex d j) (refinementApex_ne _ _).symm :=
    congrArg Prod.snd he
  congr 1
  apply refinementApex_injective d
  by_cases hi : d < refinementApex d i <;> by_cases hj : d < refinementApex d j
  all_goals simp [sharedTetrahedron, hi, hj] at hs
  · exact hs
  · exact ((refinementApex_ne d i) hs.2).elim
  · exact ((refinementApex_ne d i) hs.1).elim
  · exact hs

noncomputable def withCoherentBoundary (b : RefinementData) (z : BoundaryLeg → SpinRay) :
    RefinementData :=
  { b with boundaryRay := fun d t =>
      Function.extend boundaryAddress z (fun r => b.boundaryRay r.1 r.2) (d,t) }

theorem withCoherentBoundary_eval (b : RefinementData) (z : BoundaryLeg → SpinRay)
    (t : BoundaryLeg) :
    (withCoherentBoundary b z).boundaryRay t.1 (refinementOldRay t.1 t.2).val.1 = z t := by
  change Function.extend boundaryAddress z (fun r => b.boundaryRay r.1 r.2)
    (boundaryAddress t) = z t
  exact boundaryAddress_injective.extend_apply _ _ t

theorem boundaryTensorContraction_coherent (b : RefinementData) (z : BoundaryLeg → SpinRay) :
    boundaryTensorContraction b (coherentTensorKet (refinementBoundarySpin b) z) =
      projectedRefinementContraction (withCoherentBoundary b z) := by
  rw [← magneticRefinementContraction_eq_projected]
  unfold magneticRefinementContraction boundaryTensorContraction magneticRefinementDaughterProduct
  congr 1
  apply Finset.sum_congr rfl
  intro v _
  simp only [← magneticDaughterAmplitude_eq_allProjected]
  congr 1
  have hab :
      coherentTensorKet (refinementBoundarySpin b) z (refinementBoundaryIndex b v) =
        magneticBoundaryProduct (withCoherentBoundary b z) v := by
    unfold coherentTensorKet magneticBoundaryProduct
    simp only [withCoherentBoundary_eval]
    rfl
  rw [hab]
  rfl

theorem boundaryTensorContraction_zero (b : RefinementData) : boundaryTensorContraction b 0 = 0 := by
  simp [boundaryTensorContraction]

/-- Absolute summability on all fifteen growing tubes, for every fixed
boundary tensor at the fixed exterior spins. The coefficient projects onto
the boundary intertwiners itself. -/
theorem boundaryTensor_allGrowingTubes_summable (b : RefinementData)
    (w : RefinementBoundaryTensor b) (U η : Cut → ℝ)
    (hU : ∀ c ∈ cutRepresentatives, 0 ≤ U c)
    (hη : ∀ c ∈ cutRepresentatives, 0 ≤ η c)
    (hwidth : ∀ c ∈ cutRepresentatives,
      ((crossingEdges c).card = 4 → η c < 1/24) ∧
      ((crossingEdges c).card = 6 → η c < 2/19)) :
    Summable (({v | ∃ c ∈ cutRepresentatives, v ∈ growingCutTube c (U c) (η c)} :
      Set (SharedTetrahedron → ℕ)).indicator
        (fun v => ‖boundaryTensorContraction (refinementWithOldLabels b v) w‖)) := by
  let S : Set (SharedTetrahedron → ℕ) :=
    {v | ∃ c ∈ cutRepresentatives, v ∈ growingCutTube c (U c) (η c)}
  let M (u : RefinementBoundaryTensor b) :=
    S.indicator (fun v => ‖boundaryTensorContraction (refinementWithOldLabels b v) u‖)
  change Summable (M w)
  have hw : w ∈ Submodule.span ℂ (Set.range (coherentTensorKet (refinementBoundarySpin b))) := by
    rw [coherentTensorKet_span]
    trivial
  induction hw using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨z, rfl⟩ := hw
    change Summable (S.indicator (fun v => ‖boundaryTensorContraction
      (refinementWithOldLabels b v)
      (coherentTensorKet (refinementBoundarySpin (refinementWithOldLabels b v)) z)‖))
    simp_rw [boundaryTensorContraction_coherent]
    exact projectedRefinement_allGrowingTubes_summable (withCoherentBoundary b z) U η hU hη hwidth
  | zero =>
    simpa only [M, boundaryTensorContraction_zero, norm_zero, Set.indicator_zero] using
      (summable_zero : Summable (fun _ : SharedTetrahedron → ℕ => (0 : ℝ)))
  | add x y _ _ hx hy =>
    apply (hx.add hy).of_nonneg_of_le
    · intro v
      exact Set.indicator_nonneg (fun j _ =>
        norm_nonneg (boundaryTensorContraction (refinementWithOldLabels b j) (x+y))) v
    · intro v
      by_cases hv : v ∈ S
      · simp only [M, Set.indicator_of_mem hv, boundaryTensorContraction_add]
        exact norm_add_le _ _
      · simp [M, hv]
  | smul a x _ hx =>
    refine (hx.mul_left ‖a‖).congr fun v => ?_
    by_cases hv : v ∈ S
    · simp only [M, Set.indicator_of_mem hv, boundaryTensorContraction_smul, norm_mul]
    · simp [M, hv]

end SpinSummability.GrowingCut
