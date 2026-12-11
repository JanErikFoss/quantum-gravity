import GrowingCutDaughterRejection

/-! Reindexing the four physical legs is a basis permutation, including
when the spin dimensions differ. -/
namespace SpinSummability.GrowingCut
open MeasureTheory
open scoped Matrix

noncomputable def physicalProjectedKet {ι : Type*} [Fintype ι] [DecidableEq ι]
    (n : ι → ℕ) (z : ι → Spinor) : CoherentMagneticTuple n → ℂ :=
  physicalInvariantProjector n *ᵥ tensorLegKet n (fun i => magneticKet (n i) (z i))

theorem physicalProjectedKet_eq_integral {ι : Type*} [Fintype ι] [DecidableEq ι]
    (n : ι → ℕ) (z : ι → Spinor) (j : CoherentMagneticTuple n) :
    physicalProjectedKet n z j = ∫ g, (∏ i, magneticKet (n i) (spinRotate g (z i)) (j i))
      ∂spinRotationHaar := by
  unfold physicalProjectedKet physicalInvariantProjector
  rw [spinHaarAverage_mulVec _ (compactTensorAction_continuous n _
    (fun i => physicalSpinAction_continuous (n i)))]
  have h (g : SpinRotation) (i : ι) :
      physicalSpinAction (n i) g *ᵥ magneticKet (n i) (z i) =
        magneticKet (n i) (spinRotate g (z i)) := physicalSpinMatrix_action _ _ _
  simp_rw [compactTensorAction_mulVec, h]
  rfl

theorem physicalProjectedKet_reindex {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (n : ι → ℕ) (z : ι → Spinor)
    (e : κ ≃ ι) (j : CoherentMagneticTuple (n ∘ e)) :
    physicalProjectedKet (n ∘ e) (z ∘ e) j =
      physicalProjectedKet n z (Equiv.piCongrLeft (fun i => Fin (n i+1)) e j) := by
  rw [physicalProjectedKet_eq_integral, physicalProjectedKet_eq_integral]
  congr 1
  funext g
  apply Fintype.prod_equiv e
  intro i
  rw [Equiv.piCongrLeft_apply_apply]
  rfl

theorem physicalProjectedKet_norm_reindex {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (n : ι → ℕ) (z : ι → Spinor) (e : κ ≃ ι) :
    magneticTensorNorm (n ∘ e) (physicalProjectedKet (n ∘ e) (z ∘ e)) =
      magneticTensorNorm n (physicalProjectedKet n z) := by
  unfold magneticTensorNorm
  congr 1
  apply Fintype.sum_equiv (Equiv.piCongrLeft (fun i => Fin (n i+1)) e)
  intro j
  rw [physicalProjectedKet_reindex]

end SpinSummability.GrowingCut
