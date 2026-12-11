import GrowingCutDaughterSplit
import GrowingCutShortUnitary
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! A relabeling fixes the gauge node. When it reverses a slot it
swaps the coherent endpoints and conjugates that wedge, so the
absolute integrand, rather than the complex product, is unchanged. -/
namespace SpinSummability.GrowingCut
open MeasureTheory Set
open scoped ENNReal

theorem coherentLorentzWedge_inv_swap (n : ℕ) (ρ : ℝ) (g : LorentzSpin) (u v : Spinor) :
    coherentLorentzWedge n ρ g⁻¹ v u = star (coherentLorentzWedge n ρ g u v) := by
  have h := coherentLorentzWedge_simultaneous_transport n ρ g g⁻¹ u v
  have hcancel (z : Spinor) : g.val • ((g⁻¹ : LorentzSpin).val • z) = z := by
    rw [← SemigroupAction.mul_smul, ← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel,
      Matrix.SpecialLinearGroup.coe_one, one_smul]
  simp_rw [hcancel] at h
  rw [← h]
  change (↑(n+1 : ℕ) : ℂ) *
    (∫ z, star (coherentHomogeneous n ρ v (spinRayUnitSection z)) *
      coherentHomogeneous n ρ u ((g⁻¹ : LorentzSpin).val • spinRayUnitSection z) ∂spinRayProb) =
      (starRingEnd ℂ) ((↑(n+1 : ℕ) : ℂ) *
        (∫ z, star (coherentHomogeneous n ρ u ((g⁻¹ : LorentzSpin).val • spinRayUnitSection z)) *
          coherentHomogeneous n ρ v (spinRayUnitSection z) ∂spinRayProb))
  rw [map_mul, map_natCast, ← integral_conj]
  apply congrArg ((↑(n+1 : ℕ) : ℂ) * ·)
  apply integral_congr_ae
  exact ae_of_all _ fun z => by simp [mul_comm]

theorem coherentLorentzWedge_norm_inv_swap (n : ℕ) (ρ : ℝ) (g : LorentzSpin)
    (u v : Spinor) :
    ‖coherentLorentzWedge n ρ g⁻¹ v u‖ = ‖coherentLorentzWedge n ρ g u v‖ := by
  rw [coherentLorentzWedge_inv_swap, norm_star]

def daughterNodePerm (p : Equiv.Perm (Fin 4)) : Equiv.Perm (Fin 5) where
  toFun := Fin.cases 0 (fun j => (p j).succ)
  invFun := Fin.cases 0 (fun j => (p.symm j).succ)
  left_inv := by intro i; refine Fin.cases rfl (fun j => ?_) i; simp
  right_inv := by intro i; refine Fin.cases rfl (fun j => ?_) i; simp

def orderedDaughterSlot (p : Equiv.Perm (Fin 5)) (e : DaughterSlot) : DaughterSlot :=
  if p e.1 < p e.2 then (p e.1, p e.2) else (p e.2, p e.1)

theorem orderedDaughterSlot_mem (p : Equiv.Perm (Fin 5)) {e : DaughterSlot}
    (he : e ∈ daughterSlots) : orderedDaughterSlot p e ∈ daughterSlots := by
  have he' := (Finset.mem_filter.mp he).2
  have hn : p e.1 ≠ p e.2 := fun h => he'.ne (p.injective h)
  rw [daughterSlots, Finset.mem_filter]
  refine ⟨Finset.mem_univ _, ?_⟩
  by_cases ht : p e.1 < p e.2
  · simp [orderedDaughterSlot, ht]
  · simpa [orderedDaughterSlot, ht] using lt_of_le_of_ne (le_of_not_gt ht) hn.symm

theorem orderedDaughterSlot_inverse (p : Equiv.Perm (Fin 5)) {e : DaughterSlot}
    (he : e ∈ daughterSlots) :
    orderedDaughterSlot p.symm (orderedDaughterSlot p e) = e := by
  have h := (Finset.mem_filter.mp he).2
  by_cases ht : p e.1 < p e.2
  · simp [orderedDaughterSlot, ht, h]
  · simp [orderedDaughterSlot, ht, not_lt_of_ge h.le]

/-- Pull back data by the node permutation, preserving the order
of spinor arguments for ascending edges and reversing it otherwise. -/
def DaughterData.relabel (data : DaughterData) (p : Equiv.Perm (Fin 4)) : DaughterData where
  doubledSpin e := data.doubledSpin (orderedDaughterSlot (daughterNodePerm p) e)
  phaseLabel e := data.phaseLabel (orderedDaughterSlot (daughterNodePerm p) e)
  outgoing e := if daughterNodePerm p e.1 < daughterNodePerm p e.2 then
    data.outgoing (orderedDaughterSlot (daughterNodePerm p) e) else
    data.incoming (orderedDaughterSlot (daughterNodePerm p) e)
  incoming e := if daughterNodePerm p e.1 < daughterNodePerm p e.2 then
    data.incoming (orderedDaughterSlot (daughterNodePerm p) e) else
    data.outgoing (orderedDaughterSlot (daughterNodePerm p) e)
  outgoing_unit := by intro e; split; exact data.outgoing_unit _; exact data.incoming_unit _
  incoming_unit := by intro e; split; exact data.incoming_unit _; exact data.outgoing_unit _

theorem daughterPosition_relabel (p : Equiv.Perm (Fin 4)) (x : Fin 4 → LorentzSpin) (i : Fin 5) :
    daughterPosition (x ∘ p) i = daughterPosition x (daughterNodePerm p i) := by
  exact Fin.cases rfl (fun _ => rfl) i

noncomputable def daughterWedgeAt (data : DaughterData) (x : Fin 4 → LorentzSpin) (e : DaughterSlot) : ℂ :=
  coherentLorentzWedge (data.doubledSpin e) (data.phaseLabel e)
    ((daughterPosition x e.1)⁻¹ * daughterPosition x e.2)
    (data.outgoing e) (data.incoming e)

theorem daughterWedgeAt_norm_relabel (data : DaughterData) (p : Equiv.Perm (Fin 4))
    (x : Fin 4 → LorentzSpin) (e : DaughterSlot) :
    ‖daughterWedgeAt (data.relabel p) (x ∘ p) e‖ =
      ‖daughterWedgeAt data x (orderedDaughterSlot (daughterNodePerm p) e)‖ := by
  let P := daughterNodePerm p
  by_cases h : P e.1 < P e.2
  · simp [daughterWedgeAt, DaughterData.relabel, daughterPosition_relabel, orderedDaughterSlot, P, h]
  · have hn : ¬ daughterNodePerm p e.1 < daughterNodePerm p e.2 := h
    simp only [daughterWedgeAt, DaughterData.relabel, daughterPosition_relabel,
      orderedDaughterSlot, if_neg hn]
    have hswap := coherentLorentzWedge_norm_inv_swap (data.doubledSpin (P e.2, P e.1))
      (data.phaseLabel (P e.2, P e.1))
      ((daughterPosition x (P e.2))⁻¹ * daughterPosition x (P e.1))
      (data.outgoing (P e.2, P e.1)) (data.incoming (P e.2, P e.1))
    simpa only [_root_.mul_inv_rev, inv_inv] using hswap

theorem coherentDaughterIntegrand_norm_relabel (data : DaughterData)
    (p : Equiv.Perm (Fin 4)) (x : Fin 4 → LorentzSpin) :
    ‖coherentDaughterIntegrand (data.relabel p) (x ∘ p)‖ = ‖coherentDaughterIntegrand data x‖ := by
  simp only [coherentDaughterIntegrand, norm_prod]
  change (∏ e ∈ daughterSlots, ‖daughterWedgeAt (data.relabel p) (x ∘ p) e‖) =
    ∏ e ∈ daughterSlots, ‖daughterWedgeAt data x e‖
  let P := daughterNodePerm p
  exact Finset.prod_bij' (fun e _ => orderedDaughterSlot P e)
    (fun e _ => orderedDaughterSlot P.symm e)
    (fun _ he => orderedDaughterSlot_mem P he) (fun _ he => orderedDaughterSlot_mem P.symm he)
    (fun _ he => orderedDaughterSlot_inverse P he)
    (fun _ he => by simpa using orderedDaughterSlot_inverse P.symm he)
    (fun e _ => daughterWedgeAt_norm_relabel data p x e)

noncomputable def daughterRelabelEquiv (p : Equiv.Perm (Fin 4)) :
    (Fin 4 → LorentzSpin) ≃ᵐ (Fin 4 → LorentzSpin) :=
  MeasurableEquiv.piCongrLeft (fun _ : Fin 4 => LorentzSpin) p.symm

theorem daughterRelabelEquiv_apply (p : Equiv.Perm (Fin 4)) (x : Fin 4 → LorentzSpin) :
    daughterRelabelEquiv p x = x ∘ p := by
  funext i
  have h := MeasurableEquiv.piCongrLeft_apply_apply p.symm (β := fun _ => LorentzSpin) x (p i)
  simpa only [daughterRelabelEquiv, Equiv.symm_apply_apply, Function.comp_apply] using h

theorem daughterRelabelEquiv_measurePreserving (p : Equiv.Perm (Fin 4)) :
    MeasurePreserving (daughterRelabelEquiv p) daughterGroupVolume daughterGroupVolume :=
  measurePreserving_piCongrLeft (fun _ : Fin 4 => lorentzChartHaar) p.symm

theorem coherentDaughter_lintegral_relabel (data : DaughterData) (p : Equiv.Perm (Fin 4))
    {S : Set (Fin 4 → LorentzSpin)} (hS : MeasurableSet S) :
    (∫⁻ y in S, ENNReal.ofReal ‖coherentDaughterIntegrand (data.relabel p) y‖ ∂daughterGroupVolume) =
      ∫⁻ x in daughterRelabelEquiv p ⁻¹' S, ENNReal.ofReal ‖coherentDaughterIntegrand data x‖
        ∂daughterGroupVolume := by
  let F (y : Fin 4 → LorentzSpin) := ENNReal.ofReal ‖coherentDaughterIntegrand (data.relabel p) y‖
  have hF : Measurable F := ENNReal.measurable_ofReal.comp (coherentDaughterIntegrand_measurable _).norm
  have hE := daughterRelabelEquiv_measurePreserving p
  have hs := setLIntegral_map (μ := daughterGroupVolume) hS hF hE.measurable
  rw [hE.map_eq] at hs
  rw [hs]
  simp_rw [F, daughterRelabelEquiv_apply, coherentDaughterIntegrand_norm_relabel]

end SpinSummability.GrowingCut
