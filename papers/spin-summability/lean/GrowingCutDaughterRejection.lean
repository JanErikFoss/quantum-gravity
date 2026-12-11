import GrowingCutMagneticConcentration
import GrowingCutPhysicalIncidence

/-! Rejection at one fixed coherent incidence, with all Haar variables integrated. -/

namespace SpinSummability.GrowingCut
open MeasureTheory
open scoped Matrix ENNReal

/-- The doubled label belongs to the incidence, independently of all group variables. -/
def daughterIncidenceSpin (data : DaughterData) (p j : Fin 4) : ℕ :=
  data.doubledSpin (daughterIncidenceSlot p j)

/-- The ray belonging to the moving slot, dualized for an outgoing slot. -/
noncomputable def daughterIncidenceRay (data : DaughterData) (p j : Fin 4) : Spinor :=
  if p.succ < daughterIncidenceNeighbor p j then data.incoming (daughterIncidenceSlot p j)
  else coherentSpinorUndual (data.outgoing (daughterIncidenceSlot p j))

theorem daughterIncidenceRay_unit (data : DaughterData) (p j : Fin 4) :
    spinorSize (daughterIncidenceRay data p j) = 1 := by
  unfold daughterIncidenceRay
  split
  · exact data.incoming_unit _
  · exact (coherentSpinorUndual_size _).trans (data.outgoing_unit _)

theorem physicalDaughterIncidence_spin (data : DaughterData) (x : DaughterBase)
    (k : DaughterRotation) (p j : Fin 4) :
    (physicalDaughterIncidence data x k p j).n = daughterIncidenceSpin data p j := by
  unfold physicalDaughterIncidence daughterIncidenceSpin
  by_cases h : p.succ < daughterIncidenceNeighbor p j <;> simp [h]

theorem physicalDaughterIncidence_outward (data : DaughterData) (x : DaughterBase)
    (k : DaughterRotation) (p j : Fin 4) :
    (physicalDaughterIncidence data x k p j).outward = daughterIncidenceRay data p j := by
  unfold physicalDaughterIncidence daughterIncidenceRay
  by_cases h : p.succ < daughterIncidenceNeighbor p j <;>
    simp [h, PhysicalIncidentWedge.outward]

/-- Projector norm attached to the physical incidence before the
remaining boost and compact integrations. -/
noncomputable def daughterIncidenceProjectedNorm (data : DaughterData) (p : Fin 4) : ℝ :=
  let n := daughterIncidenceSpin data p
  magneticTensorNorm n (physicalInvariantProjector n *ᵥ
    tensorLegKet n (fun i => magneticKet (n i) (daughterIncidenceRay data p i)))

theorem daughterIncidenceProjectedNorm_nonneg (data : DaughterData) (p : Fin 4) :
    0 ≤ daughterIncidenceProjectedNorm data p := Real.sqrt_nonneg _

/-- Keep the cancellation in the offending compact integral. -/
theorem coherentDaughter_compact_incidence_projected_le (data : DaughterData)
    (p : Fin 4) {a : ℝ} (ha : 0 ≤ a) (ha' : a < 1)
    (x : DaughterBase) (k : DaughterRotation) :
    ‖∫ u, coherentDaughterIntegrand data (daughterCoordinates (x, Function.update k p u))
      ∂spinRotationHaar‖ ≤
      (physicalWedgeRadialConstant a ^ 10 * daughterBaseRadial a x) *
        daughterIncidenceProjectedNorm data p := by
  let n := daughterIncidenceSpin data p
  have hn : (fun j => (physicalDaughterIncidence data x k p j).n) = n :=
    funext (physicalDaughterIncidence_spin data x k p)
  have hz : (fun j => (physicalDaughterIncidence data x k p j).outward) =
      daughterIncidenceRay data p := funext (physicalDaughterIncidence_outward data x k p)
  have H := coherentDaughter_compact_incidence_radial data x k p ha ha'
  dsimp only at H
  have hnorm : ‖∫ u, coherentDaughterIntegrand data (daughterCoordinates (x, Function.update k p u))
      ∂spinRotationHaar‖ ≤
      (physicalWedgeRadialConstant a ^ 10 * daughterBaseRadial a x) *
        magneticTensorNorm n (physicalInvariantProjector n *ᵥ
          tensorLegKet n (fun i => magneticKet (n i) (daughterIncidenceRay data p i))) := by
    -- Keep the dependent magnetic dimension in a separate function before rewriting.
    let P (m : Fin 4 → ℕ) (z : Fin 4 → Spinor) :=
      magneticTensorNorm m (physicalInvariantProjector m *ᵥ
        tensorLegKet m (fun i => magneticKet (m i) (z i)))
    change _ ≤ _ * P n (daughterIncidenceRay data p)
    change _ ≤ _ * P _ _ at H
    rwa [hn, hz] at H
  exact hnorm

/-- Any bound on the incidence projector stays valid under all four
physical Lorentz integrations, with the spin-independent radial cost. -/
theorem coherentDaughterAmplitude_projected_le (data : DaughterData)
    (p : Fin 4) {a D : ℝ} (ha : 4/5 < a) (ha' : a < 1)
    (hD : daughterIncidenceProjectedNorm data p ≤ D) :
    ‖coherentDaughterAmplitude lorentzChartHaar data‖ ≤
      (physicalWedgeRadialConstant a ^ 10 * D) *
        ∫ x, daughterBaseRadial a x ∂daughterBaseVolume := by
  let C := physicalWedgeRadialConstant a ^ 10
  let A (z : DaughterBase × DaughterRotation) :=
    coherentDaughterIntegrand data (daughterCoordinates z)
  have hi : Integrable A (daughterBaseVolume.prod daughterRotationVolume) :=
    (daughterCoordinates_measurePreserving.integrable_comp_emb
      daughterCoordinates.measurableEmbedding).mpr
      (coherentDaughter_anyHaar_uniform lorentzChartHaar data ha ha').1
  change ‖∫ g, coherentDaughterIntegrand data g ∂daughterGroupVolume‖ ≤ _
  rw [← daughterCoordinates_measurePreserving.integral_comp
    daughterCoordinates.measurableEmbedding]
  change ‖∫ z, A z ∂(daughterBaseVolume.prod daughterRotationVolume)‖ ≤ _
  rw [integral_prod _ hi, ← integral_const_mul]
  refine (norm_integral_le_integral_norm _).trans ?_
  apply integral_mono_ae hi.integral_prod_left.norm ((daughterBaseRadial_integrable ha).const_mul (C*D))
  filter_upwards [hi.prod_right_ae] with x hx
  let E := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 4 => SpinRotation) p
  let μ := Measure.pi (fun _ : Fin 3 => spinRotationHaar)
  have hE : MeasurePreserving E daughterRotationVolume (spinRotationHaar.prod μ) :=
    measurePreserving_piFinSuccAbove (fun _ : Fin 4 => spinRotationHaar) p
  have hx' : Integrable (fun z => A (x, E.symm z)) (spinRotationHaar.prod μ) :=
    (hE.symm E).integrable_comp_emb E.symm.measurableEmbedding |>.mpr hx
  rw [← (hE.symm E).integral_comp E.symm.measurableEmbedding, integral_prod_symm _ hx']
  refine (norm_integral_le_integral_norm _).trans ?_
  calc
    _ ≤ ∫ _ : Fin 3 → SpinRotation, (C * (daughterBaseRadial a x)) * D ∂μ := by
      apply integral_mono hx'.integral_prod_right.norm (integrable_const _)
      intro k
      have he (u : SpinRotation) : E.symm (u,k) =
          Function.update (E.symm (1,k)) p u := by
        change p.insertNth (α := fun _ => SpinRotation) u k =
          Function.update (p.insertNth (α := fun _ => SpinRotation) 1 k) p u
        rw [Fin.update_insertNth]
      have hfun : (fun u => A (x, E.symm (u,k))) =
          (fun u => A (x, Function.update (E.symm (1,k)) p u)) := by
        funext u
        rw [he u]
      change ‖∫ u, A (x, E.symm (u,k)) ∂spinRotationHaar‖ ≤ _
      rw [hfun]
      refine (coherentDaughter_compact_incidence_projected_le data p (by linarith) ha' x _).trans ?_
      exact mul_le_mul_of_nonneg_left hD (mul_nonneg (by positivity) (Real.exp_pos _).le)
    _ = _ := by
      simp only [integral_const, Measure.real, measure_univ, ENNReal.toReal_one, one_smul]
      ring

/-- Keep the cancellation of the offending compact integral before
taking the norm and bounding the remaining integrations. -/
theorem coherentDaughter_compact_incidence_discarded_le (data : DaughterData)
    (p : Fin 4) (s : Finset (Fin 4)) {a : ℝ} (ha : 0 ≤ a) (ha' : a < 1)
    (hN : 0 < partialMagneticCount (daughterIncidenceSpin data p) s)
    (hgap : (∑ i ∈ Finset.univ \ s, (daughterIncidenceSpin data p i : ℝ)) <
      ‖magneticClosureVector (daughterIncidenceSpin data p) s (daughterIncidenceRay data p)‖)
    (x : DaughterBase) (k : DaughterRotation) :
    let n := daughterIncidenceSpin data p
    let R := ‖magneticClosureVector n s (daughterIncidenceRay data p)‖
    let B := ∑ i ∈ Finset.univ \ s, (n i : ℝ)
    ‖∫ u, coherentDaughterIntegrand data (daughterCoordinates (x, Function.update k p u))
      ∂spinRotationHaar‖ ≤
      (physicalWedgeRadialConstant a ^ 10 * daughterBaseRadial a x) *
        Real.sqrt (Real.exp (-(R - B)^2 / (2 * partialMagneticCount n s))) := by
  intro n R B
  have hnorm := coherentDaughter_compact_incidence_projected_le data p ha ha' x k
  refine hnorm.trans (mul_le_mul_of_nonneg_left ?_ ?_)
  · have h := physicalInvariantProjector_discarded_rays_le n s
      (daughterIncidenceRay data p) (daughterIncidenceRay_unit data p) hN hgap
    have h' : (daughterIncidenceProjectedNorm data p)^2 ≤ _ := h
    simpa only [Real.sqrt_sq (daughterIncidenceProjectedNorm_nonneg data p)] using Real.sqrt_le_sqrt h'
  · exact mul_nonneg (by positivity) (Real.exp_pos _).le

/-- Full Lorentz Haar rejection bound for one daughter at fixed coherent rays.
The incidence can be any of the four unfixed tetrahedra. -/
theorem coherentDaughterAmplitude_discarded_le (data : DaughterData)
    (p : Fin 4) (s : Finset (Fin 4)) {a : ℝ} (ha : 4/5 < a) (ha' : a < 1)
    (hN : 0 < partialMagneticCount (daughterIncidenceSpin data p) s)
    (hgap : (∑ i ∈ Finset.univ \ s, (daughterIncidenceSpin data p i : ℝ)) <
      ‖magneticClosureVector (daughterIncidenceSpin data p) s (daughterIncidenceRay data p)‖) :
    let n := daughterIncidenceSpin data p
    let R := ‖magneticClosureVector n s (daughterIncidenceRay data p)‖
    let B := ∑ i ∈ Finset.univ \ s, (n i : ℝ)
    ‖coherentDaughterAmplitude lorentzChartHaar data‖ ≤
      (physicalWedgeRadialConstant a ^ 10 *
        Real.sqrt (Real.exp (-(R - B)^2 / (2 * partialMagneticCount n s)))) *
        ∫ x, daughterBaseRadial a x ∂daughterBaseVolume := by
  intro n R B
  apply coherentDaughterAmplitude_projected_le data p ha ha'
  have h := physicalInvariantProjector_discarded_rays_le n s
    (daughterIncidenceRay data p) (daughterIncidenceRay_unit data p) hN hgap
  have h' : (daughterIncidenceProjectedNorm data p)^2 ≤ _ := h
  simpa only [Real.sqrt_sq (daughterIncidenceProjectedNorm_nonneg data p)] using Real.sqrt_le_sqrt h'

end SpinSummability.GrowingCut
