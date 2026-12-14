import GrowingCutCoherentResolution
import GrowingCutHaar

/-! The compact Haar projector and the incidence average used
before any boost-dependent matching tests. -/
namespace SpinSummability.GrowingCut
open MeasureTheory TopologicalSpace
open scoped Matrix

instance spinRotationHaar_invInvariant : Measure.IsInvInvariant spinRotationHaar where
  inv_eq_self := by
    let μ := spinRotationHaar.inv
    have hp : IsProbabilityMeasure μ :=
      Measure.isProbabilityMeasure_map (measurable_inv (G := SpinRotation)).aemeasurable
    have hL : Measure.IsMulLeftInvariant μ := by unfold μ; infer_instance
    have he := Measure.haarMeasure_unique μ (⊤ : PositiveCompacts SpinRotation)
    rw [PositiveCompacts.coe_top, measure_univ, one_smul] at he
    exact he

section HaarAverage
variable {J : Type*} [Fintype J] [DecidableEq J]

noncomputable def spinHaarAverage (D : SpinRotation →* Matrix J J ℂ) : Matrix J J ℂ :=
  fun i j => ∫ g, D g i j ∂spinRotationHaar

private theorem spinMatrixEntry_integrable (D : SpinRotation →* Matrix J J ℂ)
    (hD : ∀ i j, Continuous (fun g => D g i j)) (i j : J) :
    Integrable (fun g => D g i j) spinRotationHaar :=
  (hD i j).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem spinHaarAverage_invariant (D : SpinRotation →* Matrix J J ℂ)
    (hD : ∀ i j, Continuous (fun g => D g i j)) (g : SpinRotation) :
    D g * spinHaarAverage D = spinHaarAverage D := by
  ext i j
  calc
    _ = ∫ k, (D g * D k) i j ∂spinRotationHaar := by
      simp only [Matrix.mul_apply, spinHaarAverage]
      rw [integral_finset_sum _ (fun l _ => (spinMatrixEntry_integrable D hD l j).const_mul _)]
      simp_rw [integral_const_mul]
    _ = _ := by
      simp only [← map_mul, spinHaarAverage]
      exact integral_mul_left_eq_self (fun k => D k i j) g

theorem spinHaarAverage_idempotent (D : SpinRotation →* Matrix J J ℂ)
    (hD : ∀ i j, Continuous (fun g => D g i j)) :
    spinHaarAverage D * spinHaarAverage D = spinHaarAverage D := by
  let P := spinHaarAverage D
  ext i j
  calc
    _ = ∫ g, (D g * P) i j ∂spinRotationHaar := by
      simp only [Matrix.mul_apply]
      rw [integral_finset_sum _ (fun l _ => (spinMatrixEntry_integrable D hD i l).mul_const _)]
      simp_rw [integral_mul_const]
      rfl
    _ = ∫ _g, P i j ∂spinRotationHaar := by
      change (∫ g, (D g * spinHaarAverage D) i j ∂spinRotationHaar) = _
      simp_rw [spinHaarAverage_invariant D hD]
      rfl
    _ = _ := by simp [Measure.real, P]

theorem spinHaarAverage_selfAdjoint (D : SpinRotation →* Matrix J J ℂ)
    (hU : ∀ g, D g⁻¹ = (D g)ᴴ) : (spinHaarAverage D)ᴴ = spinHaarAverage D := by
  ext i j
  simp only [Matrix.conjTranspose_apply, spinHaarAverage, Complex.star_def, ← integral_conj]
  have h (g : SpinRotation) : (starRingEnd ℂ) (D g j i) = D g⁻¹ i j := by
    rw [hU, Matrix.conjTranspose_apply, Complex.star_def]
  simp_rw [h]
  exact integral_inv_eq_self (fun g => D g i j) spinRotationHaar

theorem spinHaarAverage_mulVec (D : SpinRotation →* Matrix J J ℂ)
    (hD : ∀ i j, Continuous (fun g => D g i j)) (v : J → ℂ) (i : J) :
    (spinHaarAverage D *ᵥ v) i = ∫ g, (D g *ᵥ v) i ∂spinRotationHaar := by
  simp only [Matrix.mulVec, dotProduct]
  rw [integral_finset_sum _ (fun j _ => (spinMatrixEntry_integrable D hD i j).mul_const _)]
  simp_rw [integral_mul_const, spinHaarAverage]

/-- The image consists exactly of the vectors fixed by every
compact rotation. -/
theorem spinHaarAverage_fixed_iff (D : SpinRotation →* Matrix J J ℂ)
    (hD : ∀ i j, Continuous (fun g => D g i j)) (v : J → ℂ) :
    spinHaarAverage D *ᵥ v = v ↔ ∀ g, D g *ᵥ v = v := by
  constructor
  · intro hv g
    calc
      D g *ᵥ v = D g *ᵥ (spinHaarAverage D *ᵥ v) := by rw [hv]
      _ = v := by rw [Matrix.mulVec_mulVec, spinHaarAverage_invariant D hD, hv]
  · intro hv
    funext i
    rw [spinHaarAverage_mulVec D hD, show (fun g => (D g *ᵥ v) i) = fun _ => v i by
      funext g
      rw [hv g]]
    simp [Measure.real]

theorem spinHaarAverage_linear_incidence (D : SpinRotation →* Matrix J J ℂ)
    (hD : ∀ i j, Continuous (fun g => D g i j)) (ℓ v : J → ℂ) :
    (∫ g, ∑ i, ℓ i * (D g *ᵥ v) i ∂spinRotationHaar) =
      ∑ i, ℓ i * (spinHaarAverage D *ᵥ v) i := by
  have hi (i : J) : Integrable (fun g => (D g *ᵥ v) i) spinRotationHaar :=
    integrable_finset_sum _ fun j _ => (spinMatrixEntry_integrable D hD i j).mul_const _
  rw [integral_finset_sum _ (fun i _ => (hi i).const_mul _)]
  simp_rw [integral_const_mul, ← spinHaarAverage_mulVec D hD]

/-- Cauchy-Schwarz for the compact incidence, with the norm of
the Haar-projected ket on the right. -/
theorem spinHaarAverage_linear_incidence_le (D : SpinRotation →* Matrix J J ℂ)
    (hD : ∀ i j, Continuous (fun g => D g i j)) (ℓ v : J → ℂ) :
    ‖∫ g, ∑ i, ℓ i * (D g *ᵥ v) i ∂spinRotationHaar‖ ≤
      Real.sqrt (∑ i, ‖ℓ i‖^2) * Real.sqrt (∑ i, ‖(spinHaarAverage D *ᵥ v) i‖^2) := by
  rw [spinHaarAverage_linear_incidence D hD]
  refine (norm_sum_le _ _).trans ?_
  simpa only [norm_mul] using
    Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun i => ‖ℓ i‖)
      (fun i => ‖(spinHaarAverage D *ᵥ v) i‖)

end HaarAverage

section Tensor
variable {ι : Type*} [Fintype ι] [DecidableEq ι] (n : ι → ℕ)

def tensorLegKet (v : (i : ι) → Fin (n i+1) → ℂ) (a : CoherentMagneticTuple n) : ℂ :=
  ∏ i, v i (a i)

noncomputable def compactTensorAction
    (D : (i : ι) → SpinRotation →* Matrix (Fin (n i+1)) (Fin (n i+1)) ℂ) :
    SpinRotation →* Matrix (CoherentMagneticTuple n) (CoherentMagneticTuple n) ℂ where
  toFun g a b := ∏ i, D i g (a i) (b i)
  map_one' := by
    ext a b
    change (∏ i, D i 1 (a i) (b i)) = (1 : Matrix _ _ ℂ) a b
    simp only [map_one, Matrix.one_apply]
    by_cases h : a = b
    · subst b
      simp
    · rw [if_neg h]
      obtain ⟨i,hi⟩ : ∃ i, a i ≠ b i := by
        by_contra! he
        exact h (funext he)
      exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)
  map_mul' g h := by
    ext a b
    change (∏ i, D i (g*h) (a i) (b i)) =
      ∑ c : CoherentMagneticTuple n, (∏ i, D i g (a i) (c i)) * ∏ i, D i h (c i) (b i)
    simp only [map_mul, Matrix.mul_apply, ← Finset.prod_mul_distrib]
    exact Fintype.prod_sum _

theorem compactTensorAction_continuous
    (D : (i : ι) → SpinRotation →* Matrix (Fin (n i+1)) (Fin (n i+1)) ℂ)
    (hD : ∀ i a b, Continuous (fun g => D i g a b)) (a b : CoherentMagneticTuple n) :
    Continuous (fun g => compactTensorAction n D g a b) :=
  continuous_finset_prod _ fun i _ => hD i (a i) (b i)

theorem compactTensorAction_inv
    (D : (i : ι) → SpinRotation →* Matrix (Fin (n i+1)) (Fin (n i+1)) ℂ)
    (hU : ∀ i g, D i g⁻¹ = (D i g)ᴴ) (g : SpinRotation) :
    compactTensorAction n D g⁻¹ = (compactTensorAction n D g)ᴴ := by
  ext a b
  change (∏ i, D i g⁻¹ (a i) (b i)) = star (∏ i, D i g (b i) (a i))
  simp only [hU, Matrix.conjTranspose_apply, star_prod]

theorem compactTensorAction_mulVec
    (D : (i : ι) → SpinRotation →* Matrix (Fin (n i+1)) (Fin (n i+1)) ℂ)
    (v : (i : ι) → Fin (n i+1) → ℂ) (g : SpinRotation) :
    compactTensorAction n D g *ᵥ tensorLegKet n v = tensorLegKet n (fun i => D i g *ᵥ v i) := by
  funext a
  change (∑ c : CoherentMagneticTuple n, (∏ i, D i g (a i) (c i)) * ∏ i, v i (c i)) =
    ∏ i, ∑ j, D i g (a i) j * v i j
  simp only [← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (fun (i : ι) (j : Fin (n i+1)) => D i g (a i) j * v i j)).symm

/-- Exact compact average of a product of incidence functionals.
Specializing the index type to Fin 4 gives the tetrahedron. -/
theorem compactTensorAction_incidence
    (D : (i : ι) → SpinRotation →* Matrix (Fin (n i+1)) (Fin (n i+1)) ℂ)
    (hD : ∀ i a b, Continuous (fun g => D i g a b))
    (ℓ v : (i : ι) → Fin (n i+1) → ℂ) :
    (∫ g, ∏ i, ∑ a, ℓ i a * (D i g *ᵥ v i) a ∂spinRotationHaar) =
      ∑ a, tensorLegKet n ℓ a * (spinHaarAverage (compactTensorAction n D) *ᵥ tensorLegKet n v) a := by
  have he (g : SpinRotation) : (∏ i, ∑ a, ℓ i a * (D i g *ᵥ v i) a) =
      ∑ a, tensorLegKet n ℓ a * (compactTensorAction n D g *ᵥ tensorLegKet n v) a := by
    simp_rw [compactTensorAction_mulVec, tensorLegKet, ← Finset.prod_mul_distrib]
    exact Fintype.prod_sum _
  simp_rw [he]
  exact spinHaarAverage_linear_incidence _ (compactTensorAction_continuous n D hD) _ _


theorem tensorLegKet_norm_sq (ℓ : (i : ι) → Fin (n i+1) → ℂ) :
    (∑ a : CoherentMagneticTuple n, ‖tensorLegKet n ℓ a‖ ^ 2) =
      ∏ i, ∑ a, ‖ℓ i a‖ ^ 2 := by
  simp only [tensorLegKet, norm_prod, ← Finset.prod_pow]
  exact (Fintype.prod_sum (fun (i : ι) (a : Fin (n i+1)) => ‖ℓ i a‖ ^ 2)).symm

theorem tensorLegKet_norm (ℓ : (i : ι) → Fin (n i+1) → ℂ) :
    Real.sqrt (∑ a : CoherentMagneticTuple n, ‖tensorLegKet n ℓ a‖ ^ 2) =
      ∏ i, Real.sqrt (∑ a, ‖ℓ i a‖ ^ 2) := by
  rw [tensorLegKet_norm_sq]
  let s (i : ι) := ∑ a, ‖ℓ i a‖ ^ 2
  have hs (i : ι) : 0 ≤ s i := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hp : 0 ≤ ∏ i, Real.sqrt (s i) := Finset.prod_nonneg (fun _ _ => Real.sqrt_nonneg _)
  have he : (∏ i, Real.sqrt (s i))^2 = ∏ i, s i := by
    rw [← Finset.prod_pow]
    exact Finset.prod_congr rfl fun i _ => Real.sq_sqrt (hs i)
  change Real.sqrt (∏ i, s i) = _
  rw [← he, Real.sqrt_sq hp]

/-- The bound has exactly one functional norm per leg. The
projection norm is for the tensor of the coherent input vectors. -/
theorem compactTensorAction_incidence_le
    (D : (i : ι) → SpinRotation →* Matrix (Fin (n i+1)) (Fin (n i+1)) ℂ)
    (hD : ∀ i a b, Continuous (fun g => D i g a b))
    (ℓ v : (i : ι) → Fin (n i+1) → ℂ) :
    ‖∫ g, ∏ i, ∑ a, ℓ i a * (D i g *ᵥ v i) a ∂spinRotationHaar‖ ≤
      (∏ i, Real.sqrt (∑ a, ‖ℓ i a‖ ^ 2)) *
        Real.sqrt (∑ a, ‖(spinHaarAverage (compactTensorAction n D) *ᵥ tensorLegKet n v) a‖ ^ 2) := by
  rw [compactTensorAction_incidence n D hD, ← tensorLegKet_norm n ℓ,
    ← spinHaarAverage_linear_incidence _ (compactTensorAction_continuous n D hD)]
  exact spinHaarAverage_linear_incidence_le _ (compactTensorAction_continuous n D hD) _ _

/-- The Haar average of the tensor action can be used in the
projected coherent resolution, with no extra dimension factor. -/
theorem compactTensorAction_coherent_resolution
    (D : (i : ι) → SpinRotation →* Matrix (Fin (n i+1)) (Fin (n i+1)) ℂ)
    (hD : ∀ i a b, Continuous (fun g => D i g a b))
    (hU : ∀ i g, D i g⁻¹ = (D i g)ᴴ) (a b : CoherentMagneticTuple n) :
    (∫ z, projectedCoherentEntry n (spinHaarAverage (compactTensorAction n D)) a b z
      ∂coherentTensorRayMeasure (ι := ι)) = spinHaarAverage (compactTensorAction n D) a b :=
  coherentResolution_projected n _
    (spinHaarAverage_selfAdjoint _ (compactTensorAction_inv n D hU))
    (spinHaarAverage_idempotent _ (compactTensorAction_continuous n D hD)) a b

end Tensor
end SpinSummability.GrowingCut
