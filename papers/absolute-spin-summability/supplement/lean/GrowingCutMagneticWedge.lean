import GrowingCutPhysicalIncidence

/-! The physical wedge in the magnetic basis. Coherent
reconstruction gives a measurable choice of the matrix. -/
namespace SpinSummability.GrowingCut
open MeasureTheory
open scoped Matrix

noncomputable def magneticRayKet (n : ℕ) (z : SpinRay) : MagneticVector n :=
  magneticKet n (spinRayUnitSection z)

theorem magneticRayKet_entry_measurable (n : ℕ) (i : Fin (n+1)) :
    Measurable (fun z => magneticRayKet n z i) := by
  have h : Continuous (fun z : Spinor => magneticKet n z i) := by
    unfold magneticKet coherentComponents spinorMonomial
    fun_prop
  exact h.measurable.comp spinRayUnitSection_measurable

private theorem rightRayResolution (n : ℕ) (A : Matrix (Fin (n+1)) (Fin (n+1)) ℂ)
    (i j : Fin (n+1)) :
    (∫ z, (↑(n+1 : ℕ) : ℂ) * (A *ᵥ magneticRayKet n z) i *
      star (magneticRayKet n z j) ∂spinRayProb) = A i j := by
  let v : MagneticVector n := fun k => star (A i k)
  have h := magneticKet_reproduces n v j
  have h' := congrArg (star : ℂ → ℂ) h
  change (star (∫ z, (↑(n+1 : ℕ) : ℂ) * magneticRayKet n z j *
      magneticPair (magneticRayKet n z) v ∂spinRayProb)) = star (star (A i j)) at h'
  rw [star_star] at h'
  rw [Complex.star_def, ← integral_conj] at h'
  refine Eq.trans ?_ h'
  apply integral_congr_ae
  filter_upwards with z
  simp only [magneticPair, v, Matrix.mulVec, dotProduct, Complex.star_def,
    map_mul, map_natCast, map_sum, Complex.conj_conj]
  have he : (∑ x, A i x * magneticRayKet n z x) =
      ∑ x, magneticRayKet n z x * A i x :=
    Finset.sum_congr rfl (fun _ _ => mul_comm _ _)
  rw [he]
  ring

/-- Reconstruct the entries using only the physical coherent wedge
and the one-leg identity on each end. -/
noncomputable def lorentzMagneticWedge (n : ℕ) (ρ : ℝ) (g : LorentzSpin) :
    Matrix (Fin (n+1)) (Fin (n+1)) ℂ :=
  fun i j => ∫ v, (↑(n+1 : ℕ) : ℂ) *
    (∫ u, (↑(n+1 : ℕ) : ℂ) * magneticRayKet n u i *
      coherentLorentzWedge n ρ g (spinRayUnitSection u) (spinRayUnitSection v) ∂spinRayProb) *
    star (magneticRayKet n v j) ∂spinRayProb

theorem lorentzMagneticWedge_eq_of_coherent (n : ℕ) (ρ : ℝ) (g : LorentzSpin)
    (K : Matrix (Fin (n+1)) (Fin (n+1)) ℂ)
    (hK : ∀ u v, magneticPair (magneticKet n u) (K *ᵥ magneticKet n v) =
      coherentLorentzWedge n ρ g u v) :
    lorentzMagneticWedge n ρ g = K := by
  ext i j
  unfold lorentzMagneticWedge
  simp_rw [← hK, magneticRayKet, magneticKet_reproduces]
  exact rightRayResolution n K i j

theorem lorentzMagneticWedge_coherent (n : ℕ) (ρ : ℝ) (g : LorentzSpin) (u v : Spinor) :
    magneticPair (magneticKet n u) (lorentzMagneticWedge n ρ g *ᵥ magneticKet n v) =
      coherentLorentzWedge n ρ g u v := by
  obtain ⟨K,hK,_⟩ := coherentLorentzWedge_magnetic_matrix n ρ g
    (show (0:ℝ) ≤ 0 by norm_num) (show (0:ℝ) < 1 by norm_num)
  rw [lorentzMagneticWedge_eq_of_coherent n ρ g K hK]
  exact hK u v

theorem lorentzMagneticWedge_radial (n : ℕ) (ρ : ℝ) (g : LorentzSpin)
    {a : ℝ} (ha : 0 ≤ a) (ha' : a < 1) (u v : MagneticVector n) :
    ‖magneticPair u (lorentzMagneticWedge n ρ g *ᵥ v)‖ ≤
      physicalWedgeRadialConstant a * Real.exp (-a*lorentzRapidity g) *
        (magneticVectorNorm u * magneticVectorNorm v) := by
  obtain ⟨K,hK,hB⟩ := coherentLorentzWedge_magnetic_matrix n ρ g ha ha'
  rw [lorentzMagneticWedge_eq_of_coherent n ρ g K hK]
  exact hB u v

theorem lorentzMagneticWedge_entry_measurable (n : ℕ) (ρ : ℝ) (i j : Fin (n+1)) :
    Measurable (fun g => lorentzMagneticWedge n ρ g i j) := by
  let B : (LorentzSpin × SpinRay) × SpinRay → LorentzSpin × (Spinor × Spinor) :=
    fun w => (w.1.1,spinRayUnitSection w.2,spinRayUnitSection w.1.2)
  have hB : Measurable B := (measurable_fst.comp measurable_fst).prodMk
    ((spinRayUnitSection_measurable.comp measurable_snd).prodMk
      (spinRayUnitSection_measurable.comp (measurable_snd.comp measurable_fst)))
  have hK := (coherentLorentzWedge_joint_measurable n ρ).comp hB
  let F : (LorentzSpin × SpinRay) × SpinRay → ℂ :=
    fun w => (↑(n+1 : ℕ) : ℂ) * magneticRayKet n w.2 i *
      coherentLorentzWedge n ρ w.1.1 (spinRayUnitSection w.2) (spinRayUnitSection w.1.2)
  have hF : Measurable F := (measurable_const.mul
    ((magneticRayKet_entry_measurable n i).comp measurable_snd)).mul hK
  have hInt := hF.stronglyMeasurable.integral_prod_right' (ν := spinRayProb).measurable
  have hv : Measurable (fun w : LorentzSpin × SpinRay => star (magneticRayKet n w.2 j)) :=
    Complex.continuous_conj.measurable.comp ((magneticRayKet_entry_measurable n j).comp measurable_snd)
  have hOuter : Measurable (fun w : LorentzSpin × SpinRay =>
      (↑(n+1 : ℕ) : ℂ) * (∫ u, F (w,u) ∂spinRayProb) *
        star (magneticRayKet n w.2 j)) := (measurable_const.mul hInt).mul hv
  exact hOuter.stronglyMeasurable.integral_prod_right' (ν := spinRayProb).measurable

open Matrix in
theorem lorentzMagneticWedge_relative_split (n : ℕ) (ρ : ℝ) (g h : LorentzSpin)
    (k l : SpinRotation) :
    lorentzMagneticWedge n ρ ((g * includeSpinRotation k)⁻¹ * (h * includeSpinRotation l)) =
    (physicalSpinAction n (spinRotationDual l))ᴴ *
      (lorentzMagneticWedge n ρ (g⁻¹*h) * physicalSpinAction n (spinRotationDual k)) := by
  apply lorentzMagneticWedge_eq_of_coherent
  intro u v
  rw [← Matrix.mulVec_mulVec, magneticPair_adjoint, ← Matrix.mulVec_mulVec]
  have hS (x : SpinRotation) (z : Spinor) :
      physicalSpinAction n x *ᵥ magneticKet n z = magneticKet n (spinRotate x z) :=
    physicalSpinMatrix_action _ _ _
  rw [hS, hS, lorentzMagneticWedge_coherent, coherentLorentzWedge_relative_split]

private theorem magneticBasis_norm (n : ℕ) (i : Fin (n+1)) :
    magneticVectorNorm (Pi.single i (1:ℂ)) = 1 := by
  unfold magneticVectorNorm
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [Pi.single_eq_of_ne hj]
  · simp

theorem lorentzMagneticWedge_entry_radial (n : ℕ) (ρ : ℝ) (g : LorentzSpin)
    {a : ℝ} (ha : 0 ≤ a) (ha' : a < 1) (i j : Fin (n+1)) :
    ‖lorentzMagneticWedge n ρ g i j‖ ≤
      physicalWedgeRadialConstant a * Real.exp (-a*lorentzRapidity g) := by
  let K := lorentzMagneticWedge n ρ g
  have he : magneticPair (Pi.single i (1:ℂ)) (K *ᵥ Pi.single j (1:ℂ)) = K i j := by
    have hv : (K *ᵥ Pi.single j (1:ℂ)) i = K i j := by
      unfold Matrix.mulVec dotProduct
      rw [Finset.sum_eq_single j]
      · simp
      · intro i' _ hi'
        simp [Pi.single_eq_of_ne hi']
      · simp
    unfold magneticPair
    rw [Finset.sum_eq_single i]
    · simpa only [Pi.single_eq_same, star_one, one_mul] using hv
    · intro i' _ hi'
      simp [Pi.single_eq_of_ne hi']
    · simp
  have h := lorentzMagneticWedge_radial n ρ g ha ha' (Pi.single i (1:ℂ)) (Pi.single j (1:ℂ))
  simpa only [show lorentzMagneticWedge n ρ g = K from rfl, he, magneticBasis_norm, mul_one] using h

/-- The matrix with both slots in the outward convention.
The first index is at the lower endpoint (the incoming slot).
The duality sign is on the upper endpoint. -/
noncomputable def lorentzOutwardWedge (n : ℕ) (ρ : ℝ) (g : LorentzSpin)
    (i j : Fin (n+1)) : ℂ :=
  (-1 : ℂ)^j.rev.val * lorentzMagneticWedge n ρ g j.rev i

theorem lorentzOutwardWedge_measurable (n : ℕ) (ρ : ℝ) (i j : Fin (n+1)) :
    Measurable (fun g => lorentzOutwardWedge n ρ g i j) :=
  measurable_const.mul (lorentzMagneticWedge_entry_measurable n ρ j.rev i)

theorem lorentzOutwardWedge_radial (n : ℕ) (ρ : ℝ) (g : LorentzSpin)
    {a : ℝ} (ha : 0 ≤ a) (ha' : a < 1) (i j : Fin (n+1)) :
    ‖lorentzOutwardWedge n ρ g i j‖ ≤
      physicalWedgeRadialConstant a * Real.exp (-a*lorentzRapidity g) := by
  unfold lorentzOutwardWedge
  rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
  exact lorentzMagneticWedge_entry_radial n ρ g ha ha' j.rev i

theorem lorentzOutwardWedge_coherent (n : ℕ) (ρ : ℝ) (g : LorentzSpin) (u v : Spinor) :
    coherentLorentzWedge n ρ g (coherentSpinorDual v) u =
      ∑ j : Fin (n+1), ∑ i : Fin (n+1),
        lorentzOutwardWedge n ρ g i j * magneticKet n u i * magneticKet n v j := by
  rw [← lorentzMagneticWedge_coherent, ← magneticKet_dual]
  unfold magneticPair
  rw [← Equiv.sum_comp Fin.revPerm]
  apply Finset.sum_congr rfl
  intro j _
  simp only [magneticKetDual, Fin.revPerm_apply, Fin.rev_rev, star_mul, star_pow,
    star_neg, star_one, star_star, Matrix.mulVec, dotProduct, lorentzOutwardWedge,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

end SpinSummability.GrowingCut
