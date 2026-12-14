import GrowingCutMagneticDaughter

/-! Compact covariance in the magnetic basis with both tensor
slots pointing outward. -/
namespace SpinSummability.GrowingCut
open MeasureTheory
open scoped Matrix BigOperators

theorem coherentSpinorUndual_dual (z : Spinor) :
    coherentSpinorUndual (coherentSpinorDual z) = z := by
  simp [coherentSpinorUndual, coherentSpinorDual]

theorem coherentSpinorDual_rotate (k : SpinRotation) (z : Spinor) :
    coherentSpinorDual (spinRotate k z) = spinRotate k (coherentSpinorDual z) := by
  conv_rhs => rw [← coherentSpinorDual_undual (spinRotate k (coherentSpinorDual z)),
    coherentSpinorUndual_rotate, coherentSpinorUndual_dual]

noncomputable def outwardMatrix (n : ℕ) (ρ : ℝ) (g : LorentzSpin) :
    Matrix (Fin (n+1)) (Fin (n+1)) ℂ :=
  fun i j => lorentzOutwardWedge n ρ g i j

theorem outwardMatrix_coherent (n : ℕ) (ρ : ℝ) (g : LorentzSpin) (u v : Spinor) :
    dotProduct (magneticKet n u) (outwardMatrix n ρ g *ᵥ magneticKet n v) =
      coherentLorentzWedge n ρ g (coherentSpinorDual v) u := by
  rw [lorentzOutwardWedge_coherent, Finset.sum_comm]
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, outwardMatrix]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem outwardMatrix_ext_of_kets (n : ℕ) (A B : Matrix (Fin (n+1)) (Fin (n+1)) ℂ)
    (h : ∀ u v, dotProduct (magneticKet n u) (A *ᵥ magneticKet n v) =
      dotProduct (magneticKet n u) (B *ᵥ magneticKet n v)) : A = B := by
  apply magneticMatrix_ext_of_kets
  intro v
  have he : (fun i => star ((A *ᵥ magneticKet n v) i)) =
      (fun i => star ((B *ᵥ magneticKet n v) i)) := by
    apply magneticKet_pair_separates n
    intro u
    have hh := congrArg (star : ℂ → ℂ) (h u v)
    simp only [dotProduct, star_sum, StarMul.star_mul] at hh
    simpa only [magneticPair, mul_comm] using hh
  funext i
  have hh := congrArg (fun w : MagneticVector n => star (w i)) he
  simpa only [star_star] using hh

private theorem dotProduct_transpose_move (n : ℕ)
    (M : Matrix (Fin (n+1)) (Fin (n+1)) ℂ) (u v : MagneticVector n) :
    dotProduct u (Mᵀ *ᵥ v) = dotProduct (M *ᵥ u) v := by
  simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem outwardMatrix_relative_split (n : ℕ) (ρ : ℝ) (g h : LorentzSpin)
    (k l : SpinRotation) :
    outwardMatrix n ρ ((g * includeSpinRotation k)⁻¹ * (h * includeSpinRotation l)) =
      (physicalSpinAction n (spinRotationDual k))ᵀ *
        (outwardMatrix n ρ (g⁻¹*h) * physicalSpinAction n (spinRotationDual l)) := by
  apply outwardMatrix_ext_of_kets
  intro u v
  rw [outwardMatrix_coherent, coherentLorentzWedge_relative_split, ← coherentSpinorDual_rotate]
  rw [← Matrix.mulVec_mulVec, dotProduct_transpose_move, ← Matrix.mulVec_mulVec]
  have hS (x : SpinRotation) (z : Spinor) :
      physicalSpinAction n x *ᵥ magneticKet n z = magneticKet n (spinRotate x z) :=
    physicalSpinMatrix_action _ _ _
  rw [hS, hS, outwardMatrix_coherent]

theorem lorentzOutwardWedge_relative_split (n : ℕ) (ρ : ℝ) (g h : LorentzSpin)
    (k l : SpinRotation) (i j : Fin (n+1)) :
    lorentzOutwardWedge n ρ ((g * includeSpinRotation k)⁻¹ * (h * includeSpinRotation l)) i j =
      ∑ r : Fin (n+1), ∑ s : Fin (n+1),
        lorentzOutwardWedge n ρ (g⁻¹*h) r s *
          (physicalSpinAction n (spinRotationDual k) r i *
            physicalSpinAction n (spinRotationDual l) s j) := by
  change outwardMatrix n ρ ((g * includeSpinRotation k)⁻¹ * (h * includeSpinRotation l)) i j = _
  rw [outwardMatrix_relative_split]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r _
  apply Finset.sum_congr rfl
  intro s _
  unfold outwardMatrix
  ring

def daughterRightCompact (k : DaughterRotation) (x : Fin 4 → LorentzSpin) :
    Fin 4 → LorentzSpin := fun i => x i * includeSpinRotation (k i)

theorem daughterRightCompact_position (k : DaughterRotation) (x : Fin 4 → LorentzSpin)
    (i : Fin 5) :
    daughterPosition (daughterRightCompact k x) i =
      daughterPosition x i * includeSpinRotation (daughterCompactPosition k i) := by
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [daughterPosition, daughterCompactPosition]
  · rfl

theorem daughterRightCompact_measurePreserving (k : DaughterRotation) :
    MeasurePreserving (daughterRightCompact k) daughterGroupVolume daughterGroupVolume := by
  let T : DaughterRotation → DaughterRotation := fun u i => u i * k i
  have hT : MeasurePreserving T daughterRotationVolume daughterRotationVolume :=
    measurePreserving_pi _ _ (fun i => measurePreserving_mul_right spinRotationHaar (k i))
  have h := daughterCoordinates_measurePreserving.comp
    ((MeasurePreserving.id daughterBaseVolume).prod hT)
  have hi := daughterCoordinates_measurePreserving.symm daughterCoordinates
  convert h.comp hi using 1
  funext x i
  obtain ⟨z, rfl⟩ := daughterCoordinates.surjective x
  simp [daughterRightCompact, daughterCoordinates_apply, T, mul_assoc]

/-- Rotate all five node frames, then left translate to restore the fixed node. -/
def daughterCompactReanchor (k : Fin 5 → SpinRotation) (x : Fin 4 → LorentzSpin) :
    Fin 4 → LorentzSpin :=
  fun i => (includeSpinRotation (k 0))⁻¹ * (x i * includeSpinRotation (k i.succ))

theorem daughterCompactReanchor_position (k : Fin 5 → SpinRotation)
    (x : Fin 4 → LorentzSpin) (i : Fin 5) :
    daughterPosition (daughterCompactReanchor k x) i =
      (includeSpinRotation (k 0))⁻¹ * (daughterPosition x i * includeSpinRotation (k i)) := by
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [daughterPosition]
  · rfl

theorem daughterCompactReanchor_relative (k : Fin 5 → SpinRotation)
    (x : Fin 4 → LorentzSpin) (i j : Fin 5) :
    (daughterPosition (daughterCompactReanchor k x) i)⁻¹ *
        daughterPosition (daughterCompactReanchor k x) j =
      (daughterPosition x i * includeSpinRotation (k i))⁻¹ *
        (daughterPosition x j * includeSpinRotation (k j)) := by
  rw [daughterCompactReanchor_position, daughterCompactReanchor_position]
  group

theorem daughterCompactReanchor_measurePreserving (k : Fin 5 → SpinRotation) :
    MeasurePreserving (daughterCompactReanchor k) daughterGroupVolume daughterGroupVolume := by
  let T : (Fin 4 → LorentzSpin) → (Fin 4 → LorentzSpin) :=
    fun x i => (includeSpinRotation (k 0))⁻¹ * x i
  have hT : MeasurePreserving T daughterGroupVolume daughterGroupVolume :=
    measurePreserving_pi _ _ (fun _ => measurePreserving_mul_left lorentzChartHaar _)
  exact hT.comp (daughterRightCompact_measurePreserving (fun i => k i.succ))

noncomputable def compactAllDaughterChange (n : DaughterSlot → ℕ) (k : Fin 5 → SpinRotation)
    (r v : DaughterMagneticIndex n) : ℂ :=
  ∏ e : DaughterWedge,
    physicalSpinAction (n e.val) (spinRotationDual (k e.val.1))
        (r e).1 (v e).1 *
      physicalSpinAction (n e.val) (spinRotationDual (k e.val.2))
        (r e).2 (v e).2

theorem magneticDaughterIntegrand_reanchor (n : DaughterSlot → ℕ) (ρ : DaughterSlot → ℝ)
    (k : Fin 5 → SpinRotation) (v : DaughterMagneticIndex n) (x : Fin 4 → LorentzSpin) :
    magneticDaughterIntegrand n ρ v (daughterCompactReanchor k x) =
      ∑ r : DaughterMagneticIndex n, magneticDaughterIntegrand n ρ r x *
        compactAllDaughterChange n k r v := by
  let W (e : DaughterWedge) (j : Fin (n e.val+1) × Fin (n e.val+1)) :=
    lorentzOutwardWedge (n e.val) (ρ e.val)
        ((daughterPosition x e.val.1)⁻¹ * daughterPosition x e.val.2) j.1 j.2 *
      (physicalSpinAction (n e.val) (spinRotationDual (k e.val.1))
          j.1 (v e).1 *
        physicalSpinAction (n e.val) (spinRotationDual (k e.val.2))
          j.2 (v e).2)
  calc
    _ = ∏ e, ∑ j, W e j := by
      unfold magneticDaughterIntegrand
      apply Finset.prod_congr rfl
      intro e _
      rw [daughterCompactReanchor_relative,
        lorentzOutwardWedge_relative_split, Fintype.sum_prod_type_right, Finset.sum_comm]
    _ = ∑ r : DaughterMagneticIndex n, ∏ e, W e (r e) := Fintype.prod_sum W
    _ = _ := by
      simp only [W, Finset.prod_mul_distrib, magneticDaughterIntegrand, compactAllDaughterChange]

theorem magneticDaughterAmplitude_allCompact (n : DaughterSlot → ℕ) (ρ : DaughterSlot → ℝ)
    (k : Fin 5 → SpinRotation) (v : DaughterMagneticIndex n) :
    magneticDaughterAmplitude n ρ v =
      ∑ r : DaughterMagneticIndex n, magneticDaughterAmplitude n ρ r *
        compactAllDaughterChange n k r v := by
  have h := daughterCompactReanchor_measurePreserving k
  have hm := (magneticDaughterIntegrand_measurable n ρ v).aestronglyMeasurable
    (μ := daughterGroupVolume)
  have heq := integral_map h.measurable.aemeasurable (h.map_eq.symm ▸ hm)
  rw [h.map_eq] at heq
  unfold magneticDaughterAmplitude
  rw [heq]
  simp_rw [magneticDaughterIntegrand_reanchor]
  rw [integral_finset_sum _ (fun r _ => (magneticDaughterIntegrand_integrable n ρ r).mul_const _)]
  simp_rw [integral_mul_const]

noncomputable def compactDaughterChange (n : DaughterSlot → ℕ) (k : DaughterRotation)
    (r v : DaughterMagneticIndex n) : ℂ :=
  compactAllDaughterChange n (daughterCompactPosition k) r v

theorem magneticDaughterAmplitude_rightCompact (n : DaughterSlot → ℕ) (ρ : DaughterSlot → ℝ)
    (k : DaughterRotation) (v : DaughterMagneticIndex n) :
    magneticDaughterAmplitude n ρ v =
      ∑ r : DaughterMagneticIndex n, magneticDaughterAmplitude n ρ r *
        compactDaughterChange n k r v :=
  magneticDaughterAmplitude_allCompact n ρ (daughterCompactPosition k) v

theorem compactDaughterChange_integrable (n : DaughterSlot → ℕ)
    (r v : DaughterMagneticIndex n) :
    Integrable (fun k => compactDaughterChange n k r v) daughterRotationVolume := by
  have hp (i : Fin 5) : Continuous (fun k : DaughterRotation => daughterCompactPosition k i) := by
    refine Fin.cases ?_ (fun j => ?_) i
    · exact continuous_const
    · exact continuous_apply j
  have hd (i : Fin 5) : Continuous (fun k : DaughterRotation =>
      spinRotationDual (daughterCompactPosition k i)) := by
    apply continuous_induced_rng.2
    simp only [Function.comp_def, spinRotationDual_val]
    refine continuous_pi (fun a => continuous_pi (fun b => ?_))
    have hentry : Continuous (fun g : SpinRotation => g.val a b) :=
      (continuous_apply b).comp ((continuous_apply a).comp continuous_subtype_val)
    exact Complex.continuous_conj.comp (hentry.comp (hp i))
  refine Continuous.integrable_of_hasCompactSupport ?_ (HasCompactSupport.of_compactSpace _)
  unfold compactDaughterChange compactAllDaughterChange
  apply continuous_finset_prod
  intro e _
  exact ((physicalSpinAction_continuous _ _ _).comp (hd e.val.1)).mul
    ((physicalSpinAction_continuous _ _ _).comp (hd e.val.2))

noncomputable def averagedDaughterProjector (n : DaughterSlot → ℕ)
    (r v : DaughterMagneticIndex n) : ℂ :=
  ∫ k, compactDaughterChange n k r v ∂daughterRotationVolume

theorem magneticDaughterAmplitude_average (n : DaughterSlot → ℕ) (ρ : DaughterSlot → ℝ)
    (v : DaughterMagneticIndex n) :
    magneticDaughterAmplitude n ρ v =
      ∑ r : DaughterMagneticIndex n, magneticDaughterAmplitude n ρ r *
        averagedDaughterProjector n r v := by
  calc
    _ = ∫ _ : DaughterRotation, magneticDaughterAmplitude n ρ v ∂daughterRotationVolume := by simp
    _ = ∫ k, ∑ r : DaughterMagneticIndex n, magneticDaughterAmplitude n ρ r *
          compactDaughterChange n k r v ∂daughterRotationVolume := by
      apply integral_congr_ae
      exact ae_of_all _ (fun k => magneticDaughterAmplitude_rightCompact n ρ k v)
    _ = _ := by
      rw [integral_finset_sum _ (fun r _ => (compactDaughterChange_integrable n r v).const_mul _)]
      simp_rw [integral_const_mul, averagedDaughterProjector]

end SpinSummability.GrowingCut
