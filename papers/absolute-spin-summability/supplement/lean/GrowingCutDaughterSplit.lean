import GrowingCutHaar
import GrowingCutDaughter

/-! Splitting the actual four group variables into four upper-half-space
positions and four independent compact rotations without altering Haar. -/
namespace SpinSummability.GrowingCut

open MeasureTheory Set
open scoped ENNReal

theorem lintegral_fin_coordinate_prod {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [SigmaFinite μ] (n : ℕ) (f : Fin n → X → ℝ≥0∞)
    (hf : ∀ i, Measurable (f i)) :
    (∫⁻ x : Fin n → X, ∏ i, f i (x i) ∂(Measure.pi fun _ : Fin n => μ)) =
      ∏ i, ∫⁻ x, f i x ∂μ := by
  induction n with
  | zero =>
      simp only [Finset.univ_eq_empty,Finset.prod_empty,lintegral_const,
        Measure.pi_empty_univ,one_mul]
  | succ n ih =>
      let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => X) 0).symm
      have he : MeasurePreserving e (μ.prod (Measure.pi fun _ : Fin n => μ))
          (Measure.pi fun _ : Fin (n+1) => μ) :=
        (measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => μ) 0).symm e.symm
      have hchange := he.lintegral_comp_emb e.measurableEmbedding
        (fun x : Fin (n+1) → X => ∏ i, f i (x i))
      rw [← hchange]
      simp only [e,MeasurableEquiv.piFinSuccAbove_symm_apply,Fin.insertNthEquiv,
        Fin.prod_univ_succ,Fin.insertNth_zero,Fin.zero_succAbove,cast_eq]
      change (∫⁻ z : X × (Fin n → X), f 0 z.1 * ∏ i, f i.succ (z.2 i)
          ∂(μ.prod (Measure.pi fun _ : Fin n => μ))) = _
      have hg : Measurable (fun z : Fin n → X => ∏ i, f i.succ (z i)) :=
        Finset.measurable_prod _ fun i _ => (hf i.succ).comp (measurable_pi_apply i)
      calc
        _ = (∫⁻ x, f 0 x ∂μ) * (∫⁻ z : Fin n → X, ∏ i, f i.succ (z i)
            ∂(Measure.pi fun _ : Fin n => μ)) :=
          MeasureTheory.lintegral_prod_mul (hf 0).aemeasurable hg.aemeasurable
        _ = _ := congrArg ((∫⁻ x, f 0 x ∂μ) * ·) (ih (fun i => f i.succ) (fun i => hf i.succ))

private def arrayPair {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] (n : ℕ) :
    ((Fin n → X) × (Fin n → Y)) ≃ᵐ (Fin n → X × Y) where
  toFun z i := (z.1 i,z.2 i)
  invFun z := (fun i => (z i).1,fun i => (z i).2)
  left_inv z := by cases z; rfl
  right_inv z := by funext i; exact Prod.eta _
  measurable_toFun := measurable_pi_lambda _ fun i =>
    ((measurable_pi_apply i).comp measurable_fst).prodMk
      ((measurable_pi_apply i).comp measurable_snd)
  measurable_invFun := (measurable_pi_lambda _ fun i => measurable_fst.comp (measurable_pi_apply i)).prodMk
    (measurable_pi_lambda _ fun i => measurable_snd.comp (measurable_pi_apply i))

private theorem arrayPair_measurePreserving {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [SigmaFinite μ] [SigmaFinite ν] (n : ℕ) :
    MeasurePreserving (arrayPair n)
      ((Measure.pi fun _ : Fin n => μ).prod (Measure.pi fun _ : Fin n => ν))
      (Measure.pi fun _ : Fin n => μ.prod ν) := by
  refine ⟨(arrayPair n).measurable,Eq.symm (Measure.pi_eq ?_)⟩
  intro s hs
  have hA : MeasurableSet ((arrayPair n) ⁻¹' (Set.pi univ s)) :=
    (arrayPair n).measurable (MeasurableSet.univ_pi hs)
  rw [Measure.map_apply (arrayPair n).measurable (MeasurableSet.univ_pi hs),
    Measure.prod_apply hA]
  have hpre (x : Fin n → X) :
      (fun y : Fin n → Y => (x,y)) ⁻¹' ((arrayPair n) ⁻¹' Set.pi univ s) =
        Set.pi univ (fun i => (fun y : Y => (x i,y)) ⁻¹' s i) := by
    ext z
    rfl
  simp_rw [hpre,Measure.pi_pi]
  rw [lintegral_fin_coordinate_prod μ n _
    (fun i => measurable_measure_prodMk_left (hs i))]
  simp_rw [Measure.prod_apply (hs _)]

private def arrayMeasurableEquiv {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (n : ℕ) (e : X ≃ᵐ Y) : (Fin n → X) ≃ᵐ (Fin n → Y) where
  toFun z i := e (z i)
  invFun z i := e.symm (z i)
  left_inv z := by funext i; simp
  right_inv z := by funext i; simp
  measurable_toFun := measurable_pi_lambda _ fun i => e.measurable.comp (measurable_pi_apply i)
  measurable_invFun := measurable_pi_lambda _ fun i => e.symm.measurable.comp (measurable_pi_apply i)

private theorem arrayMeasurableEquiv_measurePreserving {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [SigmaFinite μ] [SigmaFinite ν]
    (n : ℕ) (e : X ≃ᵐ Y) (h : MeasurePreserving e μ ν) :
    MeasurePreserving (arrayMeasurableEquiv n e)
      (Measure.pi fun _ : Fin n => μ) (Measure.pi fun _ : Fin n => ν) := by
  refine ⟨(arrayMeasurableEquiv n e).measurable,Eq.symm (Measure.pi_eq ?_)⟩
  intro s hs
  have hpre : (arrayMeasurableEquiv n e) ⁻¹' Set.pi univ s =
      Set.pi univ (fun i => e ⁻¹' s i) := by ext z; rfl
  rw [Measure.map_apply (arrayMeasurableEquiv n e).measurable
    (MeasurableSet.univ_pi hs), hpre, Measure.pi_pi]
  apply Finset.prod_congr rfl
  intro i _
  rw [← Measure.map_apply e.measurable (hs i),h.map_eq]

/-- Split an arbitrary finite list of physical group coordinates into
their upper-half-space positions and independent compact rotations. -/
noncomputable def lorentzArrayCoordinates (n : ℕ) :
    ((Fin n → UpperPoint) × (Fin n → SpinRotation)) ≃ᵐ (Fin n → LorentzSpin) :=
  (arrayPair n).trans (arrayMeasurableEquiv n upperDecomp.symm)

theorem lorentzArrayCoordinates_apply (n : ℕ) (z : (Fin n → UpperPoint) × (Fin n → SpinRotation))
    (i : Fin n) :
    lorentzArrayCoordinates n z i =
      upperFrame (z.1 i).1 (z.1 i).2 * includeSpinRotation (z.2 i) := rfl

theorem lorentzArrayCoordinates_measurePreserving (n : ℕ) :
    MeasurePreserving (lorentzArrayCoordinates n)
      ((Measure.pi fun _ : Fin n => upperCandidateVolume).prod
        (Measure.pi fun _ : Fin n => spinRotationHaar))
      (Measure.pi fun _ : Fin n => lorentzChartHaar) := by
  have h : MeasurePreserving upperDecomp.symm (upperCandidateVolume.prod spinRotationHaar)
      lorentzChartHaar := ⟨upperDecomp.symm.measurable,rfl⟩
  exact (arrayMeasurableEquiv_measurePreserving _ _ n upperDecomp.symm h).comp
    (arrayPair_measurePreserving upperCandidateVolume spinRotationHaar n)

abbrev DaughterBase := Fin 4 → UpperPoint
abbrev DaughterRotation := Fin 4 → SpinRotation

noncomputable def daughterBaseVolume : Measure DaughterBase :=
  Measure.pi fun _ : Fin 4 => upperCandidateVolume

noncomputable def daughterRotationVolume : Measure DaughterRotation :=
  Measure.pi fun _ : Fin 4 => spinRotationHaar

noncomputable def daughterGroupVolume : Measure (Fin 4 → LorentzSpin) :=
  Measure.pi fun _ : Fin 4 => lorentzChartHaar

instance daughterBaseVolume_sigmaFinite : SigmaFinite daughterBaseVolume := by
  unfold daughterBaseVolume
  infer_instance

instance daughterRotationVolume_probability : IsProbabilityMeasure daughterRotationVolume := by
  unfold daughterRotationVolume
  infer_instance

noncomputable def daughterCoordinates : (DaughterBase × DaughterRotation) ≃ᵐ
    (Fin 4 → LorentzSpin) :=
  (arrayPair 4).trans (arrayMeasurableEquiv 4 upperDecomp.symm)

theorem daughterCoordinates_apply (z : DaughterBase × DaughterRotation) (i : Fin 4) :
    daughterCoordinates z i =
      upperFrame (z.1 i).1 (z.1 i).2 * includeSpinRotation (z.2 i) := rfl

theorem daughterCoordinates_measurePreserving :
    MeasurePreserving daughterCoordinates (daughterBaseVolume.prod daughterRotationVolume)
      daughterGroupVolume := by
  have h : MeasurePreserving upperDecomp.symm (upperCandidateVolume.prod spinRotationHaar)
      lorentzChartHaar := ⟨upperDecomp.symm.measurable,rfl⟩
  exact (arrayMeasurableEquiv_measurePreserving _ _ 4 upperDecomp.symm h).comp
    (arrayPair_measurePreserving upperCandidateVolume spinRotationHaar 4)

noncomputable def daughterBasePosition (x : DaughterBase) (i : Fin 5) : LorentzSpin :=
  Fin.cases 1 (fun j => upperFrame (x j).1 (x j).2) i

def daughterCompactPosition (k : DaughterRotation) (i : Fin 5) : SpinRotation :=
  Fin.cases 1 k i

theorem daughterPosition_split (x : DaughterBase) (k : DaughterRotation) (i : Fin 5) :
    daughterPosition (daughterCoordinates (x,k)) i =
      daughterBasePosition x i * includeSpinRotation (daughterCompactPosition k i) := by
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [daughterPosition,daughterBasePosition,daughterCompactPosition]
  · exact daughterCoordinates_apply (x,k) j

noncomputable def daughterBaseRadial (a : ℝ) (x : DaughterBase) : ℝ :=
  completeRadialKernel a
    (fun i j => relativeRapidity (daughterBasePosition x i) (daughterBasePosition x j))

theorem physicalDaughterRadial_split (a : ℝ) (x : DaughterBase) (k : DaughterRotation) :
    physicalDaughterRadial a (daughterCoordinates (x,k)) = daughterBaseRadial a x := by
  unfold physicalDaughterRadial daughterBaseRadial
  simp_rw [daughterPosition_split,relativeRapidity_right_compact]

theorem daughterBaseRadial_integrable {a : ℝ} (ha : 4/5 < a) :
    Integrable (daughterBaseRadial a) daughterBaseVolume := by
  have hi : Integrable (physicalDaughterRadial a) daughterGroupVolume :=
    lorentz_gaugeFixed_radial_integrable lorentzChartHaar a
      (upperCandidate_origin_integrable spinRotationHaar (5*a/2) (by linarith))
  have hcomp := (daughterCoordinates_measurePreserving.integrable_comp_emb
    daughterCoordinates.measurableEmbedding).mpr hi
  have hs : Integrable (fun z : DaughterBase × DaughterRotation => daughterBaseRadial a z.1)
      (daughterBaseVolume.prod daughterRotationVolume) := by
    apply hcomp.congr
    exact ae_of_all _ fun z => physicalDaughterRadial_split a z.1 z.2
  exact (integrable_prod_iff (by
    have hm : Measurable (fun z : DaughterBase × DaughterRotation => daughterBaseRadial a z.1) := by
      unfold daughterBaseRadial completeRadialKernel
      have hp (i : Fin 5) : Measurable (fun z : DaughterBase × DaughterRotation =>
          daughterBasePosition z.1 i) := by
        refine Fin.cases ?_ (fun j => ?_) i
        · exact measurable_const
        · exact upperFrame_measurable.comp ((measurable_pi_apply j).comp measurable_fst)
      exact (measurable_const.mul (Finset.measurable_sum _ fun i _ =>
        Finset.measurable_sum _ fun j _ =>
          relativeRapidity_measurable.comp ((hp i).prodMk (hp j)))).exp
    exact hm.aestronglyMeasurable)).mp hs |>.2.congr
      (ae_of_all _ fun x => by
        change (∫ _ : DaughterRotation, ‖daughterBaseRadial a x‖ ∂daughterRotationVolume) =
          daughterBaseRadial a x
        rw [integral_const,Measure.real,measure_univ,ENNReal.toReal_one,one_smul]
        apply Real.norm_of_nonneg
        exact Real.exp_nonneg _)

end SpinSummability.GrowingCut
