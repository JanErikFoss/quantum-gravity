import GrowingCutShortIntegral
import Mathlib.MeasureTheory.Group.Prod

/-!
# Integrating the short path of a daughter

Removing the closing edge of an active triangle or square leaves a
path. Its short-edge factors can be integrated successively without
any independence assumption on the absolute group coordinates.
-/
namespace SpinSummability.GrowingCut
open MeasureTheory Set
open scoped ENNReal

section Path
variable {G : Type*} [Group G] [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G]

noncomputable def relativePathProduct :
    (m : ℕ) → (Fin m → G → ℝ≥0∞) → G → (Fin m → G) → ℝ≥0∞
  | 0, _, _, _ => 1
  | m + 1, f, root, x =>
      f 0 (root⁻¹ * x 0) * relativePathProduct m (fun i => f i.succ) (x 0) (fun i => x i.succ)

theorem relativePathProduct_measurable (m : ℕ) (f : Fin m → G → ℝ≥0∞)
    (hf : ∀ i, Measurable (f i)) :
    Measurable (fun p : G × (Fin m → G) => relativePathProduct m f p.1 p.2) := by
  induction m with
  | zero => exact measurable_const
  | succ m ih =>
    have h0 : Measurable (fun p : G × (Fin (m + 1) → G) => p.2 0) :=
      (measurable_pi_apply 0).comp measurable_snd
    have ht : Measurable (fun p : G × (Fin (m + 1) → G) =>
        (p.2 0, fun i : Fin m => p.2 i.succ)) :=
      h0.prodMk (measurable_pi_iff.mpr fun i => (measurable_pi_apply i.succ).comp measurable_snd)
    exact ((hf 0).comp (measurable_fst.inv.mul h0)).mul ((ih _ fun i => hf i.succ).comp ht)

/-- Exact Tonelli factorization in path-relative Haar coordinates. -/
theorem relativePathProduct_lintegral (μ : Measure G) [SigmaFinite μ] [Measure.IsMulLeftInvariant μ]
    (m : ℕ) (f : Fin m → G → ℝ≥0∞) (hf : ∀ i, Measurable (f i)) (root : G) :
    (∫⁻ x, relativePathProduct m f root x ∂Measure.pi (fun _ : Fin m => μ)) =
      ∏ i, ∫⁻ g, f i g ∂μ := by
  induction m generalizing root with
  | zero =>
    simp [relativePathProduct]
  | succ m ih =>
    let E := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => G) 0
    have hE : MeasurePreserving E (Measure.pi fun _ : Fin (m + 1) => μ)
        (μ.prod (Measure.pi fun _ : Fin m => μ)) :=
      measurePreserving_piFinSuccAbove (fun _ => μ) 0
    have hmove :
        (∫⁻ x, relativePathProduct (m + 1) f root x ∂Measure.pi (fun _ : Fin (m + 1) => μ)) =
          ∫⁻ p, relativePathProduct (m + 1) f root (E.symm p)
            ∂(μ.prod (Measure.pi fun _ : Fin m => μ)) :=
      ((hE.symm E).lintegral_comp_emb E.symm.measurableEmbedding
        (relativePathProduct (m + 1) f root)).symm
    let F (p : G × (Fin m → G)) :=
      f 0 (root⁻¹ * p.1) * relativePathProduct m (fun i => f i.succ) p.1 p.2
    have hF : Measurable F :=
      ((hf 0).comp ((measurable_const_mul root⁻¹).comp measurable_fst)).mul
        (relativePathProduct_measurable m _ (fun i => hf i.succ))
    have he (p : G × (Fin m → G)) : relativePathProduct (m + 1) f root (E.symm p) = F p := by
      simp [relativePathProduct, E, F]
    rw [hmove]
    simp_rw [he]
    rw [lintegral_prod _ hF.aemeasurable, Fin.prod_univ_succ]
    have hinner (g : G) :
        (∫⁻ y, F (g, y) ∂Measure.pi (fun _ : Fin m => μ)) =
          f 0 (root⁻¹ * g) * ∏ i : Fin m, ∫⁻ t, f i.succ t ∂μ := by
      have htail : Measurable (relativePathProduct m (fun i => f i.succ) g) :=
        (relativePathProduct_measurable m _ (fun i => hf i.succ)).comp
          (measurable_const.prodMk measurable_id)
      exact (lintegral_const_mul _ htail).trans (congrArg (fun c => f 0 (root⁻¹ * g) * c) (ih _ (fun i => hf i.succ) g))
    simp_rw [hinner]
    have hhead : Measurable (fun g : G => f 0 (root⁻¹ * g)) :=
      (hf 0).comp (measurable_const_mul root⁻¹)
    rw [lintegral_mul_const _ hhead]
    exact congrArg (fun c => c * ∏ i : Fin m, ∫⁻ t, f i.succ t ∂μ)
      ((measurePreserving_mul_left μ root⁻¹).lintegral_comp (hf 0))

end Path

noncomputable def physicalShortEdge (γ R : ℝ) (n : ℕ) (u v : Spinor) :
    LorentzSpin → ℝ≥0∞ :=
  (shortRapidityBall R).indicator fun g =>
    ENNReal.ofReal ‖coherentLorentzWedge n (γ * n / 2) g u v‖

theorem physicalShortEdge_measurable (γ R : ℝ) (n : ℕ) (u v : Spinor) :
    Measurable (physicalShortEdge γ R n u v) := by
  let F : LorentzSpin → ℝ≥0∞ := fun g =>
    ENNReal.ofReal ‖coherentLorentzWedge n (γ * n / 2) g u v‖
  have hp : Measurable (fun g : LorentzSpin => (g, (u, v))) :=
    measurable_id.prodMk measurable_const
  have hF : Measurable F := ENNReal.measurable_ofReal.comp
    ((coherentLorentzWedge_joint_measurable n (γ * n / 2)).comp hp).norm
  change Measurable ((shortRapidityBall R).indicator F)
  exact hF.indicator (shortRapidityBall_measurable R)

set_option maxHeartbeats 600000 in
/-- The physical short-path integration, including the paths of lengths
two and three in the active triangle and square respectively. -/
theorem physicalShortPath_lintegral_le (γ R η : ℝ) (hη : 0 < η) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ (m : ℕ) (n : Fin m → ℕ) (u v : Fin m → Spinor),
      (∀ i, 0 < n i) → (∀ i, spinorSize (u i) = 1) → (∀ i, spinorSize (v i) = 1) →
      ∀ root : LorentzSpin,
      (∫⁻ x, relativePathProduct m (fun i => physicalShortEdge γ R (n i) (u i) (v i)) root x
        ∂Measure.pi (fun _ : Fin m => lorentzChartHaar)) ≤
        ∏ i, C * ENNReal.ofReal (((n i : ℝ) + 2) ^ (-2 + 4 * η)) := by
  obtain ⟨C, hC, hc⟩ := coherentLorentzWedge_short_relative_lintegral γ R η hη
  refine ⟨C, hC, ?_⟩
  intro m n u v hn hu hv root
  let f (i : Fin m) := physicalShortEdge γ R (n i) (u i) (v i)
  have hf (i : Fin m) : Measurable (f i) :=
    physicalShortEdge_measurable γ R (n i) (u i) (v i)
  change (∫⁻ x, relativePathProduct m f root x ∂Measure.pi (fun _ : Fin m => lorentzChartHaar)) ≤ _
  rw [relativePathProduct_lintegral lorentzChartHaar m f hf root]
  apply Finset.prod_le_prod'
  intro i _
  dsimp only [f, physicalShortEdge]
  rw [lintegral_indicator (shortRapidityBall_measurable R)]
  simpa [shortRapidityBall] using hc (n i) (hn i) 1 (u i) (v i) (hu i) (hv i)

/-- Attach an arbitrary nonnegative radial weight at the root, with
no boundedness assumption on the root. The left side is over the
original four group coordinates when the path has three edges. -/
theorem relativePathProduct_withRoot_lintegral {G : Type*}
    [Group G] [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G]
    (μ : Measure G) [SigmaFinite μ] [Measure.IsMulLeftInvariant μ]
    (m : ℕ) (f : Fin m → G → ℝ≥0∞) (hf : ∀ i, Measurable (f i))
    (w : G → ℝ≥0∞) (hw : Measurable w) :
    (∫⁻ x, w (x 0) * relativePathProduct m f (x 0) (fun i => x i.succ)
      ∂Measure.pi (fun _ : Fin (m + 1) => μ)) =
    (∫⁻ g, w g ∂μ) * ∏ i, ∫⁻ g, f i g ∂μ := by
  let E := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => G) 0
  have hE : MeasurePreserving E (Measure.pi fun _ : Fin (m + 1) => μ)
      (μ.prod (Measure.pi fun _ : Fin m => μ)) :=
    measurePreserving_piFinSuccAbove (fun _ => μ) 0
  let F (p : G × (Fin m → G)) := w p.1 * relativePathProduct m f p.1 p.2
  have hF : Measurable F := (hw.comp measurable_fst).mul (relativePathProduct_measurable m f hf)
  have he : (fun x : Fin (m + 1) → G =>
      w (x 0) * relativePathProduct m f (x 0) (fun i => x i.succ)) = F ∘ E := by
    funext x
    simp [F, E]
    rfl
  rw [he]
  change (∫⁻ x, F (E x) ∂Measure.pi (fun _ : Fin (m + 1) => μ)) = _
  rw [hE.lintegral_comp hF, lintegral_prod _ hF.aemeasurable]
  have hinner (g : G) :
      (∫⁻ y, F (g, y) ∂Measure.pi (fun _ : Fin m => μ)) =
        w g * ∏ i, ∫⁻ t, f i t ∂μ := by
    have htail : Measurable (relativePathProduct m f g) :=
      (relativePathProduct_measurable m f hf).comp (measurable_const.prodMk measurable_id)
    change (∫⁻ y, w g * relativePathProduct m f g y ∂Measure.pi (fun _ : Fin m => μ)) = _
    rw [lintegral_const_mul _ htail, relativePathProduct_lintegral μ m f hf g]
  simp_rw [hinner]
  exact lintegral_mul_const _ hw

end SpinSummability.GrowingCut
