import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Measure.Prod

/-! Averaging an orbit with Haar probability equals any invariant
probability on a transitive space. -/
namespace SpinSummability.GrowingCut

open Set MeasureTheory
open scoped ENNReal

theorem orbitMeasure_eq_of_transitive {G X : Type*} [Group G]
    [MeasurableSpace G] [MeasurableMul G] [MeasurableSpace X] [MulAction G X]
    (μ : Measure G) (ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    [Measure.IsMulRightInvariant μ]
    (hmeas : Measurable (fun w : G × X => w.1 • w.2))
    (hinv : ∀ g : G, Measure.map (fun x : X => g • x) ν = ν)
    (x₀ : X) (htrans : ∀ x : X, ∃ g : G, g • x₀ = x) :
    Measure.map (fun g : G => g • x₀) μ = ν := by
  have hmx (x : X) : Measurable (fun g : G => g • x) :=
    hmeas.comp (measurable_id.prodMk measurable_const)
  have hmg (g : G) : Measurable (fun x : X => g • x) :=
    hmeas.comp (measurable_const.prodMk measurable_id)
  have hconst (x : X) :
      Measure.map (fun g : G => g • x) μ = Measure.map (fun g : G => g • x₀) μ := by
    obtain ⟨g, rfl⟩ := htrans x
    simp_rw [← mul_smul]
    change Measure.map ((fun h : G => h • x₀) ∘ (fun h : G => h*g)) μ = _
    rw [← Measure.map_map (hmx x₀) (measurable_mul_const g), map_mul_right_eq_self]
  have htest (f : X → ℝ≥0∞) (hf : Measurable f) :
      (∫⁻ x, f x ∂ν) = ∫⁻ x, f x ∂Measure.map (fun g : G => g • x₀) μ := by
    let F := fun w : G × X => f (w.1 • w.2)
    have hF : Measurable F := hf.comp hmeas
    have hin (g : G) : (∫⁻ x, F (g,x) ∂ν) = ∫⁻ x, f x ∂ν := by
      change (∫⁻ x, f (g • x) ∂ν) = _
      rw [← lintegral_map hf (hmg g), hinv]
    have hout (x : X) : (∫⁻ g, F (g,x) ∂μ) =
        ∫⁻ x, f x ∂Measure.map (fun g : G => g • x₀) μ := by
      change (∫⁻ g, f (g • x) ∂μ) = _
      rw [← lintegral_map hf (hmx x), hconst]
    calc
      _ = ∫⁻ g, ∫⁻ x, F (g,x) ∂ν ∂μ := by
        simp_rw [hin]
        simp
      _ = ∫⁻ w, F w ∂(μ.prod ν) := (lintegral_prod _ hF.aemeasurable).symm
      _ = ∫⁻ x, ∫⁻ g, F (g,x) ∂μ ∂ν := lintegral_prod_symm' _ hF
      _ = _ := by
        simp_rw [hout]
        simp
  ext s hs
  have h := htest (s.indicator (fun _ => (1 : ℝ≥0∞))) (measurable_const.indicator hs)
  simpa only [lintegral_indicator_const hs, one_mul] using h.symm

end SpinSummability.GrowingCut
