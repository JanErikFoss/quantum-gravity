import GrowingCutRadial
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Tactic

/-! Conditional integration of the all-long daughter marking. Each active
node contributes one coherent endpoint factor in its own rotation. -/
namespace SpinSummability.GrowingCut

open MeasureTheory

theorem daughter_bound_of_rotation_factors {X Y ι : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [Fintype ι]
    (μ : Measure X) (ν : Measure Y) [SigmaFinite μ] [SigmaFinite ν]
    (A : X × (ι → Y) → ℂ) (R : X → ℝ) (H : X → ι → Y → ℝ) (B : ι → ℝ)
    (hA : Measurable A) (hR : Integrable R μ) (hR₀ : ∀ x, 0 ≤ R x)
    (hH : ∀ x i, Integrable (H x i) ν) (hH₀ : ∀ x i y, 0 ≤ H x i y)
    (hB : ∀ x i, (∫ y, H x i y ∂ν) ≤ B i)
    (hdom : ∀ x y, ‖A (x,y)‖ ≤ R x * ∏ i, H x i (y i)) :
    Integrable A (μ.prod (Measure.pi fun _ : ι => ν)) ∧
      (∫ z, ‖A z‖ ∂(μ.prod (Measure.pi fun _ : ι => ν))) ≤
        (∏ i, B i) * ∫ x, R x ∂μ := by
  let πν := Measure.pi fun _ : ι => ν
  have hsection (x : X) : Integrable (fun y => A (x,y)) πν :=
    ((Integrable.fintype_prod (hH x)).const_mul (R x)).mono'
      ((hA.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable)
      (ae_of_all _ (hdom x))
  have hbound (x : X) : (∫ y, ‖A (x,y)‖ ∂πν) ≤ (∏ i, B i) * R x := by
    calc
      _ ≤ ∫ y, R x * ∏ i, H x i (y i) ∂πν :=
        integral_mono (hsection x).norm
          ((Integrable.fintype_prod (hH x)).const_mul (R x)) (hdom x)
      _ = R x * ∏ i, ∫ y, H x i y ∂ν := by
        rw [integral_const_mul, integral_fintype_prod_eq_prod]
      _ ≤ _ := by
        rw [mul_comm (∏ i, B i)]
        apply mul_le_mul_of_nonneg_left _ (hR₀ x)
        exact Finset.prod_le_prod (fun i _ => integral_nonneg (hH₀ x i))
          (fun i _ => hB x i)
  have hnonneg (x : X) : 0 ≤ ∫ y, ‖A (x,y)‖ ∂πν :=
    integral_nonneg (fun _ => norm_nonneg _)
  have houter : Integrable (fun x => ∫ y, ‖A (x,y)‖ ∂πν) μ := by
    apply (hR.const_mul (∏ i, B i)).mono'
    · exact hA.norm.stronglyMeasurable.integral_prod_right.aestronglyMeasurable
    · exact ae_of_all _ fun x => by rw [Real.norm_of_nonneg (hnonneg x)]; exact hbound x
  have hi : Integrable A (μ.prod πν) :=
    (integrable_prod_iff hA.aestronglyMeasurable).mpr ⟨ae_of_all _ hsection, houter⟩
  refine ⟨hi, ?_⟩
  rw [integral_prod _ hi.norm, ← integral_const_mul]
  exact integral_mono houter (hR.const_mul _) hbound

/-- A uniform daughter bound once the pointwise long-wedge factorization
and the one-link radial integrals have been established. This conclusion
integrates all ten radial links and all selected rotation factors. -/
theorem gaugeFixed_daughter_bound_of_rotation_factors {X Y ι : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [Fintype ι]
    (μ : Measure X) (ν : Measure Y) [SigmaFinite μ] [SigmaFinite ν]
    (anchor : X) (d : X → X → ℝ) (a M C : ℝ)
    (hm : Measurable (Function.uncurry d))
    (hs : ∀ x y, d x y = d y x) (hd : ∀ x, d x x = 0)
    (hi : ∀ x, Integrable (fun y => Real.exp (-(5*a/2) * d x y)) μ)
    (hM : ∀ x, (∫ y, Real.exp (-(5*a/2) * d x y) ∂μ) = M) (hC : 0 ≤ C)
    (A : (Fin 4 → X) × (ι → Y) → ℂ) (H : (Fin 4 → X) → ι → Y → ℝ) (B : ι → ℝ)
    (hA : Measurable A)
    (hH : ∀ x i, Integrable (H x i) ν) (hH₀ : ∀ x i y, 0 ≤ H x i y)
    (hB : ∀ x i, (∫ y, H x i y ∂ν) ≤ B i)
    (hdom : ∀ x y, ‖A (x,y)‖ ≤
      (C * completeRadialKernel a (fun i j => d (Fin.cases anchor x i) (Fin.cases anchor x j))) *
        ∏ i, H x i (y i)) :
    Integrable A ((Measure.pi fun _ : Fin 4 => μ).prod (Measure.pi fun _ : ι => ν)) ∧
      (∫ z, ‖A z‖ ∂((Measure.pi fun _ : Fin 4 => μ).prod (Measure.pi fun _ : ι => ν))) ≤
        (∏ i, B i) *
          (C * ∫ x : Fin 4 → X, completeRadialKernel a
            (fun i j => d (Fin.cases anchor x i) (Fin.cases anchor x j))
            ∂(Measure.pi fun _ : Fin 4 => μ)) := by
  have hR := gaugeFixed_complete_integrable μ anchor d a M hm hs hd hi hM
  have h := daughter_bound_of_rotation_factors _ ν A _ H B hA (hR.const_mul C)
    (fun _ => mul_nonneg hC (Real.exp_nonneg _)) hH hH₀ hB hdom
  rw [integral_const_mul] at h
  exact h

end SpinSummability.GrowingCut
