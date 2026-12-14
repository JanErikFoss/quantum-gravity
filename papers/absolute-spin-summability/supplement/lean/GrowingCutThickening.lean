import GrowingCutRadial
import Mathlib.Data.ENNReal.BigOperators
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic

/-! The collapsed radial comparison from the cut-ray proof, using a
nonzero volume of preimages for each collapsed configuration. -/
namespace SpinSummability.GrowingCut

open Set MeasureTheory

theorem collapsed_radial_bound {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [SigmaFinite μ] [SigmaFinite ν]
    (R : X × Y → ℝ) (C : X → ℝ) (fibers : X → Set Y) {v L : ℝ}
    (hv : 0 < v) (hL : 0 ≤ L)
    (hR : Integrable R (μ.prod ν)) (hR₀ : ∀ x y, 0 ≤ R (x,y))
    (hC : AEStronglyMeasurable C μ) (hC₀ : ∀ x, 0 ≤ C x)
    (hmeas : ∀ x, MeasurableSet (fibers x))
    (hfinite : ∀ x, ν (fibers x) ≠ ⊤)
    (hvol : ∀ x, v ≤ ν.real (fibers x))
    (hpoint : ∀ x y, y ∈ fibers x → C x ≤ L * R (x,y)) :
    Integrable C μ ∧ (∫ x, C x ∂μ) ≤ (L/v) * ∫ z, R z ∂(μ.prod ν) := by
  have hbase : Integrable (fun x => ∫ y, R (x,y) ∂ν) μ := hR.integral_prod_left
  have hdom : ∀ᵐ x ∂μ, C x ≤ (L/v)*(∫ y, R (x,y) ∂ν) := by
    filter_upwards [hR.prod_right_ae] with x hx
    have hs : Integrable (fun y => L * R (x,y)) ν := hx.const_mul L
    have hcap : v * C x ≤ L * ∫ y, R (x,y) ∂ν := calc
      _ ≤ ν.real (fibers x) * C x := mul_le_mul_of_nonneg_right (hvol x) (hC₀ x)
      _ = ∫ y in fibers x, C x ∂ν := by rw [setIntegral_const, smul_eq_mul]
      _ ≤ ∫ y in fibers x, L * R (x,y) ∂ν :=
        setIntegral_mono_on (integrableOn_const (hfinite x)) hs.integrableOn
          (hmeas x) (fun y hy => hpoint x y hy)
      _ ≤ ∫ y, L * R (x,y) ∂ν :=
        setIntegral_le_integral hs (ae_of_all _ (fun y => mul_nonneg hL (hR₀ x y)))
      _ = _ := integral_const_mul _ _
    have hh : C x * v ≤ L * ∫ y, R (x,y) ∂ν := by simpa [mul_comm v] using hcap
    calc
      _ ≤ (L * (∫ y, R (x,y) ∂ν)) / v := (le_div_iff₀ hv).mpr hh
      _ = _ := by ring
  have hB := hbase.const_mul (L/v)
  have hCi := hB.mono' hC (hdom.mono fun x hx => by
    simpa only [Real.norm_of_nonneg (hC₀ x)] using hx)
  refine ⟨hCi, ?_⟩
  rw [integral_prod _ hR, ← integral_const_mul]
  exact integral_mono_ae hCi hB hdom

/-- For a product of balls with the same positive finite volume, the
collapsed radial kernel is controlled by the original one. The displacement
hypothesis records which relative coordinates were thickened. -/
theorem collapsed_radial_kernel_of_ball_fibers {X Y ι : Type*}
    [MeasurableSpace X] [PseudoMetricSpace Y] [MeasurableSpace Y] [BorelSpace Y] [Fintype ι]
    (μ : Measure X) (ν : Measure Y) [SigmaFinite μ] [SigmaFinite ν]
    (collapsed : X → Fin 5 → Y) (full : X × (ι → Y) → Fin 5 → Y)
    (centers : X → ι → Y) (r : ℝ) {v a : ℝ} (hv : 0 < v) (ha : 0 ≤ a)
    (ε : Fin 5 → ℝ)
    (hs : ∀ c : Y, ν (Metric.ball c r) ≠ ⊤)
    (hvol : ∀ c : Y, ν.real (Metric.ball c r) = v)
    (hmove : ∀ x y, (∀ i, y i ∈ Metric.ball (centers x i) r) →
      ∀ j, dist (collapsed x j) (full (x,y) j) ≤ ε j)
    (hC : AEStronglyMeasurable (fun x => completeRadialKernel a
      (fun i j => dist (collapsed x i) (collapsed x j))) μ)
    (hR : Integrable (fun w => completeRadialKernel a (fun i j => dist (full w i) (full w j)))
      (μ.prod (Measure.pi fun _ : ι => ν))) :
    Integrable (fun x => completeRadialKernel a
      (fun i j => dist (collapsed x i) (collapsed x j))) μ ∧
      (∫ x, completeRadialKernel a (fun i j => dist (collapsed x i) (collapsed x j)) ∂μ) ≤
        (Real.exp (5*a*∑ j : Fin 5, ε j) / v^(Fintype.card ι)) *
        ∫ w, completeRadialKernel a (fun i j => dist (full w i) (full w j))
          ∂(μ.prod (Measure.pi fun _ : ι => ν)) := by
  let F : X → Set (ι → Y) := fun x => Set.univ.pi fun i => Metric.ball (centers x i) r
  apply collapsed_radial_bound μ (Measure.pi fun _ : ι => ν) _ _ F
    (pow_pos hv _) (Real.exp_nonneg _) hR
    (fun _ _ => Real.exp_nonneg _) hC (fun _ => Real.exp_nonneg _)
  · intro x
    exact MeasurableSet.univ_pi fun i => Metric.isOpen_ball.measurableSet
  · intro x
    unfold F
    rw [Measure.pi_pi]
    exact ENNReal.prod_ne_top (fun _ _ => hs _)
  · intro x
    apply le_of_eq
    unfold Measure.real F
    rw [Measure.pi_pi, ENNReal.toReal_prod]
    change v^(Fintype.card ι) = ∏ i : ι, ν.real (Metric.ball (centers x i) r)
    simp only [hvol, Finset.prod_const, Finset.card_univ]
  · intro x y hy
    exact completeRadialKernel_le_of_displacement ha (collapsed x) (full (x,y)) ε <|
      hmove x y (fun i => Set.mem_univ_pi.mp hy i)

end SpinSummability.GrowingCut
