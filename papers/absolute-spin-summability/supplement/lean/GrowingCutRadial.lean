import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic

/-! The complete daughter has ten radial links. Averaging the five star
majorants gives the same 5/2 edge exponent as averaging all spanning
trees, and each star integral can be evaluated by successive leaf
integration. -/
namespace SpinSummability.GrowingCut

open Real MeasureTheory

/-- On a symmetric zero-diagonal distance matrix the ordered sum is
twice the sum over unordered links. -/
noncomputable def completeRadialKernel (a : ℝ) (r : Fin 5 → Fin 5 → ℝ) : ℝ :=
  exp (-(a/2) * ∑ i : Fin 5, ∑ j : Fin 5, r i j)

noncomputable def starRadialKernel (a : ℝ) (r : Fin 5 → Fin 5 → ℝ) (i : Fin 5) : ℝ :=
  exp (-(5*a/2) * ∑ j : Fin 5, r i j)

/-- A pointwise bound by the arithmetic mean of five star kernels. -/
theorem completeRadialKernel_le_star_average (a : ℝ) (r : Fin 5 → Fin 5 → ℝ) :
    completeRadialKernel a r ≤ ∑ i : Fin 5, (1/5 : ℝ) * starRadialKernel a r i := by
  have h := Real.geom_mean_le_arith_mean_weighted Finset.univ
    (fun _ : Fin 5 => (1/5 : ℝ)) (starRadialKernel a r)
    (by intros; positivity) (by norm_num) (by intro i _; unfold starRadialKernel; positivity)
  convert h using 1
  unfold completeRadialKernel starRadialKernel
  simp_rw [← exp_mul]
  rw [← Real.exp_sum]
  congr 1
  calc
    _ = ∑ i : Fin 5, (-(a/2)) * ∑ j : Fin 5, r i j := by rw [Finset.mul_sum]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      ring

/-- Integrable star kernels give an integrable ten-link envelope. The measure
can carry rotations as well as rapidities. -/
theorem completeRadialKernel_integrable {X : Type*} [MeasurableSpace X]
    {μ : Measure X} (a : ℝ) (r : X → Fin 5 → Fin 5 → ℝ)
    (hr : ∀ i j, Measurable (fun x => r x i j))
    (hstar : ∀ i, Integrable (fun x => starRadialKernel a (r x) i) μ) :
    Integrable (fun x => completeRadialKernel a (r x)) μ := by
  have hdom : Integrable
      (fun x => ∑ i : Fin 5, (1/5 : ℝ) * starRadialKernel a (r x) i) μ :=
    integrable_finset_sum Finset.univ (fun i _ => (hstar i).const_mul _)
  apply hdom.mono'
  · unfold completeRadialKernel
    apply Measurable.aestronglyMeasurable
    exact (measurable_const.mul (Finset.measurable_sum _ (fun i _ =>
      Finset.measurable_sum _ (fun j _ => hr i j)))).exp
  · exact ae_of_all _ (fun x => by
      rw [Real.norm_of_nonneg (by unfold completeRadialKernel; positivity)]
      exact completeRadialKernel_le_star_average a (r x))

/-- Hyperbolic radial density after integrating the probability angular
measure. The constant sphere volume can be put back independently. -/
noncomputable def leafRadial (c t : ℝ) : ℝ :=
  exp (-c*t) * sinh t ^ 2

theorem leafRadial_integrable (c : ℝ) (hc : 2 < c) :
    IntegrableOn (leafRadial c) (Set.Ioi 0) := by
  have hint := integrableOn_exp_mul_Ioi (a := -(c-2)) (by linarith) 0
  exact (hint.div_const 4).mono' (by unfold leafRadial; fun_prop) (by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx' : 0 ≤ x := le_of_lt hx
    have hs : sinh x ≤ exp x / 2 := by rw [sinh_eq]; linarith [exp_nonneg (-x)]
    have hsin : 0 ≤ sinh x := by
      rw [sinh_eq]
      linarith [Real.exp_le_exp.mpr (show -x ≤ x by linarith)]
    have hm := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hsin hs 2) (exp_nonneg (-c*x))
    unfold leafRadial
    rw [Real.norm_of_nonneg (by positivity)]
    convert hm using 1
    rw [show -(c-2)*x = -c*x+x+x by ring, exp_add, exp_add]
    ring)

theorem rooted_star_radial_integrable (c : ℝ) (hc : 2 < c) :
    Integrable (fun x : Fin 4 → ℝ => ∏ i, leafRadial c (x i))
      (Measure.pi fun _ : Fin 4 => (volume : Measure ℝ).restrict (Set.Ioi 0)) :=
  Integrable.fintype_prod (fun _ => leafRadial_integrable c hc)

/-- Integrate a star whose center is free and whose fourth leaf is the
fixed gauge anchor. The hypothesis is the same one-link integral at
every center, as provided by an invariant hyperbolic volume. -/
theorem free_star_integrable {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [SigmaFinite μ] (anchor : X) (K : X → X → ℝ) (M : ℝ)
    (hm : Measurable (Function.uncurry K)) (hn : ∀ x y, 0 ≤ K x y)
    (hi : ∀ x, Integrable (K x) μ) (hM : ∀ x, (∫ y, K x y ∂μ) = M) :
    Integrable (fun z : X × (Fin 3 → X) => K anchor z.1 * ∏ i, K z.1 (z.2 i))
      (μ.prod (Measure.pi fun _ : Fin 3 => μ)) := by
  let ν := Measure.pi fun _ : Fin 3 => μ
  let F := fun z : X × (Fin 3 → X) => K anchor z.1 * ∏ i, K z.1 (z.2 i)
  have hF : Measurable F := by
    unfold F
    apply Measurable.mul
    · exact hm.comp (measurable_const.prodMk measurable_fst)
    · apply Finset.measurable_prod
      intro i _
      exact hm.comp (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd))
  apply (integrable_prod_iff hF.aestronglyMeasurable).mpr
  constructor
  · exact ae_of_all _ fun x =>
      (Integrable.fintype_prod (fun _ : Fin 3 => hi x)).const_mul (K anchor x)
  · have heq (x : X) : (∫ y, ‖F (x,y)‖ ∂ν) = K anchor x * M^3 := by
      simp only [F, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hn anchor x)]
      simp_rw [abs_of_nonneg (Finset.prod_nonneg (fun i _ => hn x _))]
      rw [integral_const_mul, integral_fintype_prod_eq_pow, hM]
      rfl
    change Integrable (fun x => ∫ y, ‖F (x,y)‖ ∂ν) μ
    simp_rw [heq]
    exact (hi anchor).mul_const _

/-- One gauge-fixed position and four free positions. The star with center at
the anchor separates directly. Each other center is handled by Fubini after
splitting its coordinate off from the other three free coordinates. -/
theorem gaugeFixed_star_integrable {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [SigmaFinite μ] (anchor : X) (K : X → X → ℝ) (M : ℝ)
    (hm : Measurable (Function.uncurry K)) (hn : ∀ x y, 0 ≤ K x y)
    (hs : ∀ x y, K x y = K y x) (hd : ∀ x, K x x = 1)
    (hi : ∀ x, Integrable (K x) μ) (hM : ∀ x, (∫ y, K x y ∂μ) = M)
    (center : Fin 5) :
    Integrable (fun x : Fin 4 → X =>
      ∏ j : Fin 5, K (Fin.cases anchor x center) (Fin.cases anchor x j))
      (Measure.pi fun _ : Fin 4 => μ) := by
  refine Fin.cases ?_ (fun i => ?_) center
  · simpa only [Fin.cases_zero, Fin.prod_univ_succ, Fin.cases_succ, hd, one_mul]
      using Integrable.fintype_prod (fun _ : Fin 4 => hi anchor)
  · have h := free_star_integrable μ anchor K M hm hn hi hM
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 4 => X) i
    have he := measurePreserving_piFinSuccAbove (fun _ : Fin 4 => μ) i
    have hcomp := (he.integrable_comp_emb e.measurableEmbedding).mpr h
    convert hcomp using 1
    ext x
    rw [Fin.prod_univ_succ]
    change K (x i) anchor * (∏ j : Fin 4, K (x i) (x j)) =
      K anchor (x i) * (∏ j : Fin 3, K (x i) (x (i.succAbove j)))
    rw [Fin.prod_univ_succAbove (fun j : Fin 4 => K (x i) (x j)) i,
      hd, one_mul, hs (x i) anchor]

/-- Noncompact radial integrability for a whole gauge-fixed daughter.
The two one-link hypotheses isolate the geometric normalization of the
underlying position space. In hyperbolic space they follow from polar
coordinates and invariance under changes of the center. -/
theorem gaugeFixed_complete_integrable {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [SigmaFinite μ] (anchor : X) (d : X → X → ℝ) (a M : ℝ)
    (hm : Measurable (Function.uncurry d))
    (hs : ∀ x y, d x y = d y x) (hd : ∀ x, d x x = 0)
    (hi : ∀ x, Integrable (fun y => exp (-(5*a/2) * d x y)) μ)
    (hM : ∀ x, (∫ y, exp (-(5*a/2) * d x y) ∂μ) = M) :
    Integrable (fun x : Fin 4 → X => completeRadialKernel a
      (fun i j => d (Fin.cases anchor x i) (Fin.cases anchor x j)))
      (Measure.pi fun _ : Fin 4 => μ) := by
  have hpos (i : Fin 5) : Measurable (fun x : Fin 4 → X => Fin.cases (motive := fun _ : Fin 5 => X) anchor x i) := by
    refine Fin.cases ?_ (fun j => ?_) i
    · exact measurable_const
    · exact measurable_pi_apply j
  apply completeRadialKernel_integrable
  · intro i j
    exact hm.comp ((hpos i).prodMk (hpos j))
  · intro i
    simp only [starRadialKernel, Finset.mul_sum, Real.exp_sum]
    exact gaugeFixed_star_integrable μ anchor (fun x y => exp (-(5*a/2) * d x y)) M
      (by
        change Measurable (fun w : X × X => exp (-(5*a/2) * Function.uncurry d w))
        exact (measurable_const.mul hm).exp)
      (fun _ _ => exp_nonneg _)
      (fun x y => by simp only [hs x y])
      (fun x => by simp only [hd, mul_zero, exp_zero]) hi hM i

/-- Moving each time normal by a bounded distance changes the complete radial
kernel by at most a uniform factor. This also applies when some of the
collapsed positions coincide. -/
theorem completeRadialKernel_le_of_displacement {X : Type*} [PseudoMetricSpace X]
    {a : ℝ} (ha : 0 ≤ a) (collapsed full : Fin 5 → X) (ε : Fin 5 → ℝ)
    (hε : ∀ i, dist (collapsed i) (full i) ≤ ε i) :
    completeRadialKernel a (fun i j => dist (collapsed i) (collapsed j)) ≤
      exp (5*a*∑ i : Fin 5, ε i) *
        completeRadialKernel a (fun i j => dist (full i) (full j)) := by
  have hpoint (i j : Fin 5) :
      dist (full i) (full j) ≤ ε i + dist (collapsed i) (collapsed j) + ε j := by
    have h1 := dist_triangle (full i) (collapsed i) (full j)
    have h2 := dist_triangle (collapsed i) (collapsed j) (full j)
    have h3 := hε i
    rw [dist_comm (collapsed i) (full i)] at h3
    linarith [hε j]
  have hsum : (∑ i : Fin 5, ∑ j : Fin 5, dist (full i) (full j)) ≤
      (∑ i : Fin 5, ∑ j : Fin 5, dist (collapsed i) (collapsed j)) +
        10 * ∑ i : Fin 5, ε i := by
    calc
      _ ≤ ∑ i : Fin 5, ∑ j : Fin 5, (ε i + dist (collapsed i) (collapsed j) + ε j) :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hpoint i j
      _ = _ := by
        simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, Nat.cast_ofNat]
        rw [← Finset.mul_sum]
        ring
  unfold completeRadialKernel
  rw [← exp_add]
  apply exp_le_exp.mpr
  have hh := mul_le_mul_of_nonneg_left hsum (show 0 ≤ a/2 by positivity)
  linarith

end SpinSummability.GrowingCut
