import Mathlib.Analysis.SpecialFunctions.Arcosh
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic

/-! The radial edge joining two directions in the long-link estimate.
The angular coordinate z is the squared sine of half the angle at the root. -/
namespace SpinSummability

open Real Set MeasureTheory

noncomputable def boostCosine (p q z : ℝ) : ℝ :=
  cosh (p - q) + 2 * z * sinh p * sinh q

theorem boostCosine_expansion (p q z : ℝ) :
    boostCosine p q z =
      z/2 * (exp (p+q) + exp (-(p+q))) +
      (1-z)/2 * (exp (p-q) + exp (q-p)) := by
  unfold boostCosine
  rw [cosh_eq, neg_sub, sinh_eq, sinh_eq]
  simp only [neg_add_rev, exp_add, exp_sub, div_eq_mul_inv, exp_neg]
  ring

theorem boostCosine_one_le {p q z : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hz : 0 ≤ z) :
    1 ≤ boostCosine p q z := by
  have h : 0 ≤ 2 * z * sinh p * sinh q :=
    mul_nonneg (mul_nonneg (by positivity) (sinh_nonneg_iff.mpr hp)) (sinh_nonneg_iff.mpr hq)
  exact (one_le_cosh (p-q)).trans (le_add_of_nonneg_right h)

noncomputable def oppositeRapidity (p q z : ℝ) : ℝ := arcosh (boostCosine p q z)

/-- Uniform long-edge estimate, with no upper bound on either root rapidity.
The hypothesis on d is the hyperbolic cosine law in polar coordinates. -/
theorem opposite_radial_angular_bound {p q z d a : ℝ}
    (hz : 0 < z) (hz₁ : z ≤ 1) (hd : 0 ≤ d) (ha : 0 ≤ a)
    (hcosh : cosh d = boostCosine p q z) :
    exp (-a*d) ≤ (2 : ℝ)^a * exp (-a*(p+q)) * z^(-a) := by
  have hlow : z * exp (p+q) / 2 ≤ cosh d := by
    rw [hcosh, boostCosine_expansion]
    have h₁ : 0 ≤ z/2 * exp (-(p+q)) := by positivity
    have h₂ : 0 ≤ (1-z)/2 * (exp (p-q) + exp (q-p)) :=
      mul_nonneg (div_nonneg (sub_nonneg.mpr hz₁) (by positivity)) (by positivity)
    linarith
  have hhigh : cosh d ≤ exp d := by
    rw [cosh_eq]
    linarith [exp_le_exp.mpr (show -d ≤ d by linarith)]
  have hdiv : exp (p+q-d) ≤ 2/z := by
    rw [exp_sub]
    apply (div_le_div_iff₀ (exp_pos d) hz).mpr
    nlinarith [hlow.trans hhigh]
  have hpow := rpow_le_rpow (exp_pos (p+q-d)).le hdiv ha
  rw [← exp_mul, div_rpow (by norm_num : (0 : ℝ) ≤ 2) hz.le, div_eq_mul_inv,
    ← rpow_neg hz.le] at hpow
  have h := mul_le_mul_of_nonneg_right hpow (exp_pos (-a*(p+q))).le
  rw [← exp_add] at h
  convert h using 1 <;> ring_nf

theorem oppositeRapidity_bound {p q z a : ℝ}
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hz : 0 < z) (hz₁ : z ≤ 1) (ha : 0 ≤ a) :
    exp (-a * oppositeRapidity p q z) ≤ (2 : ℝ)^a * exp (-a*(p+q)) * z^(-a) := by
  have h := boostCosine_one_le hp hq hz.le
  exact opposite_radial_angular_bound hz hz₁ (arcosh_nonneg h) ha (cosh_arcosh h)

theorem oppositeRapidity_continuousOn {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) :
    ContinuousOn (oppositeRapidity p q) (Ici 0) := by
  unfold oppositeRapidity arcosh
  have hcont : Continuous (boostCosine p q) := by unfold boostCosine; fun_prop
  have harg : Continuous (fun z => boostCosine p q z +
      √(boostCosine p q z ^ 2 - 1)) := by fun_prop
  exact harg.continuousOn.log (fun z hz => ne_of_gt
    (lt_of_lt_of_le zero_lt_one ((boostCosine_one_le hp hq hz).trans
      (le_add_of_nonneg_right (sqrt_nonneg _)))))

/-- Integrated angular gain at the axial cap, with both radial coordinates
unrestricted above. Volume is normalized in z = (1 - cos θ)/2. -/
theorem opposite_radial_centered_cap {p q a h : ℝ}
    (hp : 0 ≤ p) (hq : 0 ≤ q) (ha : 0 ≤ a) (ha₁ : a < 1)
    (hh : 0 ≤ h) (hh₁ : h ≤ 1) :
    (∫ z in 0..h, exp (-a * oppositeRapidity p q z)) ≤
      ((2 : ℝ)^a * exp (-a*(p+q))) * (h^(1-a)/(1-a)) := by
  let C := (2 : ℝ)^a * exp (-a*(p+q))
  have hc : ContinuousOn (fun z => exp (-a * oppositeRapidity p q z)) (Ici 0) :=
    continuous_exp.comp_continuousOn (continuousOn_const.mul (oppositeRapidity_continuousOn hp hq))
  have hrad : IntervalIntegrable (fun z => exp (-a * oppositeRapidity p q z)) volume 0 h :=
    (hc.mono (by simpa [uIcc_of_le hh] using (Icc_subset_Ici_self :
      (Icc 0 h) ⊆ Ici 0))).intervalIntegrable
  have hsing : IntervalIntegrable (fun z : ℝ => z ^ (-a)) volume 0 h :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  calc
    _ ≤ ∫ z in 0..h, C * z ^ (-a) :=
      intervalIntegral.integral_mono_on_of_le_Ioo hh hrad (hsing.const_mul C)
        (fun z hz => oppositeRapidity_bound hp hq hz.1 (hz.2.le.trans hh₁) ha)
    _ = _ := by
      rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by linarith))]
      rw [zero_rpow (by linarith : -a + 1 ≠ 0), sub_zero, add_comm (-a) 1, ← sub_eq_add_neg]

/-- An angular restriction produces a submeasure of the uniform polar
coordinate. Only the measure of the restriction is used here, so it
may approach or include the axial singularity. -/
theorem polar_power_on_restriction (ν : Measure ℝ) {h a : ℝ}
    (hν : ν ≤ volume.restrict (Ioc 0 1)) (hvol : ν univ ≤ ENNReal.ofReal h)
    (hh : 0 < h) (hh₁ : h ≤ 1) (ha : 0 ≤ a) (ha₁ : a < 1) :
    (∫ z, z^(-a) ∂ν) ≤ h^(1-a) / (1-a) + h^(1-a) := by
  let g := fun z : ℝ => z^(-a)
  let small := Ioc (0 : ℝ) h
  let gs := small.indicator g
  let uniform := (volume : Measure ℝ).restrict (Ioc 0 1)
  have hint : Integrable g uniform :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (0 : ℝ) ≤ 1)).mp
      (intervalIntegral.intervalIntegrable_rpow' (by linarith))
  have hs : MeasurableSet small := measurableSet_Ioc
  have his : Integrable gs uniform := hint.indicator hs
  have hpos (z : ℝ) : 0 ≤ gs z := by
    by_cases hz : z ∈ small
    · rw [show gs z = g z from indicator_of_mem hz _]
      exact rpow_nonneg hz.1.le _
    · exact (indicator_of_notMem hz g).symm ▸ le_rfl
  have hsubl : small ⊆ Ioc (0 : ℝ) 1 := fun _ hz => ⟨hz.1, hz.2.trans hh₁⟩
  have hgs : (∫ z, gs z ∂ν) ≤ h^(1-a)/(1-a) := by
    calc
      _ ≤ ∫ z, gs z ∂uniform := integral_mono_measure hν (ae_of_all _ hpos) his
      _ = _ := by
        rw [integral_indicator hs]
        change (∫ z, g z ∂uniform.restrict small) = _
        rw [show uniform.restrict small = volume.restrict small by
          rw [Measure.restrict_restrict hs, inter_eq_left.mpr hsubl]]
        rw [← intervalIntegral.integral_of_le hh.le]
        unfold g
        rw [integral_rpow (Or.inl (by linarith)), zero_rpow (by linarith : -a + 1 ≠ 0),
          sub_zero, add_comm (-a) 1, ← sub_eq_add_neg]
  letI : IsFiniteMeasure ν := ⟨lt_of_le_of_lt hvol ENNReal.ofReal_lt_top⟩
  have hc : Integrable (fun _ : ℝ => h^(-a)) ν := integrable_const _
  have hae : ∀ᵐ z ∂ν, z ∈ Ioc (0 : ℝ) 1 :=
    ae_mono hν (ae_restrict_mem measurableSet_Ioc)
  have hsplit : ∀ᵐ z ∂ν, g z ≤ gs z + h^(-a) := by
    filter_upwards [hae] with z hz
    by_cases hzh : z ≤ h
    · have hsmall : z ∈ small := ⟨hz.1, hzh⟩
      rw [show gs z = g z from indicator_of_mem hsmall _]
      exact le_add_of_nonneg_right (rpow_nonneg hh.le _)
    · rw [show gs z = 0 from indicator_of_notMem (fun hz' => hzh hz'.2) _,
        zero_add]
      exact rpow_le_rpow_of_nonpos hh (le_of_lt (not_le.mp hzh)) (neg_nonpos.mpr ha)
  have hmass : ν.real univ ≤ h := by
    simpa [Measure.real, ENNReal.toReal_ofReal hh.le] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top hvol
  have hconst : (∫ _ : ℝ, h^(-a) ∂ν) ≤ h^(1-a) := by
    rw [integral_const, smul_eq_mul, sub_eq_add_neg, rpow_add hh, rpow_one]
    exact mul_le_mul_of_nonneg_right hmass (rpow_nonneg hh.le _)
  calc
    _ ≤ ∫ z, gs z + h^(-a) ∂ν :=
      integral_mono_ae (hint.mono_measure hν) ((his.mono_measure hν).add hc) hsplit
    _ ≤ _ := by rw [integral_add (his.mono_measure hν) hc]; exact add_le_add hgs hconst

/-- The integrated opposite-edge bound for an arbitrary cap marginal.
Both root rapidities range over all nonnegative real values. -/
theorem opposite_radial_restriction (ν : Measure ℝ) {p q a h : ℝ}
    (hν : ν ≤ volume.restrict (Ioc 0 1)) (hvol : ν univ ≤ ENNReal.ofReal h)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hz : 0 < h) (hz₁ : h ≤ 1)
    (ha : 0 ≤ a) (ha₁ : a < 1) :
    (∫ z, exp (-a * oppositeRapidity p q z) ∂ν) ≤
      ((2 : ℝ)^a * exp (-a*(p+q))) * (h^(1-a)/(1-a) + h^(1-a)) := by
  let C := (2 : ℝ)^a * exp (-a*(p+q))
  have hC : 0 ≤ C := by positivity
  have hcont : ContinuousOn (fun z => exp (-a * oppositeRapidity p q z)) (Ici 0) :=
    continuous_exp.comp_continuousOn (continuousOn_const.mul (oppositeRapidity_continuousOn hp hq))
  have hinc : Icc (0 : ℝ) 1 ⊆ Ici 0 := Icc_subset_Ici_self
  have hf₀ : Integrable (fun z => exp (-a * oppositeRapidity p q z)) (volume.restrict (Ioc 0 1)) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (0 : ℝ) ≤ 1)).mp
      ((hcont.mono (by rwa [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)])).intervalIntegrable)
  have hg₀ : Integrable (fun z : ℝ => z^(-a)) (volume.restrict (Ioc 0 1)) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (0 : ℝ) ≤ 1)).mp
      (intervalIntegral.intervalIntegrable_rpow' (by linarith))
  have hf := hf₀.mono_measure hν
  have hg := hg₀.mono_measure hν
  have hae : ∀ᵐ z ∂ν, z ∈ Ioc (0 : ℝ) 1 :=
    ae_mono hν (ae_restrict_mem measurableSet_Ioc)
  calc
    _ ≤ ∫ z, C * z^(-a) ∂ν :=
      integral_mono_ae hf (hg.const_mul C)
        (hae.mono fun _ h => oppositeRapidity_bound hp hq h.1 h.2 ha)
    _ = C * (∫ z, z^(-a) ∂ν) := integral_const_mul _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left (polar_power_on_restriction ν hν hvol hz hz₁ ha ha₁) hC

noncomputable def rootRadial (b p : ℝ) : ℝ := exp (-b*p) * sinh p ^ 2

/-- Restricting the angular measure to a measurable cap cannot increase
its polar marginal, and preserves exactly the cap's mass. -/
theorem polar_marginal_restrict {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (z : Ω → ℝ) (hz : Measurable z)
    (huniform : Measure.map z μ = volume.restrict (Ioc 0 1))
    (S : Set Ω) :
    Measure.map z (μ.restrict S) ≤ volume.restrict (Ioc 0 1) ∧
      Measure.map z (μ.restrict S) univ = μ S := by
  constructor
  · rw [← huniform]
    exact Measure.map_mono (Measure.restrict_le_self) (by exact hz)
  · rw [Measure.map_apply hz MeasurableSet.univ, preimage_univ,
      Measure.restrict_apply_univ]

theorem rootRadial_le (b p : ℝ) (hp : 0 ≤ p) :
    rootRadial b p ≤ exp (-(b-2)*p) / 4 := by
  have hs : sinh p ≤ exp p / 2 := by rw [sinh_eq]; linarith [exp_pos (-p)]
  have hs' := pow_le_pow_left₀ (sinh_nonneg_iff.mpr hp) hs 2
  unfold rootRadial
  calc
    _ ≤ exp (-b*p) * (exp p / 2)^2 :=
      mul_le_mul_of_nonneg_left hs' (exp_pos _).le
    _ = _ := by
      rw [show -(b-2)*p = -b*p + (p+p) by ring, exp_add, exp_add]
      ring

/-- The angularly integrated density is absolutely integrable on the positive
rapidity quadrant, and its iterated integral has the indicated upper bound. -/
def HasRadialBound (F : ℝ → ℝ → ℝ) (bound : ℝ) : Prop :=
  Integrable (Function.uncurry F) ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 0))) ∧
    (∫ p in Ioi 0, ∫ q in Ioi 0, F p q) ≤ bound

theorem HasRadialBound.swap {F : ℝ → ℝ → ℝ} {bound : ℝ} (h : HasRadialBound F bound) :
    (∫ p in Ioi 0, ∫ q in Ioi 0, F p q) = ∫ q in Ioi 0, ∫ p in Ioi 0, F p q :=
  integral_integral_swap h.1

/-- Compare on the product measure first so that Fubini's hypothesis is supplied. -/
theorem radial_bound_of_envelope (F : ℝ → ℝ → ℝ)
    (hF : StronglyMeasurable (Function.uncurry F))
    {B s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (h : ∀ p > 0, ∀ q > 0, 0 ≤ F p q ∧ F p q ≤ B * exp (-s*p) * exp (-t*q)) :
    HasRadialBound F (B / s / t) := by
  let μ := (volume : Measure ℝ).restrict (Ioi 0)
  let G := fun w : ℝ × ℝ => (B * exp (-s*w.1)) * exp (-t*w.2)
  have hp := integrableOn_exp_mul_Ioi (a := -s) (by linarith) 0
  have hq := integrableOn_exp_mul_Ioi (a := -t) (by linarith) 0
  have hG : Integrable G (μ.prod μ) := (hp.const_mul B).mul_prod hq
  have hpos : ∀ᵐ w ∂μ.prod μ, w ∈ (Ioi (0 : ℝ)) ×ˢ Ioi 0 := by
    dsimp only [μ]
    rw [Measure.prod_restrict]
    exact ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioi)
  have hdom := hpos.mono fun w hw => h w.1 hw.1 w.2 hw.2
  have hi : Integrable (Function.uncurry F) (μ.prod μ) :=
    hG.mono' hF.aestronglyMeasurable (hdom.mono fun w hw => by
      simpa only [Function.uncurry, Real.norm_of_nonneg hw.1] using hw.2)
  refine ⟨hi, (integral_integral hi).le.trans ?_⟩
  calc
    _ ≤ ∫ w, G w ∂μ.prod μ := integral_mono_ae hi hG (hdom.mono fun _ hw => hw.2)
    _ = B / s / t := by
      dsimp only [G]
      rw [integral_prod_mul (fun p : ℝ => B * exp (-s*p)) (fun q : ℝ => exp (-t*q))]
      simp only [μ, integral_const_mul, integral_exp_mul_Ioi (by linarith : -s < 0),
        integral_exp_mul_Ioi (by linarith : -t < 0)]
      simp [div_eq_mul_inv]

theorem integrate_radial_envelope (F : ℝ → ℝ → ℝ)
    (hF : StronglyMeasurable (Function.uncurry F))
    {B s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (h : ∀ p > 0, ∀ q > 0, 0 ≤ F p q ∧ F p q ≤ B * exp (-s*p) * exp (-t*q)) :
    (∫ p in Ioi 0, ∫ q in Ioi 0, F p q) ≤ B / s / t :=
  (radial_bound_of_envelope F hF hs ht h).2

/-- Joint angular and radial bound for the two long links incident to a
root and their opposite edge. The hyperbolic radial Jacobians are included.
The restriction is described by the polar marginal of normalized angular
measure, with the half-sine squared coordinate as in the cosine law. -/
theorem joint_boost_radial_angular_bound (ν : Measure ℝ) {a b c h : ℝ}
    (hν : ν ≤ volume.restrict (Ioc 0 1)) (hvol : ν univ ≤ ENNReal.ofReal h)
    (hh : 0 < h) (hh₁ : h ≤ 1) (ha : 0 ≤ a) (ha₁ : a < 1)
    (hb : 2 < b+a) (hc : 2 < c+a) :
    HasRadialBound (fun p q => rootRadial b p * rootRadial c q * (∫ z, exp (-a * oppositeRapidity p q z) ∂ν))
      (((2 : ℝ)^a * (h^(1-a)/(1-a) + h^(1-a)) / 16) / (b+a-2) / (c+a-2)) := by
  let J := h^(1-a)/(1-a) + h^(1-a)
  let B := (2 : ℝ)^a * J / 16
  have hJ : 0 ≤ J := by
    dsimp [J]
    exact add_nonneg (div_nonneg (rpow_nonneg hh.le _) (sub_nonneg.mpr ha₁.le))
      (rpow_nonneg hh.le _)
  letI : IsFiniteMeasure ν := ⟨lt_of_le_of_lt hvol ENNReal.ofReal_lt_top⟩
  have hm : Measurable (fun w : (ℝ × ℝ) × ℝ =>
      exp (-a * oppositeRapidity w.1.1 w.1.2 w.2)) := by
    unfold oppositeRapidity boostCosine arcosh
    fun_prop
  have harg : StronglyMeasurable (fun w : ℝ × ℝ =>
      ∫ z, exp (-a * oppositeRapidity w.1 w.2 z) ∂ν) := hm.stronglyMeasurable.integral_prod_right'
  have hF : StronglyMeasurable (fun w : ℝ × ℝ =>
      rootRadial b w.1 * rootRadial c w.2 *
        (∫ z, exp (-a * oppositeRapidity w.1 w.2 z) ∂ν)) := by
    apply StronglyMeasurable.mul _ harg
    apply Continuous.stronglyMeasurable
    unfold rootRadial
    fun_prop
  apply radial_bound_of_envelope
    (fun p q => rootRadial b p * rootRadial c q * (∫ z, exp (-a * oppositeRapidity p q z) ∂ν))
    hF (by linarith : 0 < b+a-2) (by linarith : 0 < c+a-2)
  intro p hp q hq
  have hpR : 0 ≤ rootRadial b p := by unfold rootRadial; positivity
  have hqR : 0 ≤ rootRadial c q := by unfold rootRadial; positivity
  have hA : 0 ≤ (∫ z, exp (-a * oppositeRapidity p q z) ∂ν) :=
    integral_nonneg (fun _ => by positivity)
  refine ⟨mul_nonneg (mul_nonneg hpR hqR) hA, ?_⟩
  calc
    _ ≤ (exp (-(b-2)*p) / 4) * (exp (-(c-2)*q) / 4) *
          (((2 : ℝ)^a * exp (-a*(p+q))) * J) :=
      mul_le_mul
        (mul_le_mul (rootRadial_le b p hp.le) (rootRadial_le c q hq.le)
          hqR (by positivity))
        (opposite_radial_restriction ν hν hvol hp.le hq.le hh hh₁ ha ha₁) hA (by positivity)
    _ = _ := by
      rw [show -(b+a-2)*p = -(b-2)*p + -a*p by ring,
        show -(c+a-2)*q = -(c-2)*q + -a*q by ring,
        show -a*(p+q) = -a*p + -a*q by ring]
      simp only [exp_add]
      ring

theorem joint_boost_radial_angular (ν : Measure ℝ) {a b c h : ℝ}
    (hν : ν ≤ volume.restrict (Ioc 0 1)) (hvol : ν univ ≤ ENNReal.ofReal h)
    (hh : 0 < h) (hh₁ : h ≤ 1) (ha : 0 ≤ a) (ha₁ : a < 1)
    (hb : 2 < b+a) (hc : 2 < c+a) :
    (∫ p in Ioi 0, ∫ q in Ioi 0,
      rootRadial b p * rootRadial c q *
        (∫ z, exp (-a * oppositeRapidity p q z) ∂ν)) ≤
      ((2 : ℝ)^a * (h^(1-a)/(1-a) + h^(1-a)) / 16) / (b+a-2) / (c+a-2) :=
  (joint_boost_radial_angular_bound ν hν hvol hh hh₁ ha ha₁ hb hc).2

/-- Normalized angular area in polar coordinates (half-sine squared,
azimuth divided by 2π). The seam and the poles have zero area. -/
noncomputable def polarArea : Measure (ℝ × ℝ) :=
  (volume.restrict (Ioc 0 1)).prod (volume.restrict (Ioc 0 1))

theorem polarArea_first_marginal :
    polarArea.map Prod.fst = volume.restrict (Ioc 0 1) := by
  simp [polarArea, Real.volume_Ioc]

/-- The joint estimate in normalized polar coordinates for any measurable
angular restriction of area at most h, with no rapidity cutoff. -/
theorem joint_boost_on_polar_region_bound (S : Set (ℝ × ℝ)) {a b c h : ℝ}
    (hvol : polarArea S ≤ ENNReal.ofReal h)
    (hh : 0 < h) (hh₁ : h ≤ 1) (ha : 0 ≤ a) (ha₁ : a < 1)
    (hb : 2 < b+a) (hc : 2 < c+a) :
    HasRadialBound (fun p q => rootRadial b p * rootRadial c q *
      (∫ w in S, exp (-a * oppositeRapidity p q w.1) ∂polarArea))
      (((2 : ℝ)^a * (h^(1-a)/(1-a) + h^(1-a)) / 16) / (b+a-2) / (c+a-2)) := by
  obtain ⟨hdom, hm⟩ := polar_marginal_restrict polarArea Prod.fst measurable_fst
    polarArea_first_marginal S
  let ν := (polarArea.restrict S).map Prod.fst
  have hm' : ν univ ≤ ENNReal.ofReal h := hm ▸ hvol
  have heq (p q : ℝ) :
      (∫ w in S, exp (-a * oppositeRapidity p q w.1) ∂polarArea) =
      ∫ z, exp (-a * oppositeRapidity p q z) ∂ν := by
    have hf : Measurable (fun z => exp (-a * oppositeRapidity p q z)) := by
      unfold oppositeRapidity boostCosine arcosh
      fun_prop
    exact (integral_map measurable_fst.aemeasurable hf.aestronglyMeasurable).symm
  simp_rw [heq]
  exact joint_boost_radial_angular_bound ν hdom hm' hh hh₁ ha ha₁ hb hc

theorem joint_boost_on_polar_region (S : Set (ℝ × ℝ)) {a b c h : ℝ}
    (hvol : polarArea S ≤ ENNReal.ofReal h)
    (hh : 0 < h) (hh₁ : h ≤ 1) (ha : 0 ≤ a) (ha₁ : a < 1)
    (hb : 2 < b+a) (hc : 2 < c+a) :
    (∫ p in Ioi 0, ∫ q in Ioi 0,
      rootRadial b p * rootRadial c q *
        (∫ w in S, exp (-a * oppositeRapidity p q w.1) ∂polarArea)) ≤
      ((2 : ℝ)^a * (h^(1-a)/(1-a) + h^(1-a)) / 16) / (b+a-2) / (c+a-2) :=
  (joint_boost_on_polar_region_bound S hvol hh hh₁ ha ha₁ hb hc).2

end SpinSummability
