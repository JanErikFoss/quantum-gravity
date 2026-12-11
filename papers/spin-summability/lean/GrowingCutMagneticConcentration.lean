import GrowingCutMagneticWindow
import Mathlib.Probability.Moments.SubGaussian

/-! Hoeffding's lemma on one two-point variable and a finite
binomial generating function give the magnetic-band bound. -/
namespace SpinSummability.GrowingCut
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal Matrix RealInnerProductSpace

private noncomputable def magneticCoin (p : ℝ) : Measure ℝ :=
  ENNReal.ofReal p • Measure.dirac 1 + ENNReal.ofReal (1-p) • Measure.dirac 0

private theorem magneticCoin_integral (p : ℝ) (hp : p ∈ Icc (0 : ℝ) 1) (f : ℝ → ℝ) :
    (∫ x, f x ∂magneticCoin p) = p*f 1 + (1-p)*f 0 := by
  unfold magneticCoin
  have h₁ : Integrable f (Measure.dirac 1) := integrable_dirac (by simp)
  have h₀ : Integrable f (Measure.dirac 0) := integrable_dirac (by simp)
  rw [integral_add_measure (h₁.smul_measure ENNReal.ofReal_ne_top) (h₀.smul_measure ENNReal.ofReal_ne_top)]
  simp only [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal hp.1,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hp.2), smul_eq_mul]

private theorem magneticCoin_probability (p : ℝ) (hp : p ∈ Icc (0 : ℝ) 1) :
    IsProbabilityMeasure (magneticCoin p) := by
  constructor
  unfold magneticCoin
  simp only [Measure.add_apply, Measure.smul_apply, Measure.dirac_apply' _ MeasurableSet.univ,
    indicator_univ, Pi.one_apply, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add hp.1 (sub_nonneg.mpr hp.2), show p + (1-p) = 1 by ring, ENNReal.ofReal_one]

theorem centeredMagneticCoin_mgf (p t : ℝ) (hp : p ∈ Icc (0 : ℝ) 1) :
    p * Real.exp (t*(2*(1-p))) + (1-p) * Real.exp (t*(-2*p)) ≤ Real.exp (t^2/2) := by
  let μ := magneticCoin p
  let X (x : ℝ) := 2*(x-p)
  letI : IsProbabilityMeasure μ := magneticCoin_probability p hp
  have hX : Measurable X := (measurable_id.sub_const p).const_mul 2
  have hb : ∀ᵐ x ∂μ, X x ∈ Icc (-2*p) (2*(1-p)) := by
    change ∀ᵐ x ∂magneticCoin p, _
    unfold magneticCoin
    apply ae_add_measure_iff.mpr
    constructor
    · apply Measure.ae_smul_measure
      rw [ae_dirac_iff (hX measurableSet_Icc)]
      constructor <;> dsimp [X] <;> linarith
    · apply Measure.ae_smul_measure
      rw [ae_dirac_iff (hX measurableSet_Icc)]
      constructor <;> dsimp [X] <;> linarith
  have hmean : (∫ x, X x ∂μ) = 0 := by
    rw [magneticCoin_integral p hp]
    dsimp [X]
    ring
  have h := (hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero hX.aemeasurable hb hmean).mgf_le t
  unfold mgf at h
  change (∫ x, Real.exp (t * X x) ∂magneticCoin p) ≤ _ at h
  rw [magneticCoin_integral p hp] at h
  have he : 2*(1-p) - -2*p = 2 := by ring
  rw [he] at h
  norm_num at h
  simpa [X, show 2*(0-p) = -2*p by ring] using h

noncomputable def magneticMean (n : ℕ) (p : ℝ) : ℝ := (n : ℝ)*(2*p-1)

/-- Lift a one-coin moment bound to the exact physical binomial mass. -/
theorem magneticBinomial_mgf_of_coin (n : ℕ) (p t D : ℝ) (hp : p ∈ Icc (0 : ℝ) 1)
    (hcoin : p * Real.exp (t*(2*(1-p))) + (1-p) * Real.exp (t*(-2*p)) ≤ Real.exp D) :
    (∑ j : Fin (n+1), poleMass n j p *
      Real.exp (t * (magneticCharge n j - magneticMean n p))) ≤
      Real.exp ((n : ℝ)*D) := by
  let U := p * Real.exp (t*(2*(1-p)))
  let V := (1-p) * Real.exp (t*(-2*p))
  have hU : 0 ≤ U := mul_nonneg hp.1 (Real.exp_pos _).le
  have hV : 0 ≤ V := mul_nonneg (sub_nonneg.mpr hp.2) (Real.exp_pos _).le
  have he :
      (∑ j : Fin (n+1), poleMass n j p *
        Real.exp (t * (magneticCharge n j - magneticMean n p))) = (U+V)^n := by
    rw [add_pow]
    trans ∑ j : Fin (n+1), U^j.val * V^(n-j.val) * n.choose j
    · apply Finset.sum_congr rfl
      intro j _
      have hj : j.val ≤ n := by omega
      have hphase : t * (magneticCharge n j - magneticMean n p) =
          (j.val : ℝ)*(t*(2*(1-p))) + ((n-j.val : ℕ) : ℝ)*(t*(-2*p)) := by
        unfold magneticCharge magneticMean
        rw [Nat.cast_sub hj]
        ring
      rw [hphase, Real.exp_add, Real.exp_nat_mul, Real.exp_nat_mul]
      unfold U V poleMass
      rw [mul_pow, mul_pow]
      ring
    · exact Fin.sum_univ_eq_sum_range (fun j : ℕ => U^j * V^(n-j) * n.choose j) _
  rw [he]
  exact (pow_le_pow_left₀ (add_nonneg hU hV) hcoin n).trans_eq (by rw [Real.exp_nat_mul])

theorem magneticBinomial_mgf (n : ℕ) (p t : ℝ) (hp : p ∈ Icc (0 : ℝ) 1) :
    (∑ j : Fin (n+1), poleMass n j p *
      Real.exp (t * (magneticCharge n j - magneticMean n p))) ≤
      Real.exp ((n : ℝ)*t^2/2) := by
  convert magneticBinomial_mgf_of_coin n p t (t^2/2) hp (centeredMagneticCoin_mgf p t hp) using 1
  ring_nf

theorem magneticBinomial_mass (n : ℕ) (p : ℝ) :
    (∑ j : Fin (n+1), poleMass n j p) = 1 := by
  rw [Fin.sum_univ_eq_sum_range (fun j : ℕ => poleMass n j p)]
  change (∑ j ∈ Finset.range (n+1), p^j * (1-p)^(n-j) * n.choose j) = _
  rw [← add_pow, show p + (1-p) = 1 by ring, one_pow]

section Tensor
variable {ι : Type*} [Fintype ι] [DecidableEq ι] (n : ι → ℕ)

noncomputable def partialMagneticMean (s : Finset ι) (p : ι → ℝ) : ℝ :=
  ∑ i ∈ s, magneticMean (n i) (p i)

noncomputable def partialMagneticCount (s : Finset ι) : ℝ :=
  ∑ i ∈ s, (n i : ℝ)

noncomputable def partialMagneticValue (s : Finset ι) (a : CoherentMagneticTuple n) : ℝ :=
  ∑ i ∈ s, magneticCharge (n i) (a i)

noncomputable def tensorPoleMass (p : ι → ℝ) (a : CoherentMagneticTuple n) : ℝ :=
  ∏ i, poleMass (n i) (a i) (p i)

omit [DecidableEq ι] in
theorem tensorPoleMass_nonneg (p : ι → ℝ) (hp : ∀ i, p i ∈ Icc (0 : ℝ) 1)
    (a : CoherentMagneticTuple n) : 0 ≤ tensorPoleMass n p a := by
  apply Finset.prod_nonneg
  intro i _
  unfold poleMass
  exact mul_nonneg (mul_nonneg (pow_nonneg (hp i).1 _) (pow_nonneg (sub_nonneg.mpr (hp i).2) _))
    (Nat.cast_nonneg _)

theorem partialMagnetic_mgf_of_coins (s : Finset ι) (p D : ι → ℝ) (t : ℝ)
    (hp : ∀ i, p i ∈ Icc (0 : ℝ) 1)
    (hcoin : ∀ i, p i * Real.exp (t*(2*(1-p i))) +
      (1-p i) * Real.exp (t*(-2*p i)) ≤ Real.exp (D i)) :
    (∑ a : CoherentMagneticTuple n, tensorPoleMass n p a *
      Real.exp (t*(partialMagneticValue n s a - partialMagneticMean n s p))) ≤
      Real.exp (∑ i ∈ s, (n i : ℝ) * D i) := by
  let f (i : ι) (j : Fin (n i+1)) :=
    poleMass (n i) j (p i) *
      (if i ∈ s then Real.exp (t*(magneticCharge (n i) j - magneticMean (n i) (p i))) else 1)
  have he (a : CoherentMagneticTuple n) :
      tensorPoleMass n p a * Real.exp (t*(partialMagneticValue n s a - partialMagneticMean n s p)) =
        ∏ i, f i (a i) := by
    unfold tensorPoleMass partialMagneticValue partialMagneticMean f
    rw [← Finset.sum_sub_distrib, Finset.mul_sum, Real.exp_sum, Finset.prod_mul_distrib]
    congr 1
    rw [← Finset.prod_filter, Finset.filter_univ_mem]
  simp_rw [he, ← Fintype.prod_sum]
  let E (i : ι) := if i ∈ s then Real.exp ((n i : ℝ)*D i) else 1
  have hb (i : ι) : (∑ j, f i j) ≤ E i := by
    by_cases hi : i ∈ s
    · simpa only [f, E, if_pos hi] using magneticBinomial_mgf_of_coin (n i) (p i) t (D i) (hp i) (hcoin i)
    · simp only [f, E, if_neg hi, mul_one, magneticBinomial_mass, le_refl]
  have hpos (i : ι) : 0 ≤ ∑ j, f i j := by
    apply Finset.sum_nonneg
    intro j _
    unfold f poleMass
    have h₁ : 0 ≤ (p i)^j.val := pow_nonneg (hp i).1 _
    have h₂ : 0 ≤ (1-p i)^(n i-j.val) := pow_nonneg (sub_nonneg.mpr (hp i).2) _
    have h₃ : 0 ≤ (if i ∈ s then Real.exp (t*(magneticCharge (n i) j - magneticMean (n i) (p i))) else 1) := by
      split
      · exact (Real.exp_pos _).le
      · exact zero_le_one
    exact mul_nonneg (mul_nonneg (mul_nonneg h₁ h₂) (Nat.cast_nonneg _)) h₃
  refine (Finset.prod_le_prod (fun i _ => hpos i) (fun i _ => hb i)).trans_eq ?_
  unfold E
  rw [← Finset.prod_filter, Finset.filter_univ_mem, ← Real.exp_sum]

theorem partialMagnetic_mgf (s : Finset ι) (p : ι → ℝ) (t : ℝ)
    (hp : ∀ i, p i ∈ Icc (0 : ℝ) 1) :
    (∑ a : CoherentMagneticTuple n, tensorPoleMass n p a *
      Real.exp (t*(partialMagneticValue n s a - partialMagneticMean n s p))) ≤
      Real.exp (partialMagneticCount n s * t^2/2) := by
  convert partialMagnetic_mgf_of_coins n s p (fun _ => t^2/2) t hp
    (fun i => centeredMagneticCoin_mgf (p i) t (hp i)) using 1
  unfold partialMagneticCount
  rw [Finset.sum_mul, Finset.sum_div]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- A band below the mean has exponentially small weight.
Only the summed doubled spins of the observed legs enter the
variance bound. -/
theorem partialMagneticBand_le (s : Finset ι) (p : ι → ℝ) (B : ℝ)
    (hp : ∀ i, p i ∈ Icc (0 : ℝ) 1)
    (hN : 0 < partialMagneticCount n s) (hm : B < partialMagneticMean n s p) :
    (∑ a ∈ Finset.univ.filter (fun a : CoherentMagneticTuple n =>
      |partialMagneticValue n s a| ≤ B), tensorPoleMass n p a) ≤
        Real.exp (- (partialMagneticMean n s p - B)^2 / (2*partialMagneticCount n s)) := by
  let N := partialMagneticCount n s
  let m := partialMagneticMean n s p
  let t := (m - B) / N
  have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr hm.le) hN.le
  let T (a : CoherentMagneticTuple n) := Real.exp ((-t)*(partialMagneticValue n s a - m))
  let W := Finset.univ.filter (fun a : CoherentMagneticTuple n => |partialMagneticValue n s a| ≤ B)
  let c := Real.exp (-t*(m-B))
  have hterm (a) (ha : a ∈ W) : tensorPoleMass n p a ≤ c * (tensorPoleMass n p a * T a) := by
    have hs := ((abs_le.mp (Finset.mem_filter.mp ha).2).2)
    have he : 1 ≤ c * T a := by
      unfold c T
      rw [← Real.exp_add, ← Real.exp_zero]
      exact Real.exp_le_exp.mpr (by nlinarith [mul_nonneg ht (sub_nonneg.mpr hs)])
    calc
      _ ≤ (c * T a) * tensorPoleMass n p a := le_mul_of_one_le_left (tensorPoleMass_nonneg n p hp a) he
      _ = _ := by ring
  change (∑ a ∈ W, tensorPoleMass n p a) ≤ _
  calc
    _ ≤ ∑ a ∈ W, c * (tensorPoleMass n p a * T a) := Finset.sum_le_sum hterm
    _ ≤ c * ∑ a, tensorPoleMass n p a * T a := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.subset_univ W) (fun i _ _ => mul_nonneg (tensorPoleMass_nonneg n p hp i)
          (Real.exp_pos _).le)) (Real.exp_pos _).le
    _ ≤ c * Real.exp (N * (-t)^2 / 2) :=
      mul_le_mul_of_nonneg_left (partialMagnetic_mgf n s p (-t) hp) (Real.exp_pos _).le
    _ = _ := by
      unfold c
      rw [← Real.exp_add]
      congr 1
      change -t*(m-B) + N*(-t)^2/2 = -(m-B)^2/(2*N)
      dsimp only [t]
      field_simp
      ring


noncomputable def magneticClosureVector (s : Finset ι) (z : ι → Spinor) : BlochSpace :=
  ∑ i ∈ s, (n i : ℝ) • spinorBloch (z i)

private theorem spinorBloch_rotate_inner (g : SpinRotation) (u v : Spinor) :
    ⟪spinorBloch (spinRotate g u), spinorBloch (spinRotate g v)⟫ =
      ⟪spinorBloch u, spinorBloch v⟫ := by
  rw [spinorBloch_inner, spinorBloch_inner, spinorHermitian_rotate, spinRotate_size, spinRotate_size]

/-- Every unit real direction is the Bloch vector of a unit
spinor. The south pole is the only exceptional affine chart. -/
theorem spinorBloch_surjective_unit (v : BlochSpace) (hv : ‖v‖ = 1) :
    ∃ z : Spinor, spinorSize z = 1 ∧ spinorBloch z = v := by
  let x := v 0
  let y := v 1
  let z := v 2
  have hh := EuclideanSpace.norm_sq_eq v
  rw [hv, one_pow, Fin.sum_univ_three] at hh
  have hs : x^2 + y^2 + z^2 = 1 := by
    change (1 : ℝ) = ‖x‖^2 + ‖y‖^2 + ‖z‖^2 at hh
    simpa only [Real.norm_eq_abs, sq_abs] using hh.symm
  by_cases h : z = -1
  · have hx : x = 0 := by nlinarith [sq_nonneg y]
    have hy : y = 0 := by nlinarith [sq_nonneg x]
    refine ⟨(0,1), by norm_num [spinorSize], ?_⟩
    ext i
    fin_cases i
    · change 2 * ((0 : ℂ)*(starRingEnd ℂ) 1).re = x
      simp [hx]
    · change 2 * ((0 : ℂ)*(starRingEnd ℂ) 1).im = y
      simp [hy]
    · change Complex.normSq 0 - Complex.normSq 1 = z
      simp [h]
  · let r := Real.sqrt ((1+z)/2)
    have hz : -1 < z := by
      have hsq : z^2 ≤ 1 := by nlinarith [sq_nonneg x, sq_nonneg y]
      have h1 : -1 ≤ z := by nlinarith
      exact lt_of_le_of_ne h1 (Ne.symm h)
    have hr : 0 < r := Real.sqrt_pos.2 (by linarith)
    have hr2 : r^2 = (1+z)/2 := Real.sq_sqrt (by linarith)
    let w : ℂ := ⟨x/(2*r), -y/(2*r)⟩
    have hw : Complex.normSq w = (1-z)/2 := by
      change (x/(2*r))*(x/(2*r)) + (-y/(2*r))*(-y/(2*r)) = _
      field_simp
      nlinarith
    have hrr : Complex.normSq (r : ℂ) = r^2 := by
      simp [Complex.normSq_apply, pow_two]
    refine ⟨(r,w), ?_, ?_⟩
    · unfold spinorSize
      simp only [Complex.sq_norm, hrr, hw, hr2]
      ring
    · ext i
      fin_cases i
      · change 2 * (((r : ℂ)*(starRingEnd ℂ) w)).re = x
        simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re,
          Complex.conj_im, zero_mul, sub_zero, w]
        field_simp
      · change 2 * (((r : ℂ)*(starRingEnd ℂ) w)).im = y
        simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re,
          Complex.conj_im, zero_mul, add_zero, w]
        field_simp
      · change Complex.normSq (r : ℂ) - Complex.normSq w = z
        rw [hrr, hw, hr2]
        ring

private theorem spinorBloch_south_inner (z : Spinor) (hz : spinorSize z = 1) :
    ⟪spinorBloch ((0,1) : Spinor), spinorBloch z⟫ = 1 - 2*‖z.1‖^2 := by
  rw [spinorBloch_inner]
  have hh : spinorHermitian ((0,1) : Spinor) z = z.2 := by simp [spinorHermitian]
  rw [hh, ← Complex.sq_norm]
  have he : spinorSize ((0,1) : Spinor) = 1 := by norm_num [spinorSize]
  rw [he, hz, one_mul]
  unfold spinorSize at hz
  linarith

/-- A common compact rotation measures magnetic charge along a
prescribed unit Bloch direction, with the south-pole sign convention. -/
theorem magneticAxis_align (w : BlochSpace) (hw : ‖w‖ = 1) :
    ∃ g : SpinRotation, ∀ z : Spinor, spinorSize z = 1 →
      2*‖(spinRotate g z).1‖^2 - 1 = - ⟪w, spinorBloch z⟫ := by
  obtain ⟨u, hu, hb⟩ := spinorBloch_surjective_unit w hw
  let k := spinRotationTranspose (coherentPoleFrame u hu)
  have hk : spinRotate k ((0,1) : Spinor) = u := coherentPoleFrame_transpose u hu
  refine ⟨k⁻¹, fun z hz => ?_⟩
  have h1 := spinorBloch_south_inner (spinRotate k⁻¹ z)
    ((spinRotate_size _ _).trans hz)
  have h2 := spinorBloch_rotate_inner k ((0,1) : Spinor) (spinRotate k⁻¹ z)
  rw [hk, magneticSpinRotate_inv, hb, h1] at h2
  linarith

omit [Fintype ι] [DecidableEq ι] in
/-- Choose the axis opposite the closure residual. The mean
total magnetic charge is then exactly the residual norm. -/
theorem magneticClosure_align (s : Finset ι) (z : ι → Spinor) (hz : ∀ i, spinorSize (z i) = 1)
    (h : magneticClosureVector n s z ≠ 0) :
    ∃ g : SpinRotation, partialMagneticMean n s (fun i => ‖(spinRotate g (z i)).1‖^2) =
      ‖magneticClosureVector n s z‖ := by
  let V := magneticClosureVector n s z
  have hV : 0 < ‖V‖ := norm_pos_iff.mpr h
  let w : BlochSpace := (-‖V‖⁻¹ : ℝ) • V
  have hw : ‖w‖ = 1 := by
    dsimp only [w]
    rw [norm_smul, norm_neg, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hV.le),
      inv_mul_cancel₀ hV.ne']
  obtain ⟨g,hg⟩ := magneticAxis_align w hw
  refine ⟨g, ?_⟩
  have he (i : ι) : 2*‖(spinRotate g (z i)).1‖^2 - 1 =
      - ⟪w, spinorBloch (z i)⟫ := hg (z i) (hz i)
  unfold partialMagneticMean magneticMean
  calc
    _ = ∑ i ∈ s, - ⟪w, (n i : ℝ) • spinorBloch (z i)⟫ := by
      apply Finset.sum_congr rfl
      intro i _
      rw [he, real_inner_smul_right, mul_neg]
    _ = - ⟪w, V⟫ := by
      rw [Finset.sum_neg_distrib]
      unfold V magneticClosureVector
      rw [inner_sum]
    _ = _ := by
      dsimp only [w]
      rw [real_inner_smul_left, real_inner_self_eq_norm_sq]
      field_simp
      ring

/-- The discarded-ray estimate for the physical projector,
with arbitrary chosen internal legs and a fixed omitted band. -/
theorem physicalInvariantProjector_discarded_rays_le (s : Finset ι)
    (z : ι → Spinor) (hz : ∀ i, spinorSize (z i) = 1)
    (hN : 0 < partialMagneticCount n s)
    (hgap : (∑ i ∈ Finset.univ \ s, (n i : ℝ)) < ‖magneticClosureVector n s z‖) :
    (magneticTensorNorm n (physicalInvariantProjector n *ᵥ
      tensorLegKet n (fun i => magneticKet (n i) (z i))))^2 ≤
        Real.exp (-(‖magneticClosureVector n s z‖ - (∑ i ∈ Finset.univ \ s, (n i : ℝ)))^2 /
          (2*partialMagneticCount n s)) := by
  have hne : magneticClosureVector n s z ≠ 0 := by
    intro h
    rw [h, norm_zero] at hgap
    exact (not_lt_of_ge (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _)) hgap
  obtain ⟨g,hg⟩ := magneticClosure_align n s z hz hne
  refine (physicalInvariantProjector_coherent_binomial_band n z hz g s).trans ?_
  let p (i : ι) := ‖(spinRotate g (z i)).1‖^2
  let B := ∑ i ∈ Finset.univ \ s, (n i : ℝ)
  have hp (i : ι) : p i ∈ Icc 0 1 :=
    spinor_pole_mem _ ((spinRotate_size _ _).trans (hz i))
  have hm : B < partialMagneticMean n s p := by
    change B < partialMagneticMean n s (fun i => ‖(spinRotate g (z i)).1‖^2)
    rw [hg]
    exact hgap
  have hh := partialMagneticBand_le n s p B hp hN hm
  simpa only [p, B, hg, tensorPoleMass, partialMagneticValue] using hh

end Tensor
end SpinSummability.GrowingCut
