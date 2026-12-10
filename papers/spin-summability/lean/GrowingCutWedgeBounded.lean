import GrowingCutWedgeTransfer

/-! Spin-uniform bound for every rapidity: the magnetic diagonal is
contractive. It follows by the checked radial Jacobian and AM-GM. -/
namespace SpinSummability.GrowingCut

open Complex Real Set MeasureTheory intervalIntegral

private noncomputable def betaShape (n t : ℕ) (x : ℝ) : ℝ := x^t * (1-x)^(n-t)

private theorem betaShape_nonneg (n t : ℕ) {x : ℝ} (hx : x ∈ Icc 0 1) :
    0 ≤ betaShape n t x :=
  mul_nonneg (pow_nonneg hx.1 _) (pow_nonneg (sub_nonneg.mpr hx.2) _)

private theorem boostJac_times_beta (n t : ℕ) (ht : t ≤ n) (r : ℝ)
    {x : ℝ} (hx : x ∈ Icc 0 1) :
    (axisPositiveDensity n t r x)^2 =
      betaShape n t x * (boostRadialJacobian r x * betaShape n t (boostRadialMap r x)) := by
  let d := boostDenominator r x
  let q := Real.exp (-2*r)
  let e : ℝ := -1-(n : ℝ)/2
  have hd : 0 < d := boostDenominator_pos r hx
  have hp : (d^e)^2 = (d^(n+2))⁻¹ := by
    rw [sq, ← Real.rpow_add hd]
    have he : e+e = -((n+2 : ℕ) : ℝ) := by unfold e; push_cast; ring
    rw [he, Real.rpow_neg hd.le, Real.rpow_natCast]
  have hq : (Real.exp (-((t : ℝ)+1)*r))^2 = q^t*q := by
    unfold q
    rw [sq, ← Real.exp_add, ← Real.exp_nat_mul, ← Real.exp_add]
    congr 1
    ring
  have hd' : d^(n+2) = d^t * d^(n-t) * d^2 := by
    rw [← pow_add, Nat.add_sub_cancel' ht, pow_add]
  unfold axisPositiveDensity projectiveDensity betaShape
  rw [boostRadialMap_complement r hx]
  unfold boostRadialMap boostRadialJacobian
  change (Real.exp (-((t : ℝ)+1)*r) * (x^t*(1-x)^(n-t)*d^e))^2 =
    (x^t*(1-x)^(n-t)) * (q/d^2 * ((q*x/d)^t*((1-x)/d)^(n-t)))
  rw [mul_pow,mul_pow,hq,hp,hd',div_pow,div_pow,mul_pow q x]
  field_simp

private theorem axisPositive_le_mean (n t : ℕ) (ht : t ≤ n) (r : ℝ)
    {x : ℝ} (hx : x ∈ Icc 0 1) :
    axisPositiveDensity n t r x ≤
      (betaShape n t x + boostRadialJacobian r x * betaShape n t (boostRadialMap r x))/2 := by
  let f := betaShape n t x
  let h := boostRadialJacobian r x * betaShape n t (boostRadialMap r x)
  let a := axisPositiveDensity n t r x
  have hf : 0 ≤ f := betaShape_nonneg _ _ hx
  have hh : 0 ≤ h := mul_nonneg (by unfold boostRadialJacobian; positivity)
    (betaShape_nonneg _ _ (boostRadialMap_mem r hx))
  have ha : 0 ≤ a := mul_nonneg (Real.exp_nonneg _) (projectiveDensity_nonneg n t r hx)
  have hsq : a^2 = f*h := boostJac_times_beta n t ht r hx
  change a ≤ (f+h)/2
  apply (sq_le_sq₀ ha (by positivity)).mp
  nlinarith [sq_nonneg (f-h)]

private theorem axisPositive_le_beta_integral (n t : ℕ) (ht : t ≤ n) (r : ℝ) :
    (∫ x in (0 : ℝ)..1, axisPositiveDensity n t r x) ≤
      ∫ x in (0 : ℝ)..1, betaShape n t x := by
  have hb : Continuous (betaShape n t) := by unfold betaShape; fun_prop
  have hD : Continuous (boostDenominator r) := by unfold boostDenominator; fun_prop
  have hD₀ (x : ℝ) (hx : x ∈ Icc 0 1) : boostDenominator r x ≠ 0 :=
    (boostDenominator_pos r hx).ne'
  have hA : ContinuousOn (axisPositiveDensity n t r) (Icc 0 1) := by
    unfold axisPositiveDensity projectiveDensity
    exact continuousOn_const.mul (hb.continuousOn.mul
      (hD.continuousOn.rpow_const (fun x hx => Or.inl (hD₀ x hx))))
  have hmap : ContinuousOn (boostRadialMap r) (Icc 0 1) := by
    unfold boostRadialMap
    exact (continuous_const.mul continuous_id).continuousOn.div hD.continuousOn hD₀
  have hJ : ContinuousOn (boostRadialJacobian r) (Icc 0 1) := by
    unfold boostRadialJacobian
    exact continuousOn_const.div (hD.continuousOn.pow 2) (fun x hx => pow_ne_zero _ (hD₀ x hx))
  have hH : ContinuousOn (fun x => boostRadialJacobian r x * betaShape n t (boostRadialMap r x))
      (Icc 0 1) := hJ.mul (hb.comp_continuousOn hmap)
  have hi := hH.intervalIntegrable_of_Icc (μ := volume) zero_le_one
  calc
    _ ≤ ∫ x in (0 : ℝ)..1,
        (betaShape n t x + boostRadialJacobian r x * betaShape n t (boostRadialMap r x))/2 := by
      apply intervalIntegral.integral_mono_on zero_le_one
        (hA.intervalIntegrable_of_Icc zero_le_one)
        ((hb.intervalIntegrable _ _).add hi |>.div_const _)
      exact fun x hx => axisPositive_le_mean n t ht r hx
    _ = _ := by
      rw [intervalIntegral.integral_div, intervalIntegral.integral_add (hb.intervalIntegrable _ _) hi]
      have hsub := boostRadial_substitution r hb.continuousOn
      simp only [smul_eq_mul] at hsub
      rw [hsub]
      ring

/-- The normalized principal-series diagonal restricted to the lowest spin
has modulus at most one, uniformly even at short rapidity. -/
theorem chartBoostDiagonal_norm_le_one (n t : ℕ) (ht : t ≤ n) (ρ r : ℝ) :
    ‖chartBoostDiagonal n t ρ r‖ ≤ 1 := by
  let N : ℝ := ((n+1)*n.choose t : ℕ)
  have hN : 0 ≤ N := Nat.cast_nonneg _
  have hpos (s : ℝ) : 0 ≤ ∫ x in (0 : ℝ)..1, axisPositiveDensity n t s x :=
    intervalIntegral.integral_nonneg zero_le_one fun x hx =>
      mul_nonneg (Real.exp_nonneg _) (projectiveDensity_nonneg n t s hx)
  have hzero : (∫ x in (0 : ℝ)..1, axisPositiveDensity n t 0 x) =
      ∫ x in (0 : ℝ)..1, betaShape n t x := by
    apply intervalIntegral.integral_congr
    intro x _
    unfold axisPositiveDensity projectiveDensity betaShape boostDenominator
    simp
  have hnorm (s : ℝ) : ‖chartBoostDiagonal n t 0 s‖ =
      N * (∫ x in (0 : ℝ)..1, axisPositiveDensity n t s x) := by
    rw [chartBoostDiagonal_gammaZero n t ht]
    exact Complex.norm_of_nonneg (mul_nonneg hN (hpos s))
  calc
    _ ≤ ‖chartBoostDiagonal n t 0 r‖ := chartBoostDiagonal_le_gammaZero n t ht ρ r
    _ = _ := hnorm r
    _ ≤ N * (∫ x in (0 : ℝ)..1, axisPositiveDensity n t 0 x) := by
      apply mul_le_mul_of_nonneg_left _ hN
      rw [hzero]
      exact axisPositive_le_beta_integral n t ht r
    _ = 1 := by
      rw [← hnorm 0, chartBoostDiagonal_at_zero n t ht, norm_one]

private theorem coherentComponents_sum_norm_sq (n : ℕ) (z : Spinor)
    (hz : spinorSize z = 1) :
    (∑ t ∈ Finset.range (n+1), ‖coherentComponents n z t‖^2) = 1 := by
  simp_rw [coherentComponents_weights n z _ hz, poleMass]
  rw [← add_pow, add_comm, sub_add_cancel, one_pow]

theorem coherentAxisWedge_norm_le_one (n : ℕ) (ρ r : ℝ) (outgoing incoming : Spinor)
    (ho : spinorSize outgoing = 1) (hi : spinorSize incoming = 1) :
    ‖coherentAxisWedge n ρ r outgoing incoming‖ ≤ 1 := by
  let U := fun t => ‖coherentComponents n outgoing t‖
  let V := fun t => ‖coherentComponents n incoming t‖
  unfold coherentAxisWedge magneticPairing
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ t ∈ Finset.range (n+1), (U t ^ 2 + V t ^ 2)/2 := by
      apply Finset.sum_le_sum
      intro t ht
      have htn : t ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp ht)
      simp only [norm_mul,norm_star]
      change U t * ‖chartBoostDiagonal n t ρ r‖ * V t ≤ _
      calc
        _ ≤ U t * V t := by
          apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
          exact mul_le_of_le_one_right (norm_nonneg _) (chartBoostDiagonal_norm_le_one n t htn ρ r)
        _ ≤ _ := by nlinarith [sq_nonneg (U t - V t)]
    _ = 1 := by
      rw [← Finset.sum_div,Finset.sum_add_distrib]
      change ((∑ t ∈ Finset.range (n+1), ‖coherentComponents n outgoing t‖^2) +
        ∑ t ∈ Finset.range (n+1), ‖coherentComponents n incoming t‖^2)/2 = _
      rw [coherentComponents_sum_norm_sq n outgoing ho, coherentComponents_sum_norm_sq n incoming hi]
      norm_num

theorem coherentLorentzWedge_norm_le_one (n : ℕ) (ρ : ℝ) (g : LorentzSpin)
    (outgoing incoming : Spinor) (ho : spinorSize outgoing = 1) (hi : spinorSize incoming = 1) :
    ‖coherentLorentzWedge n ρ g outgoing incoming‖ ≤ 1 := by
  obtain ⟨k,l,hkl⟩ := coherentLorentzWedge_reduce_to_boost n ρ g
  rw [hkl, coherentLorentzWedge_axis]
  apply coherentAxisWedge_norm_le_one
  · simpa only [spinRotate_size] using ho
  · simpa only [spinRotate_size] using hi

theorem endpointBound_le_two (n : ℕ) {p q : ℝ} (hp : p ∈ Icc 0 1) (hq : q ∈ Icc 0 1) :
    endpointBound n p q ≤ 2 := by
  have h₀ : 0 ≤ 1-p := sub_nonneg.mpr hp.2
  have ha : 0 ≤ 1-p+p*q := add_nonneg h₀ (mul_nonneg hp.1 hq.1)
  have hb : 0 ≤ p+(1-p)*q := add_nonneg hp.1 (mul_nonneg h₀ hq.1)
  have ha' : 1-p+p*q ≤ 1 := by linarith [mul_le_of_le_one_right hp.1 hq.2]
  have hb' : p+(1-p)*q ≤ 1 := by linarith [mul_le_of_le_one_right h₀ hq.2]
  have hz := add_le_add (pow_le_one₀ (n := n) ha ha') (pow_le_one₀ (n := n) hb hb')
  unfold endpointBound
  exact (Real.sqrt_le_iff).mpr ⟨by norm_num, by linarith⟩

/-- Spin-independent radial envelope of the normalized wedge on the entire
group, including the bounded-rapidity part. -/
theorem coherentLorentzWedge_radial_le (n : ℕ) (ρ : ℝ) (g : LorentzSpin)
    (outgoing incoming : Spinor) (ho : spinorSize outgoing = 1) (hi : spinorSize incoming = 1)
    {a : ℝ} (ha : 0 ≤ a) (ha' : a < 1) :
    ‖coherentLorentzWedge n ρ g outgoing incoming‖ ≤
      max (Real.exp (a*Real.log 24)) (16/(1-a)) * Real.exp (-a*lorentzRapidity g) := by
  let r := lorentzRapidity g
  by_cases hr : Real.log 24 ≤ r
  · obtain ⟨k,l,h⟩ := coherentLorentzWedge_long_le n ρ g ha ha' hr
    let q := 12 * Real.exp (-r)
    let p := ‖(spinRotate (spinRotationTranspose l⁻¹) outgoing).1‖^2
    let u := ‖(spinRotate (spinRotationTranspose k) incoming).1‖^2
    have hp : p ∈ Icc 0 1 := spinor_pole_mem _ ((spinRotate_size _ _).trans ho)
    have hu : u ∈ Icc 0 1 := spinor_pole_mem _ ((spinRotate_size _ _).trans hi)
    have hq₀ := longDamping_mem r hr
    have hq : q ∈ Icc 0 1 := ⟨hq₀.1,hq₀.2.trans (by norm_num)⟩
    have hK : 0 ≤ (4/(1-a))*Real.exp (-a*r) :=
      mul_nonneg (div_nonneg (by norm_num) (sub_nonneg.mpr ha'.le)) (Real.exp_nonneg _)
    calc
      _ ≤ ((4/(1-a))*Real.exp (-a*r))*endpointBound n p q*endpointBound n u q :=
        h outgoing incoming ho hi
      _ ≤ ((4/(1-a))*Real.exp (-a*r))*2*2 := by
        exact mul_le_mul (mul_le_mul_of_nonneg_left (endpointBound_le_two n hp hq) hK)
          (endpointBound_le_two n hu hq) (Real.sqrt_nonneg _) (mul_nonneg hK (by norm_num))
      _ = (16/(1-a))*Real.exp (-a*r) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_nonneg _)
  · calc
      _ ≤ 1 := coherentLorentzWedge_norm_le_one n ρ g outgoing incoming ho hi
      _ ≤ Real.exp (a*Real.log 24) * Real.exp (-a*r) := by
        rw [← Real.exp_add, ← Real.exp_zero]
        apply Real.exp_le_exp.mpr
        nlinarith [mul_nonneg ha (sub_nonneg.mpr (le_of_not_ge hr))]
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_nonneg _)

end SpinSummability.GrowingCut
