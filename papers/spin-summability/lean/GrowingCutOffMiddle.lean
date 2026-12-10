import GrowingCutBeta
import GrowingCutWedge
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta

/-! The beta integral and uniform envelope for the off-middle modes. -/
namespace SpinSummability.GrowingCut

open Real Set MeasureTheory intervalIntegral

/-- The real-axis integrand for a beta integral whose first argument is
a positive integer, written as the complex beta integrand. -/
private theorem beta_integrand_eq (m : ℕ) (b : ℝ) {x : ℝ} (hx : x ∈ Icc 0 1) :
    (x : ℂ) ^ ((m : ℂ)+1-1) * (1-(x : ℂ)) ^ ((b : ℂ)-1) =
      ((x^m * (1-x)^(b-1) : ℝ) : ℂ) := by
  rw [add_sub_cancel_right, Complex.cpow_natCast, Complex.ofReal_mul, Complex.ofReal_pow,
    Complex.ofReal_cpow (sub_nonneg.mpr hx.2)]
  push_cast
  rfl

private theorem beta_integral_integrable (m : ℕ) (b : ℝ) (hb : 0 < b) :
    IntervalIntegrable (fun x : ℝ => x^m * (1-x)^(b-1)) volume 0 1 := by
  have hm : 0 < ((m : ℂ)+1).re := by simp; positivity
  have hb' : 0 < (b : ℂ).re := by simpa
  have hc := Complex.betaIntegral_convergent hm hb'
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)] at hc ⊢
  apply hc.re.congr
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  rw [show ((x : ℂ)^((m : ℂ)+1-1)*(1-(x : ℂ))^((b : ℂ)-1)) =
    ((x^m * (1-x)^(b-1) : ℝ) : ℂ) from beta_integrand_eq m b ⟨hx.1.le,hx.2⟩]
  rfl

theorem beta_integral_real (m : ℕ) {b : ℝ} (hb : 0 < b) :
    (∫ x in (0 : ℝ)..1, x^m * (1-x)^(b-1)) =
      (m.factorial : ℝ) / Finset.prod (Finset.range (m+1)) (fun i : ℕ => b+(i : ℝ)) := by
  have hcast :
      Complex.betaIntegral ((m : ℂ)+1) (b : ℂ) =
        ((∫ x in (0 : ℝ)..1, x^m * (1-x)^(b-1) : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_ofReal]
    unfold Complex.betaIntegral
    apply integral_congr
    intro x hx
    rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hx
    exact beta_integrand_eq m b hx
  rw [Complex.betaIntegral_symm, Complex.betaIntegral_eval_nat_add_one_right (by simpa) m] at hcast
  apply Complex.ofReal_injective
  push_cast
  exact hcast.symm

theorem off_middle_projective_integral_le (n m : ℕ) (hn : 2*m < n) (r : ℝ) :
    (∫ x in (0 : ℝ)..1, projectiveDensity n m r x) ≤
      (m.factorial : ℝ) / Finset.prod (Finset.range (m+1))
        (fun i : ℕ => (n : ℝ)/2-(m : ℝ)+(i : ℝ)) := by
  have hnr : (2 : ℝ)*m < n := by exact_mod_cast hn
  have hb : 0 < (n : ℝ)/2-m := by linarith
  have hD : Continuous (boostDenominator r) := by unfold boostDenominator; fun_prop
  have hcont : ContinuousOn (projectiveDensity n m r) (Icc 0 1) := by
    unfold projectiveDensity
    apply ContinuousOn.mul
    · exact (show Continuous (fun x : ℝ => x^m * (1-x)^(n-m)) by fun_prop).continuousOn
    · exact hD.continuousOn.rpow_const (fun _ hx => Or.inl (boostDenominator_pos r hx).ne')
  rw [← beta_integral_real m (b := (n : ℝ)/2 - m) hb]
  exact integral_mono_on_of_le_Ioo (by norm_num)
    (hcont.intervalIntegrable_of_Icc (by norm_num))
    (beta_integral_integrable m _ hb)
    (fun _ hx => projectiveDensity_le_beta n m (by omega) r hx)

/-- Uniform normalized diagonal envelope for off-middle magnetic modes,
given the unit-modulus projective phase. -/
theorem offMiddleProjectiveDiagonal_le (n m : ℕ) (hn : 2*m < n) (r : ℝ)
    (phase : ℝ → ℂ) (hphase : ∀ x ∈ Icc 0 1, ‖phase x‖ = 1) :
    ‖(↑(((n+1)*n.choose m : ℕ) : ℝ) : ℂ) *
       (↑(exp (-((m : ℝ)+1)*r)) : ℂ) *
       (∫ x in (0 : ℝ)..1, (projectiveDensity n m r x : ℂ) * phase x)‖ ≤
      4^(m+1) * exp (-((m : ℝ)+1)*r) := by
  have hp := (projective_diagonal_norm_le n m r phase hphase).trans
    (off_middle_projective_integral_le n m hn r)
  have hn' : (2 : ℝ)*m+1 ≤ n := by exact_mod_cast hn
  have hnorm : 0 ≤ (((n+1)*n.choose m : ℕ) : ℝ) := Nat.cast_nonneg _
  simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg hnorm,
    Real.norm_of_nonneg (exp_nonneg _)]
  calc
    _ ≤ (((n+1)*n.choose m : ℕ) : ℝ) * exp (-((m : ℝ)+1)*r) *
        (m.factorial / ∏ i ∈ Finset.range (m+1), ((n : ℝ)/2-m+i)) :=
      mul_le_mul_of_nonneg_left hp (by positivity)
    _ = betaFactor n m * exp (-((m : ℝ)+1)*r) := by
      rw [← betaFactor_as_ratio n m hn]
      push_cast
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (betaFactor_le m hn') (exp_nonneg _)

/-- Normalized projective diagonal after the two poles have been exchanged
if necessary, so that the magnetic label is the smaller label. -/
noncomputable def normalizedProjectiveDiagonal (n m : ℕ) (r : ℝ) (phase : ℝ → ℂ) : ℂ :=
  (↑(((n+1)*n.choose m : ℕ) : ℝ) : ℂ) *
  (↑(exp (-((m : ℝ)+1)*r)) : ℂ) *
  (∫ x in (0 : ℝ)..1, (projectiveDensity n m r x : ℂ) * phase x)

theorem longProjectiveDiagonal_le (n m : ℕ) (hn : 2*m ≤ n)
    {r : ℝ} (hr : log 24 ≤ r) (phase : ℝ → ℂ)
    (hphase : ∀ x ∈ Icc 0 1, ‖phase x‖ = 1) :
    ‖normalizedProjectiveDiagonal n m r phase‖ ≤
      4*(1+r)*exp (-r)*(12*exp (-r))^m := by
  have hr' : 0 < r := (log_pos (by norm_num : (1 : ℝ) < 24)).trans_le hr
  have he : exp (-r) ≤ 1/24 := calc
    _ ≤ exp (-(log 24)) := exp_le_exp.mpr (neg_le_neg hr)
    _ = _ := by rw [exp_neg, exp_log (by norm_num), one_div]
  have hx : exp (-2*r) ≤ 1/24 :=
    (exp_le_exp.mpr (show -2*r ≤ -r by linarith)).trans he
  have hpos : 0 < 1-exp (-2*r) := by linarith
  have hratio : 2*r/(1-exp (-2*r)) ≤ 4*r :=
    (div_le_iff₀ hpos).mpr (by nlinarith [mul_nonneg hr'.le (show 0 ≤ 1/2-exp (-2*r) by linarith)])
  have hsplit : exp (-((m : ℝ)+1)*r) = (exp (-r))^m * exp (-r) := by
    rw [show -((m : ℝ)+1)*r = (m : ℝ)*(-r)+(-r) by ring,
      exp_add, exp_nat_mul]
  rcases lt_or_eq_of_le hn with hlt | hmid
  · have h := offMiddleProjectiveDiagonal_le n m hlt r phase hphase
    change ‖normalizedProjectiveDiagonal n m r phase‖ ≤ _ at h
    refine h.trans ?_
    rw [hsplit, pow_succ, mul_pow]
    have hpow : (4 : ℝ)^m ≤ 12^m := pow_le_pow_left₀ (by norm_num) (by norm_num) _
    calc
      _ ≤ (12 : ℝ)^m * 4 * (exp (-r)^m * exp (-r)) := by gcongr
      _ ≤ _ := by
        have hbase : 0 ≤ (12 : ℝ)^m * (exp (-r)^m * exp (-r)) := by positivity
        nlinarith [mul_nonneg hr'.le hbase]
  · subst n
    have h := middleProjectiveDiagonal_le m hr' phase hphase
    change ‖normalizedProjectiveDiagonal (2*m) m r phase‖ ≤ _ at h
    refine h.trans ?_
    rw [hsplit, mul_pow]
    calc
      _ ≤ (12 : ℝ)^m * (exp (-r)^m * exp (-r)) * (4*r) :=
        mul_le_mul_of_nonneg_left hratio (by positivity)
      _ ≤ _ := by
        have hbase : 0 ≤ (12 : ℝ)^m * (exp (-r)^m * exp (-r)) := by positivity
        nlinarith

/-- At the selected long threshold the magnetic damping base is at most
one half, uniformly in all the spin labels. -/
theorem longDamping_mem (r : ℝ) (hr : log 24 ≤ r) :
    12*exp (-r) ∈ Icc (0 : ℝ) (1/2) := by
  refine ⟨by positivity, ?_⟩
  have h := exp_le_exp.mpr (neg_le_neg hr)
  rw [exp_neg (log 24), exp_log (by norm_num : (0 : ℝ) < 24)] at h
  linarith

/-- Absorb the rapidity polynomial while keeping a decay exponent arbitrarily
close to one. -/
theorem longRadialPrefactor_le {a r : ℝ} (ha : 0 ≤ a) (ha' : a < 1) :
    4*(1+r)*exp (-r) ≤ (4/(1-a))*exp (-a*r) := by
  have hδ : 0 < 1-a := sub_pos.mpr ha'
  have h1 : (1-a)*(1+r) ≤ exp ((1-a)*r) := by
    linarith [Real.add_one_le_exp ((1-a)*r)]
  have h2 := mul_le_mul_of_nonneg_right h1 (exp_nonneg (-r))
  rw [← exp_add, show (1-a)*r+-r = -a*r by ring] at h2
  have h3 := mul_le_mul_of_nonneg_left h2 (show (0 : ℝ) ≤ 4 by norm_num)
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ hδ).mpr
  nlinarith

/-- The rapidity and magnetic factors of a long diagonal coefficient. -/
theorem longProjectiveDiagonal_radial_bound (n m : ℕ) (hn : 2*m ≤ n)
    {a r : ℝ} (ha : 0 ≤ a) (ha' : a < 1) (hr : log 24 ≤ r) (phase : ℝ → ℂ)
    (hphase : ∀ x ∈ Icc 0 1, ‖phase x‖ = 1) :
    ‖normalizedProjectiveDiagonal n m r phase‖ ≤
      ((4/(1-a))*exp (-a*r))*(12*exp (-r))^m := by
  exact (longProjectiveDiagonal_le n m hn hr phase hphase).trans
    (mul_le_mul_of_nonneg_right (longRadialPrefactor_le ha ha') (by positivity))

end SpinSummability.GrowingCut
