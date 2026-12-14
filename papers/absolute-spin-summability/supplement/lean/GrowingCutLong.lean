import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic

/-! Long-edge endpoint averaging in the squared pole overlap coordinate. -/
namespace SpinSummability.GrowingCut

open Real Set MeasureTheory intervalIntegral

theorem one_sided_pole_average (n : ℕ) {q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1/2) :
    (∫ p in (0 : ℝ)..1, (1 - p + p*q) ^ ((n : ℝ)/2)) ≤ 4 / ((n : ℝ)+2) := by
  have hn : 0 ≤ (n : ℝ)/2 := by positivity
  have hc : 0 < 1-q := by linarith
  have hsub := mul_integral_comp_sub_mul
    (a := (0 : ℝ)) (b := 1) (c := 1-q) (d := 1) (f := fun x => x ^ ((n : ℝ)/2))
  simp only [mul_zero, mul_one, sub_zero, sub_sub_cancel] at hsub
  have he : (fun p : ℝ => (1-p+p*q) ^ ((n : ℝ)/2)) =
      (fun p => (1-(1-q)*p) ^ ((n : ℝ)/2)) := by
    funext p
    congr 1
    ring
  rw [he] at ⊢
  rw [integral_rpow (Or.inl (by linarith : -1 < (n : ℝ)/2)), one_rpow] at hsub
  calc
    _ ≤ (1 / ((n : ℝ)/2 + 1)) / (1-q) := by
      apply (le_div_iff₀ hc).mpr
      rw [mul_comm, hsub]
      exact div_le_div_of_nonneg_right (sub_le_self _ (rpow_nonneg hq _)) (by positivity)
    _ ≤ 4 / ((n : ℝ)+2) := by
      have hn2 : (0 : ℝ) < (n : ℝ)+2 := by positivity
      calc
        _ = (2 / ((n : ℝ)+2)) / (1-q) := by
          congr 1
          field_simp
        _ ≤ _ := by
          apply (div_le_iff₀ hc).mpr
          apply (div_le_iff₀ hn2).mpr
          rw [div_mul_eq_mul_div, div_mul_cancel₀ _ hn2.ne']
          linarith

/-- A long-edge endpoint factor averaged over the uniform squared pole
overlap has at least one inverse power of the doubled spin. -/
theorem long_endpoint_average (n : ℕ) {q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1/2) :
    (∫ p in (0 : ℝ)..1, √((1-p+p*q)^n + (p+(1-p)*q)^n)) ≤
      8 / ((n : ℝ)+2) := by
  let f := fun p : ℝ => √((1-p+p*q)^n)
  let g := fun p : ℝ => √((p+(1-p)*q)^n)
  have hf : IntervalIntegrable f volume 0 1 := by
    apply Continuous.intervalIntegrable
    unfold f
    fun_prop
  have hg : IntervalIntegrable g volume 0 1 := by
    apply Continuous.intervalIntegrable
    unfold g
    fun_prop
  have hfg : (∫ p in (0 : ℝ)..1, g p) = ∫ p in (0 : ℝ)..1, f p := by
    have hg' : g = fun p => f (1-p) := by
      funext p
      dsimp [f,g]
      congr 2
      ring
    rw [hg', integral_comp_sub_left]
    norm_num
  have hfa : (∫ p in (0 : ℝ)..1, f p) ≤ 4 / ((n : ℝ)+2) := by
    refine le_trans ?_ (one_sided_pole_average n hq hq')
    apply le_of_eq
    apply integral_congr
    intro p hp
    rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hp
    have hbase : 0 ≤ 1-p+p*q := add_nonneg (sub_nonneg.mpr hp.2) (mul_nonneg hp.1 hq)
    dsimp [f]
    rw [sqrt_eq_rpow, ← rpow_natCast_mul hbase]
    congr 1
    ring
  calc
    _ ≤ ∫ p in (0 : ℝ)..1, f p + g p := by
      have hcont : Continuous (fun p : ℝ => √((1-p+p*q)^n + (p+(1-p)*q)^n)) := by fun_prop
      apply integral_mono_on (by norm_num) (hcont.intervalIntegrable 0 1) (hf.add hg)
      intro p hp
      let a := (1-p+p*q)^n
      let b := (p+(1-p)*q)^n
      have ha : 0 ≤ a := pow_nonneg
        (add_nonneg (sub_nonneg.mpr hp.2) (mul_nonneg hp.1 hq)) _
      have hb : 0 ≤ b := pow_nonneg
        (add_nonneg hp.1 (mul_nonneg (sub_nonneg.mpr hp.2) hq)) _
      change √(a+b) ≤ √a + √b
      calc
        √(a+b) ≤ √((√a + √b)^2) := by
          apply sqrt_le_sqrt
          nlinarith [sq_sqrt ha, sq_sqrt hb, mul_nonneg (sqrt_nonneg a) (sqrt_nonneg b)]
        _ = √a + √b := by rw [sqrt_sq_eq_abs, abs_of_nonneg (by positivity)]
    _ = (∫ p in (0 : ℝ)..1, f p) + (∫ p in (0 : ℝ)..1, f p) := by
      rw [integral_add hf hg, hfg]
    _ ≤ 4 / ((n : ℝ)+2) + 4 / ((n : ℝ)+2) := add_le_add hfa hfa
    _ = _ := by rw [← add_div]; norm_num

/-- The probability weights of the coherent spin state in the pole basis. -/
def poleMass (n t : ℕ) (p : ℝ) : ℝ :=
  p^t * (1-p)^(n-t) * n.choose t

/-- The magnetic suppression from the nearest pole is bounded by the
sum of the two binomial generating functions. -/
theorem magnetic_sum_le (n : ℕ) {p q : ℝ} (hp : p ∈ Icc 0 1) (hq : q ∈ Icc 0 1) :
    (∑ t ∈ Finset.range (n+1), poleMass n t p * q^(min t (n-t))) ≤
      (1-p+p*q)^n + (p+(1-p)*q)^n := by
  have mass_nonneg (t : ℕ) : 0 ≤ poleMass n t p := by
    unfold poleMass
    exact mul_nonneg (mul_nonneg (pow_nonneg hp.1 _) (pow_nonneg (sub_nonneg.mpr hp.2) _))
      (Nat.cast_nonneg _)
  have hmin (t : ℕ) : q^(min t (n-t)) ≤ q^t + q^(n-t) := by
    rcases le_total t (n-t) with h | h
    · rw [min_eq_left h]
      exact le_add_of_nonneg_right (pow_nonneg hq.1 _)
    · rw [min_eq_right h]
      exact le_add_of_nonneg_left (pow_nonneg hq.1 _)
  calc
    _ ≤ ∑ t ∈ Finset.range (n+1), poleMass n t p * (q^t + q^(n-t)) :=
      Finset.sum_le_sum fun t _ => mul_le_mul_of_nonneg_left (hmin t) (mass_nonneg t)
    _ = _ := by
      simp only [mul_add, Finset.sum_add_distrib]
      congr 1
      · rw [add_comm (1-p), add_pow]
        apply Finset.sum_congr rfl
        intro t _
        rw [poleMass, mul_pow]
        ring
      · rw [add_pow]
        apply Finset.sum_congr rfl
        intro t _
        rw [poleMass, mul_pow]
        ring

/-- Diagonal boost matrix element in the magnetic basis. The component
arrays already use the outgoing and incoming pole frames. -/
noncomputable def magneticPairing (n : ℕ) (diagonal outgoing incoming : ℕ → ℂ) : ℂ :=
  ∑ t ∈ Finset.range (n+1), star (outgoing t) * diagonal t * incoming t

noncomputable def endpointBound (n : ℕ) (p q : ℝ) : ℝ :=
  √((1-p+p*q)^n + (p+(1-p)*q)^n)

/-- The long boost diagonal bound gives separate angular factors at the
two ends of a wedge, through Cauchy-Schwarz in the magnetic basis. -/
theorem magneticPairing_le (n : ℕ) (diagonal outgoing incoming : ℕ → ℂ) {K p u q : ℝ}
    (hK : 0 ≤ K) (hp : p ∈ Icc 0 1) (hu : u ∈ Icc 0 1) (hq : q ∈ Icc 0 1)
    (hd : ∀ t ∈ Finset.range (n+1), ‖diagonal t‖ ≤ K*q^(min t (n-t)))
    (ho : ∀ t ∈ Finset.range (n+1), ‖outgoing t‖^2 = poleMass n t p)
    (hi : ∀ t ∈ Finset.range (n+1), ‖incoming t‖^2 = poleMass n t u) :
    ‖magneticPairing n diagonal outgoing incoming‖ ≤
      K * endpointBound n p q * endpointBound n u q := by
  let w := fun t => q^(min t (n-t))
  let f := fun t => √(w t) * ‖outgoing t‖
  let g := fun t => √(w t) * ‖incoming t‖
  have hw (t) : 0 ≤ w t := pow_nonneg hq.1 _
  have hfo : (∑ t ∈ Finset.range (n+1), (f t)^2) ≤ (1-p+p*q)^n + (p+(1-p)*q)^n := by
    refine le_trans ?_ (magnetic_sum_le n hp hq)
    apply le_of_eq
    apply Finset.sum_congr rfl
    intro t ht
    rw [show (f t)^2 = w t * ‖outgoing t‖^2 by
      unfold f; rw [mul_pow, sq_sqrt (hw t)], ho t ht]
    exact mul_comm _ _
  have hgi : (∑ t ∈ Finset.range (n+1), (g t)^2) ≤ (1-u+u*q)^n + (u+(1-u)*q)^n := by
    refine le_trans ?_ (magnetic_sum_le n hu hq)
    apply le_of_eq
    apply Finset.sum_congr rfl
    intro t ht
    rw [show (g t)^2 = w t * ‖incoming t‖^2 by
      unfold g; rw [mul_pow, sq_sqrt (hw t)], hi t ht]
    exact mul_comm _ _
  calc
    _ ≤ ∑ t ∈ Finset.range (n+1), ‖star (outgoing t) * diagonal t * incoming t‖ :=
      norm_sum_le _ _
    _ ≤ ∑ t ∈ Finset.range (n+1), K * (f t * g t) := by
      apply Finset.sum_le_sum
      intro t ht
      simp only [norm_mul, norm_star]
      calc
        _ ≤ ‖outgoing t‖ * (K*w t) * ‖incoming t‖ := by gcongr; exact hd t ht
        _ = _ := by
          unfold f g
          rw [show √(w t) * ‖outgoing t‖ * (√(w t) * ‖incoming t‖) =
             (√(w t)*√(w t)) * (‖outgoing t‖ * ‖incoming t‖) by ring,
            mul_self_sqrt (hw t)]
          ring
    _ = K * (∑ t ∈ Finset.range (n+1), f t * g t) := by rw [Finset.mul_sum]
    _ ≤ K * (√(∑ t ∈ Finset.range (n+1), (f t)^2) *
        √(∑ t ∈ Finset.range (n+1), (g t)^2)) :=
      mul_le_mul_of_nonneg_left (sum_mul_le_sqrt_mul_sqrt _ _ _) hK
    _ ≤ _ := by
      rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ hK
      exact mul_le_mul (sqrt_le_sqrt hfo) (sqrt_le_sqrt hgi) (sqrt_nonneg _) (sqrt_nonneg _)

end SpinSummability.GrowingCut
