import GrowingCutShortTube
import Mathlib.Analysis.Matrix.Normed

/-! A uniform cost for substituting a short-path anchor in a radial
edge, including when the other endpoint has unbounded rapidity. -/
namespace SpinSummability.GrowingCut
open scoped Matrix Matrix.Norms.Frobenius

private theorem lorentzSqSize_eq (g : LorentzSpin) :
    spinMatrixSqSize g.val = Real.exp (lorentzRapidity g) + Real.exp (-lorentzRapidity g) := by
  obtain ⟨_, k, l, hk⟩ := lorentz_cartan_intrinsic g
  have h := lorentzGramTrace_cartan g k l (lorentzRapidity g) hk
  rw [Matrix.trace_mul_comm, trace_mul_conjTranspose_sqSize, Complex.ofReal_re, Real.cosh_eq] at h
  linarith

private theorem lorentzFrobenius_sq (A : SpinMatrix) :
    ‖A‖ ^ 2 = spinMatrixSqSize A := by
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]
  unfold spinMatrixSqSize
  simp only [Real.rpow_ofNat]
  exact Real.sq_sqrt (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)

/-- Subadditivity up to a universal constant is sufficient for the
radial majorant comparison. This uses mathlib's Frobenius norm. -/
theorem lorentzRapidity_mul_le_add_log_four (g h : LorentzSpin) :
    lorentzRapidity (g * h) ≤ lorentzRapidity g + lorentzRapidity h + Real.log 4 := by
  have hb (k : LorentzSpin) : Real.exp (lorentzRapidity k) ≤ ‖k.val‖ ^ 2 ∧
      ‖k.val‖ ^ 2 ≤ 2 * Real.exp (lorentzRapidity k) := by
    rw [lorentzFrobenius_sq, lorentzSqSize_eq]
    have hneg : Real.exp (-lorentzRapidity k) ≤ Real.exp (lorentzRapidity k) :=
      Real.exp_le_exp.mpr (by linarith [(lorentz_cartan_intrinsic k).1])
    constructor <;> linarith [Real.exp_pos (-lorentzRapidity k)]
  apply Real.exp_le_exp.mp
  rw [Real.exp_add, Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 4)]
  calc
    _ ≤ ‖(g * h).val‖ ^ 2 := (hb (g * h)).1
    _ ≤ (‖g.val‖ * ‖h.val‖) ^ 2 := by
      rw [Matrix.SpecialLinearGroup.coe_mul]
      exact pow_le_pow_left₀ (norm_nonneg _) (Matrix.frobenius_norm_mul _ _) _
    _ ≤ _ := by
      rw [mul_pow]
      calc
        _ ≤ (2 * Real.exp (lorentzRapidity g)) * (2 * Real.exp (lorentzRapidity h)) :=
          mul_le_mul (hb g).2 (hb h).2 (sq_nonneg _) (by positivity)
        _ = _ := by ring

theorem relativeRapidity_le_short_path_step (g h k : LorentzSpin) :
    relativeRapidity g k ≤ relativeRapidity g h + relativeRapidity h k + Real.log 4 := by
  simpa [relativeRapidity, _root_.mul_assoc] using
    lorentzRapidity_mul_le_add_log_four (g⁻¹ * h) (h⁻¹ * k)

/-- Moving one endpoint a bounded amount costs a uniform multiplier in
a radial link. No bound on the rapidity of the untouched endpoint is used. -/
theorem radialLink_le_of_short_displacement (g h k : LorentzSpin)
    {a R : ℝ} (ha : 0 ≤ a) (hR : relativeRapidity g h ≤ R) :
    Real.exp (-a * relativeRapidity h k) ≤
      Real.exp (a * (R + Real.log 4)) * Real.exp (-a * relativeRapidity g k) := by
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have ht := relativeRapidity_le_short_path_step g h k
  nlinarith [mul_nonneg ha (sub_nonneg.mpr hR),
    mul_nonneg ha (sub_nonneg.mpr ht)]

/-- In the all-short active square, the four gauge-to-active radial
factors leave decay of rate 4a in the surviving anchor. The three
adjacent short links can therefore be reserved for spin-sensitive
integration, rather than used for the radial envelope. -/
theorem squareGaugeRadial_le_of_short_path (x : Fin 4 → LorentzSpin)
    {a R : ℝ} (ha : 0 ≤ a)
    (h01 : relativeRapidity (x 0) (x 1) ≤ R)
    (h12 : relativeRapidity (x 1) (x 2) ≤ R)
    (h23 : relativeRapidity (x 2) (x 3) ≤ R) :
    (∏ i : Fin 4, Real.exp (-a * lorentzRapidity (x i))) ≤
      Real.exp (a * (R + Real.log 4)) ^ 6 * Real.exp (-(4 * a) * lorentzRapidity (x 0)) := by
  let b := Real.exp (a * (R + Real.log 4))
  let w (i : Fin 4) := Real.exp (-a * lorentzRapidity (x i))
  have step (i j : Fin 4) (hij : relativeRapidity (x i) (x j) ≤ R) : w j ≤ b * w i := by
    simpa [b, w, relativeRapidity, lorentzRapidity_inv] using
      radialLink_le_of_short_displacement (x i) (x j) 1 ha hij
  have hb : 0 ≤ b := (Real.exp_pos _).le
  have hw (i : Fin 4) : 0 ≤ w i := (Real.exp_pos _).le
  have h1 := step 0 1 h01
  have h2 : w 2 ≤ b * (b * w 0) :=
    (step 1 2 h12).trans (mul_le_mul_of_nonneg_left h1 hb)
  have h3 : w 3 ≤ b * (b * (b * w 0)) :=
    (step 2 3 h23).trans (mul_le_mul_of_nonneg_left h2 hb)
  change (∏ i : Fin 4, w i) ≤ b ^ 6 * _
  have hprod : (∏ i : Fin 4, w i) ≤
      ∏ i : Fin 4, (![w 0, b * w 0, b * (b * w 0), b * (b * (b * w 0))] : Fin 4 → ℝ) i := by
    apply Finset.prod_le_prod (fun i _ => hw i)
    intro i _
    fin_cases i <;> first | exact le_rfl | exact h1 | exact h2 | exact h3
  refine hprod.trans_eq ?_
  have hw4 : w 0 ^ 4 = Real.exp (-(4 * a) * lorentzRapidity (x 0)) := by
    dsimp only [w]
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  rw [← hw4]
  simp only [Fin.prod_univ_succ, Fin.prod_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ]
  ring

end SpinSummability.GrowingCut
