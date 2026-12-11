import GrowingCutShortOverlap
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# From transported bivector mismatch to a physical phase gap

The standard pole is represented by the traceless involution H.
The separating generator is the normalized complex-adjoint dual of
the difference of the two transported involutions. Its trace pairing
is purely imaginary, so the Immirzi-dependent real component drops out.
-/
namespace SpinSummability.GrowingCut
open Complex Matrix
open scoped Matrix

abbrev SpinMatrix := Matrix (Fin 2) (Fin 2) ℂ

def poleInvolution : SpinMatrix := !![1,0;0,-1]

noncomputable def poleBivector (g : LorentzSpin) : SpinMatrix :=
  (g⁻¹ : LorentzSpin).val * poleInvolution * g.val

noncomputable def spinMatrixSqSize (A : SpinMatrix) : ℝ :=
  ∑ i : Fin 2, ∑ j : Fin 2, ‖A i j‖ ^ 2

noncomputable def poleBivectorMismatch (g h : LorentzSpin) : ℝ :=
  Real.sqrt (spinMatrixSqSize (poleBivector g - poleBivector h))

theorem spinMatrixSqSize_nonneg (A : SpinMatrix) : 0 ≤ spinMatrixSqSize A :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem spinMatrix_entry_norm_le (A : SpinMatrix) (i j : Fin 2) :
    ‖A i j‖ ≤ Real.sqrt (spinMatrixSqSize A) := by
  have h : ‖A i j‖ ^ 2 ≤ spinMatrixSqSize A :=
    (Finset.single_le_sum (fun j _ => sq_nonneg ‖A i j‖) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg ‖A i j‖)
        (Finset.mem_univ i))
  exact (Real.sqrt_sq (norm_nonneg _)).ge.trans (Real.sqrt_le_sqrt h)

theorem trace_mul_conjTranspose_sqSize (A : SpinMatrix) :
    (A * Aᴴ).trace = (↑(spinMatrixSqSize A) : ℂ) := by
  unfold Matrix.trace spinMatrixSqSize
  push_cast
  apply Finset.sum_congr rfl
  intro i _
  change (A * Aᴴ) i i = _
  rw [Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro j _
  rw [Matrix.conjTranspose_apply, Complex.star_def, Complex.mul_conj, ← Complex.sq_norm,
    Complex.ofReal_pow]

@[simp] theorem poleInvolution_trace : poleInvolution.trace = 0 := by
  simp [poleInvolution, Matrix.trace_fin_two_of]

@[simp] theorem poleBivector_trace (g : LorentzSpin) : (poleBivector g).trace = 0 := by
  unfold poleBivector
  rw [Matrix.trace_mul_comm, ← mul_assoc, ← Matrix.SpecialLinearGroup.coe_mul,
    mul_inv_cancel, Matrix.SpecialLinearGroup.coe_one, one_mul, poleInvolution_trace]

private theorem poleInvolution_trace_mul (A : SpinMatrix) (hA : A.trace = 0) :
    (poleInvolution * A).trace = 2 * A 0 0 := by
  rw [Matrix.trace_fin_two] at hA ⊢
  simp [poleInvolution, Matrix.mul_apply, Fin.sum_univ_two]
  linear_combination -hA

/-- The diagonal entry in the transported generator is one half
of the trace pairing with the transported pole involution. -/
theorem JetDirection.ad_a_eq_trace_pair (D : JetDirection) (g : LorentzSpin) :
    (D.ad g).a = (poleBivector g * D.matrix).trace / 2 := by
  have ht : (poleBivector g * D.matrix).trace =
      (poleInvolution * (D.ad g).matrix).trace := by
    rw [poleBivector, D.ad_matrix]
    calc
      _ = ((((g⁻¹ : LorentzSpin).val) * (poleInvolution * (g.val * D.matrix)))).trace := by
        simp only [mul_assoc]
      _ = ((poleInvolution * (g.val * D.matrix)) * (g⁻¹ : LorentzSpin).val).trace :=
        Matrix.trace_mul_comm _ _
      _ = _ := by simp only [mul_assoc]
  rw [ht, poleInvolution_trace_mul _ (JetDirection.matrix_trace _)]
  change _ = (2 : ℂ) * (D.ad g).a / 2
  ring

theorem jetPolePhaseRate_im (n : ℕ) (ρ : ℝ) (a : ℂ) :
    (jetPolePhaseRate n ρ a).im =
      -(n : ℝ) * a.im - (2 * ρ * (n : ℝ) / ((n : ℝ) + 2)) * a.re := by
  have hB : (n : ℝ) + 2 ≠ 0 := by positivity
  have hquot : (2 : ℂ) / ((n : ℂ) + 2) - 1 =
      (↑(2 / ((n : ℝ) + 2) - 1) : ℂ) := by push_cast; ring
  unfold jetPolePhaseRate
  rw [hquot]
  simp only [Complex.add_re, Complex.mul_re, Complex.add_im, Complex.mul_im, Complex.neg_re,
    Complex.neg_im, Complex.star_def, Complex.conj_re, Complex.conj_im, Complex.natCast_re,
    Complex.natCast_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_zero, add_zero, mul_one, sub_self]
  field_simp
  ring

/-- The normalized dual separates any two distinct pole bivectors
with an exact phase gap and generator size at most four. -/
theorem poleBivectorMismatch_exists_direction (n : ℕ) (ρ : ℝ) (g h : LorentzSpin)
    (hgap : 0 < poleBivectorMismatch g h) :
    ∃ D : JetDirection, D.size ≤ 4 ∧
      ‖jetPoleGap n ρ D g h‖ = (n : ℝ) * poleBivectorMismatch g h / 2 := by
  let A := poleBivector g - poleBivector h
  let δ := poleBivectorMismatch g h
  let Z : SpinMatrix := ((I / (δ : ℂ)) : ℂ) • Aᴴ
  have hδ : 0 < δ := hgap
  have hδC : (δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hδ.ne'
  have hs : δ ^ 2 = spinMatrixSqSize A := Real.sq_sqrt (spinMatrixSqSize_nonneg _)
  have hA : A.trace = 0 := by simp [A, Matrix.trace_sub]
  have hZ : Z.trace = 0 := by simp [Z, Matrix.trace_smul, Matrix.trace_conjTranspose, hA]
  let D := JetDirection.ofTraceZero Z
  have hD : D.matrix = Z := JetDirection.ofTraceZero_matrix Z hZ
  have he (i j : Fin 2) : ‖Z i j‖ ≤ 1 := by
    change ‖(I / (δ : ℂ)) * Aᴴ i j‖ ≤ _
    rw [norm_mul, norm_div, Complex.norm_I, Complex.norm_real, Real.norm_of_nonneg hδ.le,
      Matrix.conjTranspose_apply, norm_star]
    calc
      _ ≤ (1 / δ) * δ := mul_le_mul_of_nonneg_left (spinMatrix_entry_norm_le A j i) (by positivity)
      _ = _ := by rw [one_div, inv_mul_cancel₀ hδ.ne']
  have hpair : (A * D.matrix).trace = (δ : ℂ) * I := by
    rw [hD]
    change (A * ((I / (δ : ℂ)) • Aᴴ)).trace = _
    rw [Matrix.mul_smul, Matrix.trace_smul, trace_mul_conjTranspose_sqSize, ← hs]
    simp only [smul_eq_mul, Complex.ofReal_pow]
    field_simp
  have hTrace : (D.ad g).a - (D.ad h).a = (δ : ℂ) * I / 2 := by
    rw [D.ad_a_eq_trace_pair, D.ad_a_eq_trace_pair, ← sub_div, ← Matrix.trace_sub, ← Matrix.sub_mul]
    change (A * D.matrix).trace / 2 = _
    rw [hpair]
  have hre := congrArg Complex.re hTrace
  have him := congrArg Complex.im hTrace
  simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.div_ofNat_re,
    mul_zero, mul_one, zero_div, sub_self] at hre
  simp only [Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, Complex.div_ofNat_im, mul_zero, mul_one,
    add_zero] at him
  have hgap_re : (jetPoleGap n ρ D g h).re = 0 := by
    simp only [jetPoleGap, Complex.sub_re, jetPolePhaseRate_re, sub_self]
  have hgap_im : (jetPoleGap n ρ D g h).im = -((n : ℝ) * δ / 2) := by
    simp only [jetPoleGap, Complex.sub_im, jetPolePhaseRate_im]
    linear_combination -(n : ℝ) * him - (2 * ρ * (n : ℝ) / ((n : ℝ) + 2)) * hre
  have hh : jetPoleGap n ρ D g h = (↑(-((n : ℝ) * δ / 2)) : ℂ) * I := by
    apply Complex.ext
    · rw [hgap_re]
      simp [Complex.mul_re]
    · rw [hgap_im]
      simp [Complex.mul_im]
  refine ⟨D, ?_, ?_⟩
  · change 1 + ‖Z 0 0‖ + ‖Z 0 1‖ + ‖Z 1 0‖ ≤ 4
    linarith only [he 0 0, he 0 1, he 1 0]
  · rw [hh, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_neg,
      abs_of_nonneg (by positivity : 0 ≤ (n : ℝ) * δ / 2)]

/-- Geometric form of short-wedge suppression. The transported
bivector mismatch enters linearly in the denominator of each
inverse power. -/
theorem coherentLorentzWedge_le_bivectorMismatch (n N : ℕ) (hn : 0 < n) (γ R : ℝ)
    (g : LorentzSpin) (hg : lorentzRapidity g ≤ R) (u v : Spinor)
    (hu : spinorSize u = 1) (hv : spinorSize v = 1)
    (hδ : 0 < poleBivectorMismatch
      (includeSpinRotation (coherentPoleFrame u hu))
      (includeSpinRotation (coherentPoleFrame v hv) * g)) :
    let δ := poleBivectorMismatch (includeSpinRotation (coherentPoleFrame u hu))
      (includeSpinRotation (coherentPoleFrame v hv) * g)
    ‖coherentLorentzWedge n (γ * n / 2) g u v‖ ≤ jetProjectiveBudget N *
      (2048 * (1 + |γ| + (N : ℝ)) * (1 + 24 * Real.cosh R) * jetRoot n / ((n : ℝ) * δ)) ^ N := by
  let G := includeSpinRotation (coherentPoleFrame u hu)
  let H := includeSpinRotation (coherentPoleFrame v hv) * g
  let δ := poleBivectorMismatch G H
  have hδ' : 0 < δ := hδ
  obtain ⟨D, hD, hgap⟩ := poleBivectorMismatch_exists_direction n (γ * n / 2) G H hδ'
  have hgap' : 0 < ‖jetPoleGap n (γ * n / 2) D G H‖ := by
    rw [hgap]
    change 0 < (n : ℝ) * δ / 2
    exact div_pos (mul_pos (by exact_mod_cast hn) hδ') (by norm_num)
  have he := coherentLorentzWedge_le_frame_phaseGap n N γ R D g hg u v hu hv hgap'
  change _ ≤ jetProjectiveBudget N *
    (2 * (128 * (1 + |γ| + (N : ℝ)) * ((1 + 24 * Real.cosh R) * D.size) * jetRoot n) /
      ‖jetPoleGap n (γ * n / 2) D G H‖) ^ N at he
  rw [hgap] at he
  refine he.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (by unfold JetDirection.size; positivity [jetRoot_pos n, Real.cosh_pos R]) ?_ _) (by
    unfold jetProjectiveBudget
    positivity))
  have hpos : 0 < (n : ℝ) * δ := mul_pos (by exact_mod_cast hn) hδ'
  rw [div_div_eq_mul_div, div_le_div_iff_of_pos_right hpos]
  have hK : 0 ≤ 128 * (1 + |γ| + (N : ℝ)) * (1 + 24 * Real.cosh R) * jetRoot n := by
    positivity [jetRoot_pos n, Real.cosh_pos R]
  nlinarith only [mul_le_mul_of_nonneg_left hD hK]

/-- Outside the matching tube of radius L/√(n+2), the wedge is
bounded by a constant times L⁻ᴺ. -/
theorem coherentLorentzWedge_le_outside_bivectorTube (n N : ℕ) (hn : 0 < n) (γ R L : ℝ)
    (g : LorentzSpin) (hg : lorentzRapidity g ≤ R) (u v : Spinor)
    (hu : spinorSize u = 1) (hv : spinorSize v = 1) (hL : 0 < L)
    (hδ : L / jetRoot n ≤ poleBivectorMismatch
      (includeSpinRotation (coherentPoleFrame u hu))
      (includeSpinRotation (coherentPoleFrame v hv) * g)) :
    ‖coherentLorentzWedge n (γ * n / 2) g u v‖ ≤ jetProjectiveBudget N *
      (6144 * (1 + |γ| + (N : ℝ)) * (1 + 24 * Real.cosh R) / L) ^ N := by
  let δ := poleBivectorMismatch (includeSpinRotation (coherentPoleFrame u hu))
      (includeSpinRotation (coherentPoleFrame v hv) * g)
  have hr : 0 < jetRoot n := jetRoot_pos n
  have hδ₀ : 0 < δ := (div_pos hL hr).trans_le hδ
  have he := coherentLorentzWedge_le_bivectorMismatch n N hn γ R g hg u v hu hv hδ₀
  let A := 2048 * (1 + |γ| + (N : ℝ)) * (1 + 24 * Real.cosh R)
  have hA : 0 ≤ A := by dsimp [A]; positivity [Real.cosh_pos R]
  have hnpos : 0 < (n : ℝ) := by exact_mod_cast hn
  have hn₁ : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn.ne'
  have hx : jetRoot n / ((n : ℝ) * δ) ≤ 3 / L := by
    apply (div_le_div_iff₀ (mul_pos hnpos hδ₀) hL).2
    have ht := (div_le_iff₀ hr).mp hδ
    calc
      _ ≤ jetRoot n * (δ * jetRoot n) := mul_le_mul_of_nonneg_left ht hr.le
      _ = ((n : ℝ) + 2) * δ := by
        rw [show jetRoot n * (δ * jetRoot n) = (jetRoot n)^2 * δ by ring, jetRoot_sq]
      _ ≤ _ := by
        have h : (n : ℝ) + 2 ≤ 3 * n := by linarith
        nlinarith [mul_le_mul_of_nonneg_right h hδ₀.le]
  refine he.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ _) (by
    unfold jetProjectiveBudget; positivity))
  change A * jetRoot n / ((n : ℝ) * δ) ≤ _
  rw [mul_div_assoc]
  calc
    _ ≤ A * (3 / L) := mul_le_mul_of_nonneg_left hx hA
    _ = _ := by unfold A; ring

/-- Covariance of the matching coordinate under right group action. -/
theorem poleBivector_mul (g h : LorentzSpin) :
    poleBivector (g * h) = (h⁻¹ : LorentzSpin).val * poleBivector g * h.val := by
  simp only [poleBivector, _root_.mul_inv_rev, Matrix.SpecialLinearGroup.coe_mul, mul_assoc]

theorem poleBivector_sq (g : LorentzSpin) : poleBivector g * poleBivector g = 1 := by
  have hH : poleInvolution * poleInvolution = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [poleInvolution, Matrix.mul_apply, Fin.sum_univ_two]
  have hg : g.val * (g⁻¹ : LorentzSpin).val = 1 := by
    rw [← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel, Matrix.SpecialLinearGroup.coe_one]
  have hg' : (g⁻¹ : LorentzSpin).val * g.val = 1 := by
    rw [← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one]
  unfold poleBivector
  calc
    _ = (g⁻¹ : LorentzSpin).val * poleInvolution *
        (g.val * (g⁻¹ : LorentzSpin).val) * poleInvolution * g.val := by noncomm_ring
    _ = _ := by rw [hg, mul_one, mul_assoc _ poleInvolution poleInvolution, hH, mul_one, hg']

@[simp] theorem poleBivector_one : poleBivector (1 : LorentzSpin) = poleInvolution := by
  simp [poleBivector]

private theorem poleBivector_left_mul (g : LorentzSpin) :
    g.val * poleBivector g = poleInvolution * g.val := by
  have hg : g.val * (g⁻¹ : LorentzSpin).val = 1 := by
    rw [← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel, Matrix.SpecialLinearGroup.coe_one]
  unfold poleBivector
  rw [← mul_assoc, ← mul_assoc, hg, one_mul]

private theorem poleInvolution_commutator (g : LorentzSpin) :
    poleInvolution * g.val - g.val * poleInvolution = !![0,2*g.val 0 1;-2*g.val 1 0,0] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two] <;>
    simp [poleInvolution] <;> ring

/-- Exact centralizer of the standard pole. The four real transverse
coordinates are precisely the two complex off-diagonal entries. -/
theorem poleBivector_eq_pole_iff (g : LorentzSpin) :
    poleBivector g = poleInvolution ↔ g.val 0 1 = 0 ∧ g.val 1 0 = 0 := by
  have hcomm : g.val * (poleBivector g - poleInvolution) =
      !![0,2*g.val 0 1;-2*g.val 1 0,0] := by
    rw [mul_sub, poleBivector_left_mul, poleInvolution_commutator]
  constructor
  · intro hg
    rw [hg, sub_self, mul_zero] at hcomm
    have h₁ := congrArg (fun A : SpinMatrix => A 0 1) hcomm
    have h₂ := congrArg (fun A : SpinMatrix => A 1 0) hcomm
    change 0 = 2 * g.val 0 1 at h₁
    change 0 = -2 * g.val 1 0 at h₂
    exact ⟨by linear_combination -h₁ / 2, by linear_combination h₂ / 2⟩
  · rintro ⟨h₁,h₂⟩
    rw [h₁, h₂, mul_zero, mul_zero] at hcomm
    have hz : (!![0,0;0,0] : SpinMatrix) = 0 := by
      ext i j
      fin_cases i <;> fin_cases j <;> rfl
    rw [hz] at hcomm
    have hg : (g⁻¹ : LorentzSpin).val * g.val = 1 := by
      rw [← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one]
    have he := congrArg (fun A : SpinMatrix => (g⁻¹ : LorentzSpin).val * A) hcomm
    change (g⁻¹ : LorentzSpin).val * (g.val * (poleBivector g - poleInvolution)) =
      (g⁻¹ : LorentzSpin).val * 0 at he
    rw [← mul_assoc, hg, one_mul, mul_zero] at he
    exact sub_eq_zero.mp he

/-- Quantitative version: on a bounded-rapidity region, the
geometric tube at the standard pole is contained in a tube
controlling both off-diagonal complex coordinates. -/
theorem poleBivectorMismatch_controls_offDiagonal (g : LorentzSpin) {R : ℝ}
    (hg : lorentzRapidity g ≤ R) :
    let B := Real.sqrt (2 * Real.cosh R)
    ‖g.val 0 1‖ ≤ B * poleBivectorMismatch g 1 ∧
      ‖g.val 1 0‖ ≤ B * poleBivectorMismatch g 1 := by
  let B := Real.sqrt (2 * Real.cosh R)
  let δ := poleBivectorMismatch g 1
  let A := poleBivector g - poleInvolution
  have hδ : 0 ≤ δ := Real.sqrt_nonneg _
  have hcomm : g.val * A = !![0,2*g.val 0 1;-2*g.val 1 0,0] := by
    dsimp only [A]
    rw [mul_sub, poleBivector_left_mul, poleInvolution_commutator]
  have ha (i j : Fin 2) : ‖A i j‖ ≤ δ := by
    unfold δ poleBivectorMismatch
    rw [poleBivector_one]
    exact spinMatrix_entry_norm_le A _ _
  have hall (i j : Fin 2) : ‖(g.val * A) i j‖ ≤ 2 * (B * δ) := by
    rw [Matrix.mul_apply]
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _k : Fin 2, B * δ := Finset.sum_le_sum fun k _ => by
        rw [norm_mul]
        exact mul_le_mul (lorentzSpin_entry_norm_le_of_rapidity g hg i k) (ha k j)
          (norm_nonneg _) (Real.sqrt_nonneg _)
      _ = _ := by simp [Finset.sum_const, nsmul_eq_mul]
  have h₁ := hall 0 1
  have h₂ := hall 1 0
  rw [hcomm] at h₁ h₂
  change ‖(2 : ℂ) * g.val 0 1‖ ≤ _ at h₁
  change ‖(-2 : ℂ) * g.val 1 0‖ ≤ _ at h₂
  simp only [norm_mul, norm_neg, Complex.norm_ofNat] at h₁ h₂
  exact ⟨by linarith only [h₁], by linarith only [h₂]⟩

end SpinSummability.GrowingCut
