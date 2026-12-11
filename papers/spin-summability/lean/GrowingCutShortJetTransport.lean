import GrowingCutShortPairDiff
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Transport of the physical infinitesimal action

The group changes a generator by the exact adjoint matrix. The
projective skew identity therefore extends to any two physical jets
independently transported by Lorentz matrices.
-/
namespace SpinSummability.GrowingCut
open Complex Matrix MeasureTheory
open scoped Matrix

def JetDirection.matrix (D : JetDirection) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![D.a,D.u;D.v,-D.a]

@[simp] theorem JetDirection.matrix_trace (D : JetDirection) : D.matrix.trace = 0 := by
  simp [JetDirection.matrix, Matrix.trace_fin_two_of]

def JetDirection.ofTraceZero (A : Matrix (Fin 2) (Fin 2) ℂ) : JetDirection :=
  ⟨A 0 0, A 0 1, A 1 0⟩

theorem JetDirection.ofTraceZero_matrix (A : Matrix (Fin 2) (Fin 2) ℂ)
    (hA : A.trace = 0) : (JetDirection.ofTraceZero A).matrix = A := by
  rw [Matrix.trace_fin_two] at hA
  ext i j
  fin_cases i <;> fin_cases j <;> simp [JetDirection.ofTraceZero, JetDirection.matrix]
  linear_combination -hA

noncomputable def JetDirection.ad (g : LorentzSpin) (D : JetDirection) : JetDirection :=
  JetDirection.ofTraceZero (g.val * D.matrix * (g⁻¹ : LorentzSpin).val)

theorem JetDirection.ad_matrix (g : LorentzSpin) (D : JetDirection) :
    (D.ad g).matrix = g.val * D.matrix * (g⁻¹ : LorentzSpin).val := by
  apply JetDirection.ofTraceZero_matrix
  rw [Matrix.trace_mul_comm, ← mul_assoc, ← Matrix.SpecialLinearGroup.coe_mul,
    inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one, one_mul, JetDirection.matrix_trace]

theorem JetDirection.ad_action (g : LorentzSpin) (D : JetDirection) (z : Spinor) :
    g.val • (D.matrix • z) = (D.ad g).matrix • (g.val • z) := by
  rw [← SemigroupAction.mul_smul, ← SemigroupAction.mul_smul, JetDirection.ad_matrix,
    mul_assoc (g.val * D.matrix), ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel,
    Matrix.SpecialLinearGroup.coe_one, mul_one]

theorem JetDirection.action (D : JetDirection) (z : Spinor) :
    D.matrix • z = (D.a * z.1 + D.u * z.2, -D.a * z.2 + D.v * z.1) := by
  rw [Matrix.fin_two_smul_prod]
  simp [JetDirection.matrix, add_comm]

theorem JetDirection.lorentz_vel_zero (D : JetDirection) (z : Spinor) :
    (JetSpinPath.lorentz D.a D.u D.v).vel (0,z) = D.matrix • z := by
  rw [JetSpinPath.lorentz_vel_zero, D.action]

/-- Applying a fixed group matrix to a spinor path applies the same
matrix to its velocity. -/
noncomputable def JetSpinPath.postcompose (P : JetSpinPath) (g : LorentzSpin) : JetSpinPath where
  point p := g.val • P.point p
  vel p := g.val • P.vel p
  continuous_at := by
    have hg : Continuous (fun z : Spinor => g.val • z) := by
      simp_rw [Matrix.fin_two_smul_prod]
      fun_prop
    exact hg.comp P.continuous_at
  continuous_vel := by
    have hg : Continuous (fun z : Spinor => g.val • z) := by
      simp_rw [Matrix.fin_two_smul_prod]
      fun_prop
    exact hg.comp P.continuous_vel
  deriv_fst r z := by
    simp_rw [Matrix.fin_two_smul_prod]
    exact ((P.deriv_fst r z).const_mul (g.val 0 0)).add
      ((P.deriv_snd r z).const_mul (g.val 0 1))
  deriv_snd r z := by
    simp_rw [Matrix.fin_two_smul_prod]
    exact ((P.deriv_fst r z).const_mul (g.val 1 0)).add
      ((P.deriv_snd r z).const_mul (g.val 1 1))
  pos_at r z hz := (JetSpinPath.fixed g).pos_at r _ (P.pos_at r z hz)

private theorem spinorSize_ne_zero_pos {z : Spinor} (hz : z ≠ 0) : 0 < spinorSize z := by
  have h : z.1 ≠ 0 ∨ z.2 ≠ 0 := by
    by_contra! h
    exact hz (Prod.ext h.1 h.2)
  unfold spinorSize
  rcases h with h | h
  · exact add_pos_of_pos_of_nonneg (pow_pos (norm_pos_iff.2 h) _) (sq_nonneg _)
  · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (pow_pos (norm_pos_iff.2 h) _)

private theorem fixed_action_ne_zero (g : LorentzSpin) (z : Spinor) (hz : z ≠ 0) :
    g.val • z ≠ 0 := by
  intro h
  have hp := (JetSpinPath.fixed g).pos_at 0 z (spinorSize_ne_zero_pos hz)
  change 0 < spinorSize (g.val • z) at hp
  simp [h, spinorSize] at hp

private theorem spinorSize_pos_ne_zero {z : Spinor} (hz : 0 < spinorSize z) : z ≠ 0 := by
  intro he
  simp [he,spinorSize] at hz

/-- Exact differentiation of a transported jet. The direction
seen by the original jet is Ad(g) applied to the input direction. -/
theorem spinJet_hasDerivAt_transport (q ρ : ℝ) (e : SpinJetPowers)
    (g : LorentzSpin) (D : JetDirection) (z : Spinor) (hz : 0 < spinorSize z) :
    HasDerivAt (fun r : ℝ => spinJet q ρ e
      (g.val • ((lorentzJetPath D.a D.u D.v r).val • z)))
      (spinJetGenerator q ρ e (D.ad g).a (D.ad g).u (D.ad g).v (g.val • z)) 0 := by
  let P := (JetSpinPath.lorentz D.a D.u D.v).postcompose g
  have hp := P.spinJet_deriv q ρ e 0 z hz
  change HasDerivAt (fun r => spinJet q ρ e (g.val • ((lorentzJetPath D.a D.u D.v r).val • z)))
    (spinJetDiff q ρ e (g.val • (JetSpinPath.lorentz D.a D.u D.v).point (0,z))
      (g.val • (JetSpinPath.lorentz D.a D.u D.v).vel (0,z))) 0 at hp
  rw [JetSpinPath.lorentz_point_zero, D.lorentz_vel_zero, D.ad_action g z, (D.ad g).action] at hp
  exact hp

/-- A pair remains of degree −4 when the factors are independently
transported. -/
theorem physicalSpinJetPair_transport_weight_four (n d f : ℕ) (ρ : ℝ)
    (e b : SpinJetPowers) (he : e.a + e.b = n + d) (he' : e.c + e.d = d)
    (hb : b.a + b.b = n + f) (hb' : b.c + b.d = f) (g h : LorentzSpin) :
    ProjectiveWeightFour (fun z =>
      star (spinJet (jetWeight n d) ρ e (g.val • z)) * spinJet (jetWeight n f) ρ b (h.val • z)) := by
  intro c z hc hz
  change star (spinJet (jetWeight n d) ρ e (g.val • (c • z))) *
    spinJet (jetWeight n f) ρ b (h.val • (c • z)) = _
  rw [smul_comm g.val c z, smul_comm h.val c z,
    physicalSpinJet_smul n d ρ e he he' c _ hc (fixed_action_ne_zero g z hz),
    physicalSpinJet_smul n f ρ b hb hb' c _ hc (fixed_action_ne_zero h z hz), StarMul.star_mul]
  -- Evaluate the same character on the nonzero highest-weight state
  -- to recover the scalar identity, independently of either jet.
  have hchar : star (spinHomogeneity n ρ c) * spinHomogeneity n ρ c =
      (↑((‖c‖ ^ 4)⁻¹) : ℂ) := by
    have heq := physicalSpinJetPair_weight_four n 0 0 ρ ⟨0,n,0,0⟩ ⟨0,n,0,0⟩
      (by simp) (by simp) (by simp) (by simp) c ((0,1) : Spinor) hc (by simp)
    have hzero : spinJet (jetWeight n 0) ρ ⟨0,n,0,0⟩ ((0,1) : Spinor) = 1 := by
      simp [spinJet,spinJetMonomial,spinJetRadial,unitPhase,spinorSize]
    simpa only [physicalSpinJet_smul n 0 ρ ⟨0,n,0,0⟩ (by simp) (by simp) c (0,1) hc (by simp),
      hzero, mul_one, star_one] using heq
  rw [show ∀ A B C D : ℂ, A * B * (C * D) = (B * C) * (A * D) by intros; ring, hchar]

/-- Integration by parts for independently transported jets. The
directions on the two original states are generally different. -/
theorem physicalSpinJetPair_transported_skew (n d f : ℕ) (ρ : ℝ)
    (e b : SpinJetPowers) (he : e.a + e.b = n + d) (he' : e.c + e.d = d)
    (hb : b.a + b.b = n + f) (hb' : b.c + b.d = f)
    (g h : LorentzSpin) (D : JetDirection) :
    let G := D.ad g
    let H := D.ad h
    (∫ x : SpinRay,
      star (spinJetGenerator (jetWeight n d) ρ e G.a G.u G.v (g.val • spinRayUnitSection x)) *
        spinJet (jetWeight n f) ρ b (h.val • spinRayUnitSection x) +
      star (spinJet (jetWeight n d) ρ e (g.val • spinRayUnitSection x)) *
        spinJetGenerator (jetWeight n f) ρ b H.a H.u H.v (h.val • spinRayUnitSection x)
      ∂spinRayProb) = 0 := by
  let L := JetSpinPath.lorentz D.a D.u D.v
  let P := L.postcompose g
  let T := L.postcompose h
  let F (z : Spinor) := star (spinJet (jetWeight n d) ρ e (g.val • z)) *
    spinJet (jetWeight n f) ρ b (h.val • z)
  have hm₁ : Measurable (fun z : Spinor => spinJet (jetWeight n d) ρ e (g.val • z)) :=
    lorentzSpinPull_measurable g (measurable_spinJet _ _ _)
  have hm₂ : Measurable (fun z : Spinor => spinJet (jetWeight n f) ρ b (h.val • z)) :=
    lorentzSpinPull_measurable h (measurable_spinJet _ _ _)
  have hF : Measurable F := (Complex.continuous_conj.measurable.comp hm₁).mul hm₂
  have hconst : (fun r : ℝ => ∫ x, F (L.point (r, spinRayUnitSection x)) ∂spinRayProb) =
      fun _ : ℝ => ∫ x, F (spinRayUnitSection x) ∂spinRayProb := by
    funext r
    exact projectiveSpinIntegral_transport (lorentzJetPath D.a D.u D.v r) F
      (physicalSpinJetPair_transport_weight_four n d f ρ e b he he' hb hb' g h) hF
  have hdiff := hasDerivAt_projectiveSpinJetPair P T (jetWeight n d) (jetWeight n f) ρ e b
  change HasDerivAt (fun r : ℝ => ∫ x, F (L.point (r, spinRayUnitSection x)) ∂spinRayProb) _ 0 at hdiff
  rw [hconst] at hdiff
  have hz := hdiff.unique (hasDerivAt_const _ _)
  dsimp only [P,T,JetSpinPath.postcompose] at hz
  simp only [L, JetSpinPath.lorentz_point_zero, D.lorentz_vel_zero, D.ad_action] at hz
  simp only [JetDirection.action] at hz
  exact hz

private theorem lorentzGramTrace_re (g : LorentzSpin) :
    (g.valᴴ * g.val).trace.re = ∑ i : Fin 2, ∑ j : Fin 2, ‖g.val j i‖ ^ 2 := by
  change Complex.reLm (∑ i, (g.valᴴ * g.val) i i) = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Matrix.mul_apply, map_sum]
  apply Finset.sum_congr rfl
  intro j _
  change (g.valᴴ i j * g.val j i).re = _
  rw [Matrix.conjTranspose_apply, mul_comm, Complex.star_def, Complex.mul_conj,
    Complex.ofReal_re, Complex.sq_norm]

/-- A rapidity bound controls every entry of the physical matrix. -/
theorem lorentzSpin_entry_norm_le_of_rapidity (g : LorentzSpin) {R : ℝ}
    (hR : lorentzRapidity g ≤ R) (i j : Fin 2) :
    ‖g.val i j‖ ≤ Real.sqrt (2 * Real.cosh R) := by
  obtain ⟨h0,k,l,heq⟩ := lorentz_cartan_intrinsic g
  have hR0 : 0 ≤ R := h0.trans hR
  have hc : Real.cosh (lorentzRapidity g) ≤ Real.cosh R :=
    Real.cosh_le_cosh.mpr (by simpa [abs_of_nonneg h0, abs_of_nonneg hR0] using hR)
  have ht := lorentzGramTrace_cartan g k l _ heq
  rw [lorentzGramTrace_re] at ht
  have hh : ‖g.val i j‖ ^ 2 ≤ ∑ a : Fin 2, ∑ b : Fin 2, ‖g.val b a‖ ^ 2 :=
    (Finset.single_le_sum (fun b _ => sq_nonneg ‖g.val b j‖) (Finset.mem_univ i)).trans
      (Finset.single_le_sum (fun a _ => Finset.sum_nonneg fun b _ => sq_nonneg ‖g.val b a‖)
        (Finset.mem_univ j))
  have hs : ‖g.val i j‖ ^ 2 ≤ 2 * Real.cosh R := by linarith
  exact (Real.sqrt_sq (norm_nonneg _)).ge.trans (Real.sqrt_le_sqrt hs)

theorem lorentzSpin_inv_entry_norm_le_of_rapidity (g : LorentzSpin) {R : ℝ}
    (hR : lorentzRapidity g ≤ R) (i j : Fin 2) :
    ‖(g⁻¹ : LorentzSpin).val i j‖ ≤ Real.sqrt (2 * Real.cosh R) := by
  rw [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
  fin_cases i <;> fin_cases j
  · exact lorentzSpin_entry_norm_le_of_rapidity g hR 1 1
  · change ‖-(g.val 0 1)‖ ≤ _
    rw [norm_neg]
    exact lorentzSpin_entry_norm_le_of_rapidity g hR 0 1
  · change ‖-(g.val 1 0)‖ ≤ _
    rw [norm_neg]
    exact lorentzSpin_entry_norm_le_of_rapidity g hR 1 0
  · exact lorentzSpin_entry_norm_le_of_rapidity g hR 0 0

private theorem twoMatrix_mul_entry_norm_le
    (A B : Matrix (Fin 2) (Fin 2) ℂ) (X Y : ℝ) (hX : 0 ≤ X)
    (ha : ∀ i j, ‖A i j‖ ≤ X) (hb : ∀ i j, ‖B i j‖ ≤ Y) (i j : Fin 2) :
    ‖(A * B) i j‖ ≤ 2 * X * Y := by
  rw [Matrix.mul_apply]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _k : Fin 2, X * Y := Finset.sum_le_sum fun k _ => by
      rw [norm_mul]
      exact mul_le_mul (ha i k) (hb k j) (norm_nonneg _) hX
    _ = _ := by simp [mul_assoc]

private theorem JetDirection.matrix_entry_norm_le (D : JetDirection) (i j : Fin 2) :
    ‖D.matrix i j‖ ≤ D.size := by
  fin_cases i <;> fin_cases j <;> simp [JetDirection.matrix, JetDirection.size] <;>
    linarith [norm_nonneg D.a, norm_nonneg D.u, norm_nonneg D.v]

/-- Bounded rapidity gives a spin-independent bound on the transported
generator coordinates. -/
theorem JetDirection.ad_size_le_of_rapidity (D : JetDirection) (g : LorentzSpin)
    {R : ℝ} (hR : lorentzRapidity g ≤ R) :
    (D.ad g).size ≤ (1 + 24 * Real.cosh R) * D.size := by
  let B := Real.sqrt (2 * Real.cosh R)
  have hB : 0 ≤ B := Real.sqrt_nonneg _
  have hB₂ : B ^ 2 = 2 * Real.cosh R := Real.sq_sqrt (by positivity [Real.cosh_pos R])
  have hD : 1 ≤ D.size := by unfold JetDirection.size; linarith [norm_nonneg D.a, norm_nonneg D.u, norm_nonneg D.v]
  have he (i j : Fin 2) : ‖(g.val * D.matrix * (g⁻¹ : LorentzSpin).val) i j‖ ≤
      8 * Real.cosh R * D.size := by
    have h₁ := twoMatrix_mul_entry_norm_le g.val D.matrix B D.size hB
      (lorentzSpin_entry_norm_le_of_rapidity g hR) D.matrix_entry_norm_le
    have h₂ := twoMatrix_mul_entry_norm_le (g.val * D.matrix) (g⁻¹ : LorentzSpin).val
      (2 * B * D.size) B (by positivity) h₁ (lorentzSpin_inv_entry_norm_le_of_rapidity g hR) i j
    convert h₂ using 1
    calc
      _ = 4 * (2 * Real.cosh R) * D.size := by ring
      _ = 4 * B ^ 2 * D.size := by rw [hB₂]
      _ = _ := by ring
  let A := g.val * D.matrix * (g⁻¹ : LorentzSpin).val
  change 1 + ‖A 0 0‖ + ‖A 0 1‖ + ‖A 1 0‖ ≤ _
  calc
    _ ≤ 1 + 24 * Real.cosh R * D.size := by linarith only [he 0 0, he 0 1, he 1 0]
    _ ≤ _ := by linarith only [hD]

end SpinSummability.GrowingCut
