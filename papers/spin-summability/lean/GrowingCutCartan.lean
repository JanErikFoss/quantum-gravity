import Mathlib.MeasureTheory.Group.Integral
import GrowingCutRadial
import Mathlib.Analysis.SpecialFunctions.Arcosh
import Mathlib.Analysis.Matrix.PosDef
import GrowingCutSpinorOrbit

/-! Cartan decomposition of the actual two-by-two Lorentz spin group, in the
axis convention used by the coherent-wedge estimates. -/
namespace SpinSummability.GrowingCut

open Matrix Complex
open scoped Matrix

abbrev LorentzSpin := Matrix.SpecialLinearGroup (Fin 2) ℂ

noncomputable def spinBoostMatrix (r : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.diagonal ![(Real.exp (-r/2) : ℂ), (Real.exp (r/2) : ℂ)]

theorem spinBoostMatrix_action (r : ℝ) (z : Spinor) :
    spinBoostMatrix r • z = axisBoost r z := by
  rw [Matrix.fin_two_smul_prod]
  simp [spinBoostMatrix, axisBoost]

theorem spinBoostMatrix_star (r : ℝ) : (spinBoostMatrix r)ᴴ = spinBoostMatrix r := by
  unfold spinBoostMatrix
  rw [Matrix.diagonal_conjTranspose]
  congr 1
  funext i
  fin_cases i
  · exact Complex.conj_ofReal _
  · exact Complex.conj_ofReal _

theorem spinBoostMatrix_mul (r s : ℝ) :
    spinBoostMatrix r * spinBoostMatrix s = spinBoostMatrix (r+s) := by
  unfold spinBoostMatrix
  rw [Matrix.diagonal_mul_diagonal]
  congr 1
  funext i
  fin_cases i
  · change (Real.exp (-r/2) : ℂ) * (Real.exp (-s/2) : ℂ) =
      (Real.exp (-(r+s)/2) : ℂ)
    rw [← Complex.ofReal_mul, ← Real.exp_add, show -r/2 + -s/2 = -(r+s)/2 by ring]
  · change (Real.exp (r/2) : ℂ) * (Real.exp (s/2) : ℂ) =
      (Real.exp ((r+s)/2) : ℂ)
    rw [← Complex.ofReal_mul, ← Real.exp_add, show r/2 + s/2 = (r+s)/2 by ring]

theorem spinBoostMatrix_zero : spinBoostMatrix 0 = 1 := by
  unfold spinBoostMatrix
  rw [← Matrix.diagonal_one]
  congr 1
  funext i
  fin_cases i <;> simp

theorem spinBoostMatrix_det (r : ℝ) : (spinBoostMatrix r).det = 1 := by
  rw [spinBoostMatrix, Matrix.det_diagonal, Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, ← Complex.ofReal_mul, ← Real.exp_add]
  rw [show -r/2+r/2 = 0 by ring, Real.exp_zero, Complex.ofReal_one]

theorem spinBoostMatrix_inv_mul (r : ℝ) :
    spinBoostMatrix (-r) * spinBoostMatrix r = 1 := by
  rw [spinBoostMatrix_mul, neg_add_cancel, spinBoostMatrix_zero]

theorem spinBoostMatrix_mul_inv (r : ℝ) :
    spinBoostMatrix r * spinBoostMatrix (-r) = 1 := by
  rw [spinBoostMatrix_mul, add_neg_cancel, spinBoostMatrix_zero]

private theorem spinBoostMatrix_conj_flip (r : ℝ) :
    (!![0,1;-1,0] : Matrix (Fin 2) (Fin 2) ℂ) * spinBoostMatrix (-r) *
      (!![0,-1;1,0] : Matrix (Fin 2) (Fin 2) ℂ) = spinBoostMatrix r := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [spinBoostMatrix, Matrix.mul_apply, Matrix.vecMul_diagonal, Fin.sum_univ_two]

private theorem diagonal_phase_det_one
    (V : Matrix.unitaryGroup (Fin 2) ℂ) (d : Fin 2 → ℂ) :
    ∃ U : SpinRotation,
      U.valᴴ * (V.val * diagonal d * V.valᴴ) * U.val = diagonal d := by
  let t := V.val.det
  have hV : V.valᴴ * V.val = 1 := Matrix.mem_unitaryGroup_iff'.mp V.prop
  have hdet := congrArg Matrix.det hV
  have ht : star t * t = 1 := by
    simpa only [t, Matrix.det_mul, Matrix.det_conjTranspose, Matrix.det_one] using hdet
  let P : Matrix (Fin 2) (Fin 2) ℂ := diagonal ![star t, 1]
  have hP : Pᴴ * P = 1 := by
    change (diagonal ![star t, 1])ᴴ * diagonal ![star t, 1] = _
    have hPstar : (diagonal ![star t, 1] : Matrix (Fin 2) (Fin 2) ℂ)ᴴ =
        diagonal ![t, 1] := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.conjTranspose_apply]
    rw [hPstar, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    funext i
    fin_cases i
    · change t * star t = 1
      rw [mul_comm, ht]
    · exact mul_one 1
  have hPd : P.det = star t := by
    simp [P, Matrix.det_diagonal, Fin.prod_univ_two]
  have hPV : (V.val*P)ᴴ*(V.val*P) = 1 := by
    rw [Matrix.conjTranspose_mul]
    calc
      _ = Pᴴ * (V.valᴴ * V.val) * P := by noncomm_ring
      _ = _ := by rw [hV, mul_one, hP]
  have hdet' : (V.val*P).det = 1 := by
    rw [Matrix.det_mul,hPd, mul_comm]
    exact ht
  refine ⟨⟨V.val * P, Matrix.mem_specialUnitaryGroup_iff.mpr
    ⟨Matrix.mem_unitaryGroup_iff'.mpr hPV,hdet'⟩⟩, ?_⟩
  change (V.val*P)ᴴ * (V.val * diagonal d * V.valᴴ) * (V.val*P) = _
  rw [Matrix.conjTranspose_mul]
  calc
    _ = Pᴴ * (V.valᴴ*V.val) * diagonal d * (V.valᴴ*V.val) * P := by noncomm_ring
    _ = Pᴴ * diagonal d * P := by rw [hV, mul_one, mul_one]
    _ = Pᴴ * P * diagonal d := by
      have hcomm : diagonal d * P = P * diagonal d := by
        unfold P
        rw [diagonal_mul_diagonal,diagonal_mul_diagonal]
        congr 1
        funext i
        exact mul_comm _ _
      rw [mul_assoc,hcomm, ← mul_assoc]
    _ = _ := by rw [hP, one_mul]

private theorem lorentz_cartan_signed (g : LorentzSpin) :
    ∃ (k l : SpinRotation) (r : ℝ),
      g.val = k.val * spinBoostMatrix r * l.val := by
  let G := g.valᴴ * g.val
  have hg : g.val.det = 1 := g.prop
  have hG : G.IsHermitian := Matrix.isHermitian_conjTranspose_mul_self g.val
  let ev := hG.eigenvalues
  have hdet : G.det = 1 := by simp [G, Matrix.det_mul, Matrix.det_conjTranspose, hg]
  have hprod : ev 0 * ev 1 = 1 := by
    apply Complex.ofReal_injective
    simpa only [ev, Complex.ofReal_mul, Complex.ofReal_one, Fin.prod_univ_two] using
      hG.det_eq_prod_eigenvalues.symm.trans hdet
  have hp (i : Fin 2) : 0 < ev i := by
    have hn : 0 ≤ ev i := Matrix.eigenvalues_conjTranspose_mul_self_nonneg g.val i
    apply lt_of_le_of_ne hn
    intro he
    fin_cases i
    · change 0 = ev 0 at he
      rw [← he, zero_mul] at hprod
      norm_num at hprod
    · change 0 = ev 1 at he
      rw [← he, mul_zero] at hprod
      norm_num at hprod
  have hs := hG.spectral_theorem
  let V := hG.eigenvectorUnitary
  have hV : G = V.val * diagonal (fun i => (ev i : ℂ)) * V.valᴴ := by
    simpa only [V, ev, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Function.comp_def] using hs
  obtain ⟨U,hU⟩ := diagonal_phase_det_one V (fun i => (ev i : ℂ))
  rw [← hV] at hU
  let r := -Real.log (ev 0)
  have hr₀ : Real.exp (-r) = ev 0 := by
    simpa [r] using Real.exp_log (hp 0)
  have hr₁ : Real.exp r = ev 1 := by
    change Real.exp (-Real.log (ev 0)) = ev 1
    rw [Real.exp_neg, Real.exp_log (hp 0)]
    exact inv_eq_of_mul_eq_one_right hprod
  have hdiag : diagonal (fun i => (ev i : ℂ)) = spinBoostMatrix r * spinBoostMatrix r := by
    rw [spinBoostMatrix_mul]
    unfold spinBoostMatrix
    congr 1
    funext i
    fin_cases i
    · change (ev 0 : ℂ) = (Real.exp (-(r+r)/2) : ℂ)
      rw [show -(r+r)/2 = -r by ring, hr₀]
    · change (ev 1 : ℂ) = (Real.exp ((r+r)/2) : ℂ)
      rw [show (r+r)/2 = r by ring, hr₁]
  rw [hdiag] at hU
  let A := g.val * U.val * spinBoostMatrix (-r)
  have hA : Aᴴ * A = 1 := by
    unfold A
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, spinBoostMatrix_star]
    calc
      _ = spinBoostMatrix (-r) * (U.valᴴ * G * U.val) * spinBoostMatrix (-r) := by
        unfold G
        noncomm_ring
      _ = 1 := by
        rw [hU, ← mul_assoc, spinBoostMatrix_inv_mul, one_mul, spinBoostMatrix_mul_inv]
  have hAdet : A.det = 1 := by
    have hu : U.val.det = 1 := U.prop.2
    simp [A, Matrix.det_mul, spinBoostMatrix_det, hg, hu]
  let k : SpinRotation := ⟨A, Matrix.mem_specialUnitaryGroup_iff.mpr
    ⟨Matrix.mem_unitaryGroup_iff'.mpr hA,hAdet⟩⟩
  refine ⟨k,U⁻¹,r,?_⟩
  change g.val = g.val * U.val * spinBoostMatrix (-r) * spinBoostMatrix r * U.valᴴ
  have hUinv : U.val * U.valᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp U.prop.1
  rw [mul_assoc (g.val*U.val), spinBoostMatrix_inv_mul, mul_one, mul_assoc, hUinv, mul_one]

/-- Every determinant-one two-spinor map has the physical nonnegative
rapidity decomposition, with both changes of frame in SU(2). -/
theorem lorentz_cartan (g : LorentzSpin) :
    ∃ (k l : SpinRotation) (r : ℝ), 0 ≤ r ∧
      g.val = k.val * spinBoostMatrix r * l.val := by
  obtain ⟨k,l,r,heq⟩ := lorentz_cartan_signed g
  by_cases hr : 0 ≤ r
  · exact ⟨k,l,r,hr,heq⟩
  · let J := spinRotationOf 0 1 (by simp)
    refine ⟨k*J,J⁻¹*l,-r,by linarith,?_⟩
    have hJ : J.val = !![0,1;-1,0] := by simp [J, spinRotationOf]
    have hJi : (J⁻¹ : SpinRotation).val = !![0,-1;1,0] := by
      change J.valᴴ = _
      rw [hJ]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.conjTranspose_apply]
    change g.val = (k.val * J.val) * spinBoostMatrix (-r) * ((J⁻¹ : SpinRotation).val * l.val)
    rw [heq,hJ,hJi]
    calc
      _ = k.val * ((!![0,1;-1,0] : Matrix (Fin 2) (Fin 2) ℂ) * spinBoostMatrix (-r) *
        !![0,-1;1,0]) * l.val := by rw [spinBoostMatrix_conj_flip]
      _ = _ := by noncomm_ring

noncomputable def lorentzRapidity (g : LorentzSpin) : ℝ :=
  Real.arcosh ((g.valᴴ * g.val).trace.re / 2)

theorem lorentzGramTrace_cartan (g : LorentzSpin) (k l : SpinRotation) (r : ℝ)
    (heq : g.val = k.val * spinBoostMatrix r * l.val) :
    (g.valᴴ * g.val).trace.re / 2 = Real.cosh r := by
  have hk : k.valᴴ * k.val = 1 := Matrix.mem_unitaryGroup_iff'.mp k.prop.1
  have hl : l.val * l.valᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp l.prop.1
  have hm : g.valᴴ * g.val = l.valᴴ * (spinBoostMatrix r * spinBoostMatrix r) * l.val := by
    rw [heq, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, spinBoostMatrix_star]
    calc
      _ = l.valᴴ * spinBoostMatrix r * (k.valᴴ * k.val) * spinBoostMatrix r * l.val := by
        noncomm_ring
      _ = _ := by rw [hk, mul_one, ← mul_assoc]
  rw [hm, Matrix.trace_mul_comm (l.valᴴ * _), ← mul_assoc, hl, one_mul, spinBoostMatrix_mul]
  unfold spinBoostMatrix
  rw [Matrix.trace_diagonal, Fin.sum_univ_two]
  change ((Real.exp (-(r+r)/2) : ℂ) + (Real.exp ((r+r)/2) : ℂ)).re / 2 = Real.cosh r
  rw [Complex.add_re, Complex.ofReal_re, Complex.ofReal_re, Real.cosh_eq,
    show -(r+r)/2 = -r by ring, show (r+r)/2 = r by ring, add_comm]

theorem lorentzRapidity_of_cartan (g : LorentzSpin) (k l : SpinRotation) {r : ℝ}
    (hr : 0 ≤ r) (heq : g.val = k.val * spinBoostMatrix r * l.val) :
    lorentzRapidity g = r := by
  rw [lorentzRapidity, lorentzGramTrace_cartan g k l r heq, Real.arcosh_cosh hr]

theorem lorentz_cartan_intrinsic (g : LorentzSpin) :
    0 ≤ lorentzRapidity g ∧ ∃ k l : SpinRotation,
      g.val = k.val * spinBoostMatrix (lorentzRapidity g) * l.val := by
  obtain ⟨k,l,r,hr,heq⟩ := lorentz_cartan g
  rw [lorentzRapidity_of_cartan g k l hr heq]
  exact ⟨hr,k,l,heq⟩

theorem lorentz_cartan_spinor (g : LorentzSpin) :
    ∃ k l : SpinRotation, ∀ z : Spinor,
      g.val • z = spinRotate k (axisBoost (lorentzRapidity g) (spinRotate l z)) := by
  obtain ⟨_,k,l,heq⟩ := lorentz_cartan_intrinsic g
  refine ⟨k,l,fun z => ?_⟩
  rw [heq, SemigroupAction.mul_smul, SemigroupAction.mul_smul, spinBoostMatrix_action]
  rfl

instance lorentzSpinMeasurableSpace : MeasurableSpace LorentzSpin :=
  MeasurableSpace.comap Subtype.val
    (inferInstanceAs (MeasurableSpace (Fin 2 → Fin 2 → ℂ)))

open MeasureTheory

theorem lorentzSpin_entry_measurable (i j : Fin 2) :
    Measurable (fun g : LorentzSpin => g.val i j) :=
  (measurable_pi_apply j).comp ((measurable_pi_apply i).comp measurable_subtype_coe)

theorem lorentzGramTrace_eq (g : LorentzSpin) :
    (g.valᴴ*g.val).trace.re =
      (normSq (g.val 0 0) + normSq (g.val 1 0)) +
        (normSq (g.val 0 1) + normSq (g.val 1 1)) := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two,
    Matrix.conjTranspose_apply, ← starRingEnd_apply, Complex.add_re]
  simp only [mul_comm (starRingEnd ℂ _) _, Complex.mul_conj, Complex.ofReal_re]

theorem lorentzRapidity_measurable : Measurable lorentzRapidity := by
  have hn (i j : Fin 2) : Measurable (fun g : LorentzSpin => normSq (g.val i j)) :=
    Complex.continuous_normSq.measurable.comp (lorentzSpin_entry_measurable i j)
  have hm : Measurable (fun g : LorentzSpin => (g.valᴴ*g.val).trace.re / 2) := by
    simp_rw [lorentzGramTrace_eq]
    exact (((hn 0 0).add (hn 1 0)).add ((hn 0 1).add (hn 1 1))).div_const _
  unfold lorentzRapidity Real.arcosh
  exact Real.measurable_log.comp (hm.add (Real.continuous_sqrt.measurable.comp
    ((hm.pow_const 2).sub measurable_const)))

def includeSpinRotation : SpinRotation →* LorentzSpin where
  toFun k := ⟨k.val, k.prop.2⟩
  map_one' := rfl
  map_mul' _ _ := rfl

noncomputable def spinBoost (r : ℝ) : LorentzSpin :=
  ⟨spinBoostMatrix r, spinBoostMatrix_det r⟩

@[simp] theorem spinBoost_zero : spinBoost 0 = 1 :=
  Subtype.ext spinBoostMatrix_zero

theorem spinBoost_add (r s : ℝ) : spinBoost (r+s) = spinBoost r * spinBoost s :=
  Subtype.ext (spinBoostMatrix_mul r s).symm

theorem spinBoost_neg (r : ℝ) : spinBoost (-r) = (spinBoost r)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← spinBoost_add, neg_add_cancel, spinBoost_zero]

theorem lorentz_cartan_group (g : LorentzSpin) :
    0 ≤ lorentzRapidity g ∧ ∃ k l : SpinRotation,
      g = includeSpinRotation k * spinBoost (lorentzRapidity g) * includeSpinRotation l := by
  obtain ⟨hr,k,l,heq⟩ := lorentz_cartan_intrinsic g
  exact ⟨hr,k,l,Subtype.ext heq⟩

theorem lorentzRapidity_of_group_cartan {g : LorentzSpin} (k l : SpinRotation) {r : ℝ}
    (hr : 0 ≤ r)
    (heq : g = includeSpinRotation k * spinBoost r * includeSpinRotation l) :
    lorentzRapidity g = r :=
  lorentzRapidity_of_cartan g k l hr (congrArg Subtype.val heq)

@[simp] theorem lorentzRapidity_one : lorentzRapidity (1 : LorentzSpin) = 0 := by
  apply lorentzRapidity_of_group_cartan 1 1 le_rfl
  simp

theorem lorentzRapidity_K_biinvariant (g : LorentzSpin) (u v : SpinRotation) :
    lorentzRapidity (includeSpinRotation u * g * includeSpinRotation v) =
      lorentzRapidity g := by
  obtain ⟨hr,k,l,heq⟩ := lorentz_cartan_group g
  apply lorentzRapidity_of_group_cartan (u*k) (l*v) hr
  conv_lhs => rw [heq]
  simp only [map_mul, _root_.mul_assoc]

theorem lorentzRapidity_inv (g : LorentzSpin) :
    lorentzRapidity g⁻¹ = lorentzRapidity g := by
  obtain ⟨hr,k,l,heq⟩ := lorentz_cartan_group g
  let J := spinRotationOf 0 1 (by simp)
  have hflip : includeSpinRotation J * spinBoost (-lorentzRapidity g) *
      includeSpinRotation J⁻¹ = spinBoost (lorentzRapidity g) := by
    apply Subtype.ext
    change J.val * spinBoostMatrix (-lorentzRapidity g) * (J⁻¹ : SpinRotation).val = _
    have hJ : J.val = !![0,1;-1,0] := by simp [J,spinRotationOf]
    have hJi : (J⁻¹ : SpinRotation).val = !![0,-1;1,0] := by
      change J.valᴴ = _
      rw [hJ]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.conjTranspose_apply]
    rw [hJ,hJi]
    exact spinBoostMatrix_conj_flip (lorentzRapidity g)
  apply lorentzRapidity_of_group_cartan (l⁻¹ * J⁻¹) (J * k⁻¹) hr
  calc
    _ = includeSpinRotation l⁻¹ * spinBoost (-lorentzRapidity g) *
        includeSpinRotation k⁻¹ := by
      conv_lhs => rw [heq]
      simp only [_root_.mul_inv_rev, map_inv, spinBoost_neg, _root_.mul_assoc]
    _ = _ := by
      rw [← hflip]
      simp [map_mul, _root_.mul_assoc]

instance lorentzSpinMeasurableMul : MeasurableMul₂ LorentzSpin := by
  constructor
  refine Measurable.subtype_mk ?_
  refine measurable_pi_lambda _ fun i => measurable_pi_lambda _ fun j => ?_
  change Measurable (fun w : LorentzSpin × LorentzSpin => (w.1.val * w.2.val) i j)
  simp only [Matrix.mul_apply, Fin.sum_univ_two]
  exact (((lorentzSpin_entry_measurable i 0).comp measurable_fst).mul
    ((lorentzSpin_entry_measurable 0 j).comp measurable_snd)).add
    (((lorentzSpin_entry_measurable i 1).comp measurable_fst).mul
    ((lorentzSpin_entry_measurable 1 j).comp measurable_snd))

instance lorentzSpinMeasurableInv : MeasurableInv LorentzSpin := by
  constructor
  refine Measurable.subtype_mk ?_
  refine measurable_pi_lambda _ fun i => measurable_pi_lambda _ fun j => ?_
  change Measurable (fun g : LorentzSpin => (g⁻¹).val i j)
  simp only [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
  fin_cases i <;> fin_cases j
  · exact lorentzSpin_entry_measurable 1 1
  · exact (lorentzSpin_entry_measurable 0 1).neg
  · exact (lorentzSpin_entry_measurable 1 0).neg
  · exact lorentzSpin_entry_measurable 0 0

noncomputable def relativeRapidity (g h : LorentzSpin) : ℝ := lorentzRapidity (g⁻¹*h)

theorem relativeRapidity_measurable : Measurable (Function.uncurry relativeRapidity) :=
  lorentzRapidity_measurable.comp (measurable_fst.inv.mul measurable_snd)

@[simp] theorem relativeRapidity_self (g : LorentzSpin) : relativeRapidity g g = 0 := by
  simp [relativeRapidity]

theorem relativeRapidity_symm (g h : LorentzSpin) :
    relativeRapidity g h = relativeRapidity h g := by
  unfold relativeRapidity
  rw [← lorentzRapidity_inv (g⁻¹*h), _root_.mul_inv_rev, inv_inv]

theorem relativeRapidity_left (u g h : LorentzSpin) :
    relativeRapidity (u*g) (u*h) = relativeRapidity g h := by
  simp [relativeRapidity, _root_.mul_inv_rev, _root_.mul_assoc]

theorem relativeRapidity_exp_integral (μ : Measure LorentzSpin)
    [Measure.IsMulLeftInvariant μ] (c : ℝ) (g : LorentzSpin) :
    (∫ h, Real.exp (c * relativeRapidity g h) ∂μ) =
      ∫ h, Real.exp (c * lorentzRapidity h) ∂μ := by
  exact integral_mul_left_eq_self (fun h => Real.exp (c * lorentzRapidity h)) g⁻¹

/-- All ten radial links in the gauge-fixed full group envelope are
integrable once the one-link origin integral is. Left invariance supplies
the uniformity in the center. -/
theorem lorentz_gaugeFixed_radial_integrable (μ : Measure LorentzSpin)
    [Measure.IsMulLeftInvariant μ] [SigmaFinite μ] (a : ℝ)
    (hi : Integrable (fun g => Real.exp (-(5*a/2) * lorentzRapidity g)) μ) :
    Integrable (fun x : Fin 4 → LorentzSpin => completeRadialKernel a
      (fun i j => relativeRapidity (Fin.cases 1 x i) (Fin.cases 1 x j)))
      (Measure.pi fun _ : Fin 4 => μ) := by
  exact gaugeFixed_complete_integrable μ 1 relativeRapidity a
    (∫ h, Real.exp (-(5*a/2) * lorentzRapidity h) ∂μ)
    relativeRapidity_measurable relativeRapidity_symm relativeRapidity_self
    (fun g => hi.comp_mul_left g⁻¹) (relativeRapidity_exp_integral μ _)

end SpinSummability.GrowingCut
