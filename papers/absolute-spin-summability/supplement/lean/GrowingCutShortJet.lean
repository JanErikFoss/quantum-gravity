import GrowingCutShortTransverse

/-!
# Homogeneous spinor jet rules

A mixed monomial in the spinor and its conjugate with a radial weight
is closed under the first order action. The derivative is stated at
nonzero spinors so the same formula can be used after group transport.
-/
namespace SpinSummability.GrowingCut
open Complex Matrix
open scoped Matrix

structure SpinJetPowers where
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ

noncomputable def spinJetMonomial (e : SpinJetPowers) (z : Spinor) : ℂ :=
  z.1 ^ e.a * z.2 ^ e.b * (star z.1) ^ e.c * (star z.2) ^ e.d

noncomputable def spinJetMonomialTangent (e : SpinJetPowers) (z v : Spinor) : ℂ :=
  (e.a : ℂ) * z.1 ^ (e.a - 1) * v.1 * z.2 ^ e.b * (star z.1) ^ e.c * (star z.2) ^ e.d +
  (e.b : ℂ) * z.1 ^ e.a * z.2 ^ (e.b - 1) * v.2 * (star z.1) ^ e.c * (star z.2) ^ e.d +
  (e.c : ℂ) * z.1 ^ e.a * z.2 ^ e.b * (star z.1) ^ (e.c - 1) * star v.1 * (star z.2) ^ e.d +
  (e.d : ℂ) * z.1 ^ e.a * z.2 ^ e.b * (star z.1) ^ e.c * (star z.2) ^ (e.d - 1) * star v.2

theorem spinJetMonomial_hasDerivAt (e : SpinJetPowers)
    {a b : ℝ → ℂ} {r : ℝ} {va vb : ℂ} (ha : HasDerivAt a va r) (hb : HasDerivAt b vb r) :
    HasDerivAt (fun s => spinJetMonomial e (a s, b s))
      (spinJetMonomialTangent e (a r, b r) (va, vb)) r := by
  have hca : HasDerivAt (fun s => star (a s)) (star va) r := by
    simpa [Complex.star_def, Function.comp_def] using
      (Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt r ha)
  have hcb : HasDerivAt (fun s => star (b s)) (star vb) r := by
    simpa [Complex.star_def, Function.comp_def] using
      (Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt r hb)
  have h := (((ha.pow e.a).mul (hb.pow e.b)).mul (hca.pow e.c)).mul (hcb.pow e.d)
  convert h using 1
  simp only [spinJetMonomialTangent, Pi.mul_apply, Pi.pow_apply]
  ring

/-- Radial factor of a homogeneous spinor jet. Initial exponent is
−1−n/2, and every differentiated radial factor lowers it by one. -/
noncomputable def spinJetRadial (q ρ S : ℝ) : ℂ :=
  (Real.exp (q * Real.log S) : ℂ) * unitPhase ρ S

theorem spinJetRadial_lower (q ρ S : ℝ) (hS : 0 < S) :
    spinJetRadial (q - 1) ρ S = spinJetRadial q ρ S / (S : ℂ) := by
  unfold spinJetRadial
  rw [sub_mul, one_mul, Real.exp_sub, Real.exp_log hS, Complex.ofReal_div]
  ring

theorem spinJetRadial_hasDerivAt (q ρ : ℝ) {S : ℝ → ℝ} {r dS : ℝ}
    (h : HasDerivAt S dS r) (hS : 0 < S r) :
    HasDerivAt (fun s => spinJetRadial q ρ (S s))
      (((q : ℂ) + (ρ : ℂ) * I) * (dS : ℂ) * spinJetRadial (q - 1) ρ (S r)) r := by
  have hlog := h.log hS.ne'
  have hm := ((hlog.const_mul q).exp.ofReal_comp).mul
    ((((hlog.const_mul ρ).ofReal_comp).mul_const I).cexp)
  convert hm using 1
  rw [spinJetRadial_lower q ρ _ hS]
  simp only [spinJetRadial, unitPhase]
  push_cast
  ring

noncomputable def spinJet (q ρ : ℝ) (e : SpinJetPowers) (z : Spinor) : ℂ :=
  spinJetRadial q ρ (spinorSize z) * spinJetMonomial e z

theorem spinJet_initial (n : ℕ) (ρ : ℝ) (z : Spinor) :
    spinJet (-1 - (n : ℝ) / 2) ρ ⟨0,n,0,0⟩ z =
      coherentHomogeneous n ρ (0,1) z := by
  simp [spinJet, spinJetRadial, spinJetMonomial, coherentHomogeneous, spinorBilinear]

private theorem hasDerivAt_spinorSize_path_at {a b : ℝ → ℂ} {r : ℝ} {va vb : ℂ}
    (ha : HasDerivAt a va r) (hb : HasDerivAt b vb r) :
    HasDerivAt (fun s => spinorSize (a s, b s))
      (spinorSizeTangent (a r, b r) (va, vb)) r := by
  have h := ha.norm_sq.add hb.norm_sq
  convert h using 1
  simp only [spinorSizeTangent, real_inner_eq_re_inner ℂ, RCLike.inner_apply', Complex.star_def]
  change 2 * (((star (a r)) * va).re + ((star (b r)) * vb).re) =
    2 * ((star (a r)) * va).re + 2 * ((star (b r)) * vb).re
  ring

/-- General product rule without normalizing the spinor, so it can be
applied on transported states. -/
theorem spinJet_hasDerivAt (q ρ : ℝ) (e : SpinJetPowers)
    {a b : ℝ → ℂ} {r : ℝ} {va vb : ℂ}
    (ha : HasDerivAt a va r) (hb : HasDerivAt b vb r)
    (hS : 0 < spinorSize (a r, b r)) :
    HasDerivAt (fun s => spinJet q ρ e (a s, b s))
      (((q : ℂ) + (ρ : ℂ) * I) * (spinorSizeTangent (a r, b r) (va, vb) : ℂ) *
        spinJet (q - 1) ρ e (a r, b r) +
        spinJetRadial q ρ (spinorSize (a r, b r)) *
          spinJetMonomialTangent e (a r, b r) (va, vb)) r := by
  have h := (spinJetRadial_hasDerivAt q ρ (hasDerivAt_spinorSize_path_at ha hb) hS).mul
    (spinJetMonomial_hasDerivAt e ha hb)
  simpa only [spinJet, mul_assoc] using h

/-- The off-diagonal derivative as a finite linear combination of
homogeneous jets. All zero-exponent terms have zero coefficient. -/
noncomputable def spinJetTransverse (q ρ : ℝ) (e : SpinJetPowers) (u v : ℂ) (z : Spinor) : ℂ :=
  (((q : ℂ) + (ρ : ℂ) * I) * (u + star v)) *
    spinJet (q - 1) ρ {e with b := e.b + 1, c := e.c + 1} z +
  (((q : ℂ) + (ρ : ℂ) * I) * (v + star u)) *
    spinJet (q - 1) ρ {e with a := e.a + 1, d := e.d + 1} z +
  ((e.a : ℂ) * u) * spinJet q ρ {e with a := e.a - 1, b := e.b + 1} z +
  ((e.b : ℂ) * v) * spinJet q ρ {e with a := e.a + 1, b := e.b - 1} z +
  ((e.c : ℂ) * star u) * spinJet q ρ {e with c := e.c - 1, d := e.d + 1} z +
  ((e.d : ℂ) * star v) * spinJet q ρ {e with c := e.c + 1, d := e.d - 1} z

private theorem spinorSizeTangent_transverse_cast (u v : ℂ) (z : Spinor) :
    (spinorSizeTangent z (u * z.2, v * z.1) : ℂ) =
      (u + star v) * z.2 * star z.1 + (v + star u) * z.1 * star z.2 := by
  unfold spinorSizeTangent
  push_cast
  rw [show (2 : ℂ) = 1 + 1 by norm_num]
  simp only [add_mul, one_mul, ← add_assoc]
  have h (x : ℂ) : 2 * (x.re : ℂ) = x + star x := by
    rw [Complex.star_def, Complex.add_conj]
    norm_cast
  calc
    _ = (2 * ((star z.1 * (u * z.2)).re : ℂ)) +
        (2 * ((star z.2 * (v * z.1)).re : ℂ)) := by ring
    _ = _ := by
      rw [h, h]
      simp only [StarMul.star_mul, star_star]
      ring

theorem spinJet_hasDerivAt_transverse (q ρ : ℝ) (e : SpinJetPowers) (u v : ℂ)
    (z : Spinor) (hz : 0 < spinorSize z) :
    HasDerivAt (fun r => spinJet q ρ e ((lorentzTransversePath u v r).val • z))
      (spinJetTransverse q ρ e u v z) 0 := by
  have h := (hasDerivAt_id (0 : ℝ)).ofReal_comp
  have hp (c : ℂ) : HasDerivAt (fun r : ℝ => (r : ℂ) * c) c 0 := by
    simpa using h.mul_const c
  have hp2 (c : ℂ) : HasDerivAt (fun r : ℝ => (r : ℂ) ^ 2 * c) 0 0 := by
    simpa using (h.pow 2).mul_const c
  have ha := ((hp (u * z.2)).const_add z.1).add (hp2 (u * v * z.1))
  have hb := (hp (v * z.1)).const_add z.2
  simp only [add_zero] at ha
  have hu : 0 < spinorSize
      (z.1 + (↑(0 : ℝ) : ℂ) * (u * z.2) + (↑(0 : ℝ) : ℂ)^2 * (u * v * z.1),
        z.2 + (↑(0 : ℝ) : ℂ) * (v * z.1)) := by simpa
  have ht := spinJet_hasDerivAt q ρ e ha hb hu
  simp only [Complex.ofReal_zero, zero_mul, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, Pi.add_apply] at ht
  have hs : (z.1, z.2) = z := Prod.eta z
  rw [hs, spinorSizeTangent_transverse_cast] at ht
  simp_rw [lorentzTransversePath_action]
  convert ht using 1
  simp only [spinJetTransverse, spinJet, spinJetMonomialTangent, spinJetMonomial,
    pow_succ, StarMul.star_mul]
  ring

/-- Coordinates of a determinant-one path tangent to the general
traceless complex matrix with rows (a,u) and (v,−a). -/
noncomputable def lorentzJetPath (a u v : ℂ) (r : ℝ) : LorentzSpin :=
  let D : LorentzSpin := ⟨!![Complex.exp ((r : ℂ) * a),0;0,Complex.exp (-(r : ℂ) * a)], by
    rw [Matrix.det_fin_two_of, mul_zero, sub_zero, ← Complex.exp_add]
    rw [show (r : ℂ) * a + -(r : ℂ) * a = 0 by ring, Complex.exp_zero]⟩
  D * lorentzTransversePath u v r

theorem lorentzJetPath_action (a u v : ℂ) (r : ℝ) (z : Spinor) :
    (lorentzJetPath a u v r).val • z =
      (Complex.exp ((r : ℂ) * a) *
        (z.1 + (r : ℂ) * (u * z.2) + (r : ℂ)^2 * (u * v * z.1)),
        Complex.exp (-(r : ℂ) * a) * (z.2 + (r : ℂ) * (v * z.1))) := by
  unfold lorentzJetPath
  change ((!![Complex.exp ((r : ℂ) * a),0;0,Complex.exp (-(r : ℂ) * a)] :
    Matrix (Fin 2) (Fin 2) ℂ) * (lorentzTransversePath u v r).val) • z = _
  rw [SemigroupAction.mul_smul, lorentzTransversePath_action, Matrix.fin_two_smul_prod]
  simp

theorem spinJet_hasDerivAt_lorentz (q ρ : ℝ) (e : SpinJetPowers) (a u v : ℂ)
    (z : Spinor) (hz : 0 < spinorSize z) :
    let w : Spinor := (a * z.1 + u * z.2, -a * z.2 + v * z.1)
    HasDerivAt (fun r => spinJet q ρ e ((lorentzJetPath a u v r).val • z))
      (((q : ℂ) + (ρ : ℂ) * I) * (spinorSizeTangent z w : ℂ) *
        spinJet (q - 1) ρ e z +
        spinJetRadial q ρ (spinorSize z) * spinJetMonomialTangent e z w) 0 := by
  have h := (hasDerivAt_id (0 : ℝ)).ofReal_comp
  have hp (c : ℂ) : HasDerivAt (fun r : ℝ => (r : ℂ) * c) c 0 := by
    simpa using h.mul_const c
  have hp2 (c : ℂ) : HasDerivAt (fun r : ℝ => (r : ℂ)^2 * c) 0 0 := by
    simpa using (h.pow 2).mul_const c
  have hExp (c : ℂ) := (hp c).cexp
  have ha := (hExp a).mul (((hp (u * z.2)).const_add z.1).add (hp2 (u * v * z.1)))
  have hb := (hExp (-a)).mul ((hp (v * z.1)).const_add z.2)
  have hb' : HasDerivAt
      (fun r : ℝ => Complex.exp (-(r : ℂ) * a) * (z.2 + (r : ℂ) * (v * z.1)))
      (-a * z.2 + v * z.1) 0 := by
    simpa [mul_neg, neg_mul] using hb
  have ha' : HasDerivAt
      (fun r : ℝ => Complex.exp ((r : ℂ) * a) *
        (z.1 + (r : ℂ) * (u * z.2) + (r : ℂ)^2 * (u * v * z.1)))
      (a * z.1 + u * z.2) 0 := by simpa using ha
  have hu : 0 < spinorSize
    (Complex.exp ((↑(0 : ℝ) : ℂ) * a) *
      (z.1 + (↑(0 : ℝ) : ℂ) * (u * z.2) + (↑(0 : ℝ) : ℂ)^2 * (u * v * z.1)),
      Complex.exp (-(↑(0 : ℝ) : ℂ) * a) * (z.2 + (↑(0 : ℝ) : ℂ) * (v * z.1))) := by simpa
  dsimp only
  simp_rw [lorentzJetPath_action]
  simpa using spinJet_hasDerivAt q ρ e ha' hb' hu

private theorem monomialTangent_add (e : SpinJetPowers) (z w v : Spinor) :
    spinJetMonomialTangent e z (w + v) =
      spinJetMonomialTangent e z w + spinJetMonomialTangent e z v := by
  simp only [spinJetMonomialTangent, Prod.fst_add, Prod.snd_add, star_add]
  ring

private theorem sizeTangent_add (z w v : Spinor) :
    spinorSizeTangent z (w + v) = spinorSizeTangent z w + spinorSizeTangent z v := by
  simp only [spinorSizeTangent, Prod.fst_add, Prod.snd_add, mul_add, Complex.add_re]
  ring

private theorem spinorSizeTangent_diagonal_cast (a : ℂ) (z : Spinor) :
    (spinorSizeTangent z (a * z.1, -a * z.2) : ℂ) =
      (a + star a) * (z.1 * star z.1 - z.2 * star z.2) := by
  have h (x : ℂ) : (↑(2 * x.re) : ℂ) = x + star x := by
    rw [Complex.star_def, Complex.add_conj]
  unfold spinorSizeTangent
  rw [mul_add, Complex.ofReal_add, h, h]
  simp only [StarMul.star_mul, star_star, star_neg]
  ring

private theorem natCast_pow_pred_mul (k : ℕ) (x : ℂ) :
    (k : ℂ) * x ^ (k - 1) * x = (k : ℂ) * x ^ k := by
  cases k with
  | zero => simp
  | succ k => simp only [Nat.add_sub_cancel, pow_succ, mul_assoc]

/-- The diagonal part has two radial children and a scalar term. -/
noncomputable def spinJetDiagonal (q ρ : ℝ) (e : SpinJetPowers) (a : ℂ) (z : Spinor) : ℂ :=
  (((q : ℂ) + (ρ : ℂ) * I) * (a + star a)) *
    (spinJet (q - 1) ρ {e with a := e.a + 1, c := e.c + 1} z -
     spinJet (q - 1) ρ {e with b := e.b + 1, d := e.d + 1} z) +
    (((e.a : ℂ) - e.b) * a + ((e.c : ℂ) - e.d) * star a) * spinJet q ρ e z

private theorem diagonal_tangent_eq (q ρ : ℝ) (e : SpinJetPowers) (a : ℂ) (z : Spinor) :
    (((q : ℂ) + (ρ : ℂ) * I) * (spinorSizeTangent z (a * z.1, -a * z.2) : ℂ) *
        spinJet (q - 1) ρ e z +
        spinJetRadial q ρ (spinorSize z) * spinJetMonomialTangent e z (a * z.1, -a * z.2)) =
      spinJetDiagonal q ρ e a z := by
  have hm : spinJetMonomialTangent e z (a * z.1, -a * z.2) =
      (a * ((e.a : ℂ) * z.1 ^ (e.a - 1) * z.1) * z.2 ^ e.b *
        (star z.1) ^ e.c * (star z.2) ^ e.d) -
      (a * ((e.b : ℂ) * z.2 ^ (e.b - 1) * z.2) * z.1 ^ e.a *
        (star z.1) ^ e.c * (star z.2) ^ e.d) +
      (star a * ((e.c : ℂ) * (star z.1) ^ (e.c - 1) * star z.1) *
        z.1 ^ e.a * z.2 ^ e.b * (star z.2) ^ e.d) -
      (star a * ((e.d : ℂ) * (star z.2) ^ (e.d - 1) * star z.2) *
        z.1 ^ e.a * z.2 ^ e.b * (star z.1) ^ e.c) := by
    simp only [spinJetMonomialTangent, StarMul.star_mul, star_neg]
    ring
  rw [hm, natCast_pow_pred_mul, natCast_pow_pred_mul, natCast_pow_pred_mul, natCast_pow_pred_mul,
    spinorSizeTangent_diagonal_cast]
  simp only [spinJetDiagonal, spinJet, spinJetMonomial, pow_succ]
  ring

private theorem transverse_tangent_eq (q ρ : ℝ) (e : SpinJetPowers) (u v : ℂ) (z : Spinor) :
    (((q : ℂ) + (ρ : ℂ) * I) * (spinorSizeTangent z (u * z.2, v * z.1) : ℂ) *
        spinJet (q - 1) ρ e z +
        spinJetRadial q ρ (spinorSize z) * spinJetMonomialTangent e z (u * z.2, v * z.1)) =
      spinJetTransverse q ρ e u v z := by
  rw [spinorSizeTangent_transverse_cast]
  simp only [spinJetTransverse, spinJet, spinJetMonomialTangent, spinJetMonomial,
    pow_succ, StarMul.star_mul]
  ring

/-- The full Lorentz first-order action closes in the same homogeneous
family. This formula works at any nonzero spinor, for all six real
generator coordinates. -/
theorem spinJet_hasDerivAt_lorentz_closed (q ρ : ℝ) (e : SpinJetPowers) (a u v : ℂ)
    (z : Spinor) (hz : 0 < spinorSize z) :
    HasDerivAt (fun r => spinJet q ρ e ((lorentzJetPath a u v r).val • z))
      (spinJetDiagonal q ρ e a z + spinJetTransverse q ρ e u v z) 0 := by
  have h := spinJet_hasDerivAt_lorentz q ρ e a u v z hz
  dsimp only at h
  rw [show (a * z.1 + u * z.2, -a * z.2 + v * z.1) =
    ((a * z.1, -a * z.2) : Spinor) + (u * z.2, v * z.1) by rfl,
    sizeTangent_add, monomialTangent_add, Complex.ofReal_add] at h
  convert h using 1
  rw [← diagonal_tangent_eq, ← transverse_tangent_eq]
  ring

end SpinSummability.GrowingCut
