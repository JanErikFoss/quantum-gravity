import GrowingCutShortJetNorm

/-!
# Centered coefficient rows in the rescaled physical jet basis

Every nonzero child stays in the next spin window. The coefficients
are explicit and the rescaling is computed from the change in the
first-coordinate degree.
-/
namespace SpinSummability.GrowingCut
open Complex

structure SpinJetLabel where
  depth : ℕ
  exponents : SpinJetPowers

noncomputable def jetRoot (n : ℕ) : ℝ := Real.sqrt ((n : ℝ) + 2)

theorem jetRoot_pos (n : ℕ) : 0 < jetRoot n := Real.sqrt_pos.2 (by positivity)

theorem jetRoot_sq (n : ℕ) : jetRoot n ^ 2 = (n : ℝ) + 2 :=
  Real.sq_sqrt (by positivity)

theorem one_le_jetRoot (n : ℕ) : 1 ≤ jetRoot n := by
  simpa [jetRoot] using Real.sqrt_le_sqrt (show (1 : ℝ) ≤ (n : ℝ) + 2 by
    linarith [Nat.cast_nonneg (α := ℝ) n])

noncomputable def jetWeight (n d : ℕ) : ℝ := -1 - (n : ℝ) / 2 - d

noncomputable def jetWeightComplex (n d : ℕ) (ρ : ℝ) : ℂ :=
  (jetWeight n d : ℂ) + (ρ : ℂ) * I

theorem jetWeight_succ (n d : ℕ) : jetWeight n (d + 1) = jetWeight n d - 1 := by
  unfold jetWeight
  push_cast
  ring

noncomputable def jetBasis (n : ℕ) (ρ : ℝ) (l : SpinJetLabel) (z : Spinor) : ℂ :=
  scaledSpinJet n (jetWeight n l.depth) ρ l.exponents z

def jetNext (l : SpinJetLabel) (i : Fin 8) : SpinJetLabel :=
  let e := l.exponents
  let d := l.depth
  ![⟨d+1,{e with a := e.a+1, c := e.c+1}⟩, l,
    ⟨d+1,{e with b := e.b+1, c := e.c+1}⟩,
    ⟨d+1,{e with a := e.a+1, d := e.d+1}⟩,
    ⟨d,{e with a := e.a-1, b := e.b+1}⟩,
    ⟨d,{e with a := e.a+1, b := e.b-1}⟩,
    ⟨d,{e with c := e.c-1, d := e.d+1}⟩,
    ⟨d,{e with c := e.c+1, d := e.d-1}⟩] i

noncomputable def jetCoeff (n : ℕ) (ρ : ℝ) (a u v : ℂ) (l : SpinJetLabel) (i : Fin 8) : ℂ :=
  let e := l.exponents
  let Q := jetWeightComplex n l.depth ρ
  let Q₀ := jetWeightComplex n 0 ρ
  let R : ℂ := (jetRoot n : ℂ)
  let B : ℂ := (n : ℂ) + 2
  ![2 * Q * (a + star a) / B,
    2 * (e.a : ℂ) * a + 2 * (e.c : ℂ) * star a - Q₀ * (a + star a) * (2 / B),
    Q * (u + star v) / R, Q * (v + star u) / R,
    (e.a : ℂ) * u * R, (e.b : ℂ) * v / R,
    (e.c : ℂ) * star u * R, (e.d : ℂ) * star v / R] i

theorem jetNext_window {n k : ℕ} {l : SpinJetLabel} (h : SpinJetWindow n k l.depth l.exponents)
    (ρ : ℝ) (a u v : ℂ) (i : Fin 8) (hi : jetCoeff n ρ a u v l i ≠ 0) :
    SpinJetWindow n (k + 1) (jetNext l i).depth (jetNext l i).exponents := by
  fin_cases i
  · exact h.raise_first_pair
  · exact h.mono (Nat.le_succ _)
  · exact h.transverse_radial_left
  · exact h.transverse_radial_right
  · exact h.move_a_to_b (Nat.pos_of_ne_zero fun hc => hi (by simp [jetCoeff, hc]))
  · exact h.move_b_to_a (Nat.pos_of_ne_zero fun hc => hi (by simp [jetCoeff, hc]))
  · exact h.move_c_to_d (Nat.pos_of_ne_zero fun hc => hi (by simp [jetCoeff, hc]))
  · exact h.move_d_to_c (Nat.pos_of_ne_zero fun hc => hi (by simp [jetCoeff, hc]))

private noncomputable def jetScale (n : ℕ) (e : SpinJetPowers) : ℂ :=
  ↑((jetRoot n) ^ (e.a + e.c))

private theorem jetScale_mul_spinJet_up (n : ℕ) (q ρ : ℝ) (e f : SpinJetPowers) (z : Spinor)
    (h : f.a + f.c = e.a + e.c + 1) :
    jetScale n e * spinJet q ρ f z = (↑(jetRoot n) : ℂ)⁻¹ * scaledSpinJet n q ρ f z := by
  have hp : (↑(jetRoot n) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (jetRoot_pos n).ne'
  unfold jetScale scaledSpinJet
  change _ = (↑(jetRoot n) : ℂ)⁻¹ * (↑(jetRoot n ^ (f.a + f.c)) * _)
  rw [h, pow_succ, Complex.ofReal_mul]
  field_simp

private theorem jetScale_mul_spinJet_down (n : ℕ) (q ρ : ℝ) (e f : SpinJetPowers) (z : Spinor)
    (h : e.a + e.c = f.a + f.c + 1) :
    jetScale n e * spinJet q ρ f z = (↑(jetRoot n) : ℂ) * scaledSpinJet n q ρ f z := by
  unfold jetScale scaledSpinJet
  change (↑(jetRoot n ^ (e.a + e.c)) : ℂ) * _ =
    (↑(jetRoot n) : ℂ) * (↑(jetRoot n ^ (f.a + f.c)) * _)
  rw [h, pow_succ, Complex.ofReal_mul]
  ring

private theorem jetScale_transverse (n d : ℕ) (ρ : ℝ) (e : SpinJetPowers) (u v : ℂ) (z : Spinor) :
    let q := jetWeight n d
    let Q := jetWeightComplex n d ρ
    let R : ℂ := ↑(jetRoot n)
    jetScale n e * spinJetTransverse q ρ e u v z =
      (Q * (u + star v) / R) *
        scaledSpinJet n (q-1) ρ {e with b := e.b+1, c := e.c+1} z +
      (Q * (v + star u) / R) *
        scaledSpinJet n (q-1) ρ {e with a := e.a+1, d := e.d+1} z +
      ((e.a : ℂ) * u * R) * scaledSpinJet n q ρ {e with a := e.a-1, b := e.b+1} z +
      ((e.b : ℂ) * v / R) * scaledSpinJet n q ρ {e with a := e.a+1, b := e.b-1} z +
      ((e.c : ℂ) * star u * R) * scaledSpinJet n q ρ {e with c := e.c-1, d := e.d+1} z +
      ((e.d : ℂ) * star v / R) * scaledSpinJet n q ρ {e with c := e.c+1, d := e.d-1} z := by
  dsimp only
  have hA : jetScale n e * ((e.a : ℂ) *
        spinJet (jetWeight n d) ρ {e with a := e.a-1, b := e.b+1} z) =
      (e.a : ℂ) * (↑(jetRoot n) : ℂ) *
        scaledSpinJet n (jetWeight n d) ρ {e with a := e.a-1, b := e.b+1} z := by
    by_cases he : e.a = 0
    · simp [he]
    · rw [mul_left_comm, jetScale_mul_spinJet_down n _ _ e _ _ (by dsimp; omega), mul_assoc]
  have hC : jetScale n e * ((e.c : ℂ) *
        spinJet (jetWeight n d) ρ {e with c := e.c-1, d := e.d+1} z) =
      (e.c : ℂ) * (↑(jetRoot n) : ℂ) *
        scaledSpinJet n (jetWeight n d) ρ {e with c := e.c-1, d := e.d+1} z := by
    by_cases he : e.c = 0
    · simp [he]
    · rw [mul_left_comm, jetScale_mul_spinJet_down n _ _ e _ _ (by dsimp; omega), mul_assoc]
  unfold spinJetTransverse jetWeightComplex
  simp only [mul_add]
  calc
    _ = _ := by
      -- Factor the left common scale against each individual child.
      simp only [show ∀ s t : ℂ, jetScale n e * (s * t) = s * (jetScale n e * t) by
        intro s t; exact mul_left_comm _ _ _]
      rw [jetScale_mul_spinJet_up n _ _ e {e with b := e.b+1, c := e.c+1} _ (by dsimp; omega),
        jetScale_mul_spinJet_up n _ _ e {e with a := e.a+1, d := e.d+1} _ (by dsimp; omega),
        jetScale_mul_spinJet_up n _ _ e {e with a := e.a+1, b := e.b-1} _ (by dsimp; omega),
        jetScale_mul_spinJet_up n _ _ e {e with c := e.c+1, d := e.d-1} _ (by dsimp; omega)]
      rw [show (e.a : ℂ) * u * (jetScale n e *
        spinJet (jetWeight n d) ρ {e with a := e.a-1, b := e.b+1} z) =
          u * (jetScale n e * ((e.a : ℂ) *
            spinJet (jetWeight n d) ρ {e with a := e.a-1, b := e.b+1} z)) by ring,
        show (e.c : ℂ) * star u * (jetScale n e *
        spinJet (jetWeight n d) ρ {e with c := e.c-1, d := e.d+1} z) =
          star u * (jetScale n e * ((e.c : ℂ) *
            spinJet (jetWeight n d) ρ {e with c := e.c-1, d := e.d+1} z)) by ring, hA, hC]
      simp only [div_eq_mul_inv]
      ring

/-- Every row is the actual centered derivative of the rescaled
homogeneous function. -/
theorem jetBasis_hasDerivAt (n : ℕ) (ρ : ℝ) (a u v : ℂ) (l : SpinJetLabel)
    (z : Spinor) (hz : 0 < spinorSize z)
    (he : l.exponents.a + l.exponents.b = n + l.depth)
    (hf : l.exponents.c + l.exponents.d = l.depth) :
    HasDerivAt (fun r : ℝ => Complex.exp (-(r : ℂ) * jetPolePhaseRate n ρ a) *
        jetBasis n ρ l ((lorentzJetPath a u v r).val • z))
      (∑ i : Fin 8, jetCoeff n ρ a u v l i * jetBasis n ρ (jetNext l i) z) 0 := by
  let q := jetWeight n l.depth
  let e := l.exponents
  have h₁ := spinJet_hasDerivAt_lorentz_closed q ρ e a u v z hz
  have hexp : HasDerivAt
      (fun r : ℝ => Complex.exp (-(r : ℂ) * jetPolePhaseRate n ρ a))
      (-jetPolePhaseRate n ρ a) 0 := by
    simpa [Pi.neg_apply] using
      ((((hasDerivAt_id (0 : ℝ)).ofReal_comp).neg).mul_const (jetPolePhaseRate n ρ a)).cexp
  have hm := ((hexp.mul h₁).const_mul (jetScale n e))
  have hact : (lorentzJetPath a u v 0).val • z = z := by rw [lorentzJetPath_action]; simp
  have hcenter := scaledSpinJetDiagonal_centered n l.depth ρ e a z hz he hf
  change jetScale n e *
      (spinJetDiagonal q ρ e a z - jetPolePhaseRate n ρ a * spinJet q ρ e z) = _ at hcenter
  have htrans := jetScale_transverse n l.depth ρ e u v z
  convert hm using 1
  · funext r
    unfold jetBasis scaledSpinJet jetScale
    dsimp [q, e, jetRoot]
    ring
  · rw [hact]
    simp only [Complex.ofReal_zero, neg_zero, zero_mul, Complex.exp_zero, one_mul, neg_mul]
    rw [show jetScale n e * (-(jetPolePhaseRate n ρ a * spinJet q ρ e z) +
        (spinJetDiagonal q ρ e a z + spinJetTransverse q ρ e u v z)) =
        jetScale n e * (spinJetDiagonal q ρ e a z - jetPolePhaseRate n ρ a * spinJet q ρ e z) +
        jetScale n e * spinJetTransverse q ρ e u v z by ring, hcenter, htrans]
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, jetCoeff, jetBasis, jetNext,
      Matrix.cons_val_zero, Matrix.cons_val_succ, jetWeight_succ, jetWeightComplex]
    dsimp [q,e,jetWeight]
    simp only [Nat.cast_zero, sub_zero]
    ring

private theorem jetWeightComplex_norm_le (n d : ℕ) (γ : ℝ) :
    ‖jetWeightComplex n d (γ * n / 2)‖ ≤ ((n : ℝ) + 2) * (1 + |γ| + d) := by
  unfold jetWeightComplex
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs]
  have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg _
  have hd : 0 ≤ (d : ℝ) := Nat.cast_nonneg _
  have hq : jetWeight n d ≤ 0 := by
    unfold jetWeight
    linarith
  rw [abs_of_nonpos hq, abs_div, abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n),
    abs_of_pos (show (0 : ℝ) < 2 by norm_num)]
  unfold jetWeight
  nlinarith [abs_nonneg γ,
    mul_nonneg (abs_nonneg γ) (Nat.cast_nonneg (α := ℝ) n),
    mul_nonneg (Nat.cast_nonneg (α := ℝ) d) (Nat.cast_nonneg (α := ℝ) n)]

/-- Uniform coefficient bound per transition, with the entire spin
dependence isolated in the square-root factor. -/
theorem jetCoeff_norm_le {n k : ℕ} {l : SpinJetLabel}
    (hw : SpinJetWindow n k l.depth l.exponents)
    (γ : ℝ) (a u v : ℂ) (i : Fin 8) :
    ‖jetCoeff n (γ * n / 2) a u v l i‖ ≤
      16 * (1 + |γ| + (k : ℝ)) * (1 + ‖a‖ + ‖u‖ + ‖v‖) * jetRoot n := by
  let B : ℝ := (n : ℝ) + 2
  let R := jetRoot n
  let K : ℝ := 1 + |γ| + (k : ℝ)
  let M : ℝ := 1 + ‖a‖ + ‖u‖ + ‖v‖
  let e := l.exponents
  have hB : 0 < B := by dsimp [B]; positivity
  have hR : 0 < R := jetRoot_pos n
  have hR₁ : 1 ≤ R := one_le_jetRoot n
  have hR₂ : R ^ 2 = B := jetRoot_sq n
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hBM : 0 ≤ B * K := by positivity
  have ha : ‖a‖ ≤ M := by dsimp [M]; linarith [norm_nonneg a, norm_nonneg u, norm_nonneg v]
  have hu : ‖u‖ ≤ M := by dsimp [M]; linarith [norm_nonneg a, norm_nonneg v]
  have hv : ‖v‖ ≤ M := by dsimp [M]; linarith [norm_nonneg a, norm_nonneg u]
  have hAA : ‖a + star a‖ ≤ 2 * M := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_star]
    linarith
  have hUV : ‖u + star v‖ ≤ M := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_star]
    dsimp [M]
    linarith [norm_nonneg a]
  have hVU : ‖v + star u‖ ≤ M := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_star]
    dsimp [M]
    linarith [norm_nonneg a]
  rcases hw with ⟨hE, hF, hdepth, hfirst⟩
  have hdepth' : (l.depth : ℝ) ≤ (k : ℝ) := by exact_mod_cast hdepth
  have hcQ : ∀ d ≤ k, ‖jetWeightComplex n d (γ * n / 2)‖ ≤ B * K := by
    intro d hd
    apply (jetWeightComplex_norm_le n d γ).trans
    apply mul_le_mul_of_nonneg_left _ hB.le
    have hd' : (d : ℝ) ≤ k := by exact_mod_cast hd
    dsimp [K]
    linarith
  have hdA : (e.a : ℝ) ≤ 2 * K := by
    have h : e.a ≤ 2 * k := by dsimp [e]; omega
    have h' : (e.a : ℝ) ≤ 2 * (k : ℝ) := by exact_mod_cast h
    dsimp [K]
    linarith [abs_nonneg γ]
  have hdC : (e.c : ℝ) ≤ 2 * K := by
    have h : e.c ≤ 2 * k := by dsimp [e]; omega
    have h' : (e.c : ℝ) ≤ 2 * (k : ℝ) := by exact_mod_cast h
    dsimp [K]
    linarith [abs_nonneg γ]
  have hdB : (e.b : ℝ) ≤ B * K := by
    have h : e.b ≤ n + k := by dsimp [e]; omega
    have h' : (e.b : ℝ) ≤ (n : ℝ) + k := by exact_mod_cast h
    dsimp [B, K]
    nlinarith [abs_nonneg γ, mul_nonneg (abs_nonneg γ) (Nat.cast_nonneg (α := ℝ) n),
      mul_nonneg (Nat.cast_nonneg (α := ℝ) k) (Nat.cast_nonneg (α := ℝ) n)]
  have hdD : (e.d : ℝ) ≤ B * K := by
    have h : e.d ≤ n + k := by dsimp [e]; omega
    have h' : (e.d : ℝ) ≤ (n : ℝ) + k := by exact_mod_cast h
    dsimp [B, K]
    nlinarith [abs_nonneg γ, mul_nonneg (abs_nonneg γ) (Nat.cast_nonneg (α := ℝ) n),
      mul_nonneg (Nat.cast_nonneg (α := ℝ) k) (Nat.cast_nonneg (α := ℝ) n)]
  have hBn : ‖(n : ℂ) + 2‖ = B := by
    rw [show (n : ℂ) + 2 = (B : ℂ) by simp [B], Complex.norm_real, Real.norm_of_nonneg hB.le]
  have hRn : ‖(R : ℂ)‖ = R := by rw [Complex.norm_real, Real.norm_of_nonneg hR.le]
  have fast (x y : ℝ) (hx : x ≤ B * K) (hy : y ≤ M) (hy0 : 0 ≤ y) :
      x * y / R ≤ K * M * R := by
    apply (div_le_iff₀ hR).2
    calc
      _ ≤ (B * K) * M := mul_le_mul hx hy hy0 hBM
      _ = _ := by rw [← hR₂]; ring
  have hslow (x y : ℝ) (hx : x ≤ 2 * K) (hy : y ≤ M) (hy0 : 0 ≤ y) :
      x * y * R ≤ 2 * K * M * R := by
    exact mul_le_mul_of_nonneg_right (by
      simpa [mul_assoc] using mul_le_mul hx hy hy0 (by positivity)) hR.le
  have hbase : K * M ≤ K * M * R := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hR₁ (mul_nonneg hK hM)
  have hbase0 : 0 ≤ K * M * R := by positivity
  change _ ≤ 16 * K * M * R
  fin_cases i
  · change ‖2 * jetWeightComplex n l.depth (γ * n / 2) * (a + star a) / ((n : ℂ) + 2)‖ ≤ _
    simp only [norm_div, norm_mul, Complex.norm_ofNat, hBn]
    have h₁ : 2 * ‖jetWeightComplex n l.depth (γ * n / 2)‖ * ‖a + star a‖ / B ≤ 4 * (K * M) := by
      apply (div_le_iff₀ hB).2
      calc
        _ ≤ (2 * (B * K)) * (2 * M) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (hcQ _ hdepth) (by norm_num)) hAA
            (norm_nonneg _) (by positivity)
        _ = _ := by ring
    linarith
  · change ‖2 * (e.a : ℂ) * a + 2 * (e.c : ℂ) * star a -
      jetWeightComplex n 0 (γ * n / 2) * (a + star a) * (2 / ((n : ℂ) + 2))‖ ≤ _
    refine (norm_sub_le _ _).trans ?_
    refine (add_le_add (norm_add_le _ _) le_rfl).trans ?_
    simp only [norm_mul, norm_div, norm_star, hBn, Complex.norm_ofNat, Complex.norm_natCast]
    have h₂ : 2 * (e.a : ℝ) * ‖a‖ ≤ 4 * (K * M) := by
      calc
        _ ≤ (2 * (2 * K)) * M :=
          mul_le_mul (mul_le_mul_of_nonneg_left hdA (by norm_num)) ha (norm_nonneg _) (by positivity)
        _ = _ := by ring
    have h₃ : 2 * (e.c : ℝ) * ‖a‖ ≤ 4 * (K * M) := by
      calc
        _ ≤ (2 * (2 * K)) * M :=
          mul_le_mul (mul_le_mul_of_nonneg_left hdC (by norm_num)) ha (norm_nonneg _) (by positivity)
        _ = _ := by ring
    have h₄ : ‖jetWeightComplex n 0 (γ * n / 2)‖ * ‖a + star a‖ * (2 / B) ≤ 4 * (K * M) := by
      calc
        _ ≤ (B * K) * (2 * M) * (2 / B) := mul_le_mul_of_nonneg_right
          (mul_le_mul (hcQ 0 (Nat.zero_le _)) hAA (norm_nonneg _) hBM) (by positivity)
        _ = _ := by field_simp; ring
    change 2 * (e.a : ℝ) * ‖a‖ + 2 * (e.c : ℝ) * ‖a‖ +
      ‖jetWeightComplex n 0 (γ * n / 2)‖ * ‖a + star a‖ * (2 / B) ≤ _
    linarith
  · change ‖jetWeightComplex n l.depth (γ * n / 2) * (u + star v) / (R : ℂ)‖ ≤ _
    rw [norm_div, norm_mul, hRn]
    have hh := fast _ _ (hcQ _ hdepth) hUV (norm_nonneg _)
    linarith
  · change ‖jetWeightComplex n l.depth (γ * n / 2) * (v + star u) / (R : ℂ)‖ ≤ _
    rw [norm_div, norm_mul, hRn]
    have hh := fast _ _ (hcQ _ hdepth) hVU (norm_nonneg _)
    linarith
  · change ‖(e.a : ℂ) * u * (R : ℂ)‖ ≤ _
    simp only [norm_mul, Complex.norm_natCast, hRn]
    have hh := hslow _ _ hdA hu (norm_nonneg u)
    linarith
  · change ‖(e.b : ℂ) * v / (R : ℂ)‖ ≤ _
    simp only [norm_div, norm_mul, Complex.norm_natCast, hRn]
    have hh := fast _ _ hdB hv (norm_nonneg v)
    linarith
  · change ‖(e.c : ℂ) * star u * (R : ℂ)‖ ≤ _
    simp only [norm_mul, norm_star, Complex.norm_natCast, hRn]
    have hh := hslow _ _ hdC hu (norm_nonneg u)
    linarith
  · change ‖(e.d : ℂ) * star v / (R : ℂ)‖ ≤ _
    simp only [norm_div, norm_mul, norm_star, Complex.norm_natCast, hRn]
    have hh := fast _ _ hdD hv (norm_nonneg v)
    linarith

/-- The absolute row-sum budget needed for iteration. -/
theorem jetCoeff_row_norm_le {n k : ℕ} {l : SpinJetLabel}
    (hw : SpinJetWindow n k l.depth l.exponents) (γ : ℝ) (a u v : ℂ) :
    (∑ i : Fin 8, ‖jetCoeff n (γ * n / 2) a u v l i‖) ≤
      128 * (1 + |γ| + (k : ℝ)) * (1 + ‖a‖ + ‖u‖ + ‖v‖) * jetRoot n := by
  calc
    _ ≤ ∑ _i : Fin 8, 16 * (1 + |γ| + (k : ℝ)) * (1 + ‖a‖ + ‖u‖ + ‖v‖) * jetRoot n :=
      Finset.sum_le_sum fun i _ => jetCoeff_norm_le hw γ a u v i
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

end SpinSummability.GrowingCut
