import GrowingCutShortJetRow

/-!
# Mixed centered moments of the physical coherent pole

The verified rows are iterated along arbitrary bounded lists of
Lorentz directions. All norm estimates below use the chart measure of
the actual homogeneous representation.
-/
namespace SpinSummability.GrowingCut
open Complex Set MeasureTheory intervalIntegral

structure JetDirection where
  a : ℂ
  u : ℂ
  v : ℂ

noncomputable def JetDirection.size (D : JetDirection) : ℝ :=
  1 + ‖D.a‖ + ‖D.u‖ + ‖D.v‖

noncomputable def jetMixed (n : ℕ) (ρ : ℝ) : List JetDirection → SpinJetLabel → Spinor → ℂ
  | [], l, z => jetBasis n ρ l z
  | D :: ds, l, z =>
      ∑ i : Fin 8, jetCoeff n ρ D.a D.u D.v l i * jetMixed n ρ ds (jetNext l i) z

/-- Appending a direction acts by actual phase-centered differentiation
on the already differentiated homogeneous function. -/
theorem jetMixed_hasDerivAt_append (n : ℕ) (ρ : ℝ) (ds : List JetDirection)
    (D : JetDirection) (l : SpinJetLabel) (z : Spinor) (hz : 0 < spinorSize z)
    (k : ℕ) (hk : SpinJetWindow n k l.depth l.exponents) :
    HasDerivAt (fun r : ℝ => Complex.exp (-(r : ℂ) * jetPolePhaseRate n ρ D.a) *
      jetMixed n ρ ds l ((lorentzJetPath D.a D.u D.v r).val • z))
      (jetMixed n ρ (ds ++ [D]) l z) 0 := by
  induction ds generalizing l k with
  | nil =>
    simpa only [List.nil_append, jetMixed] using
      jetBasis_hasDerivAt n ρ D.a D.u D.v l z hz hk.1 hk.2.1
  | cons A ds ih =>
    simp only [List.cons_append, jetMixed]
    simp_rw [Finset.mul_sum]
    refine HasDerivAt.fun_sum fun i _ => ?_
    by_cases hi : jetCoeff n ρ A.a A.u A.v l i = 0
    · simpa [hi] using (hasDerivAt_const (0 : ℝ) (0 : ℂ))
    · have hn := jetNext_window hk ρ A.a A.u A.v i hi
      have hd := (ih (jetNext l i) (k + 1) hn).const_mul (jetCoeff n ρ A.a A.u A.v l i)
      simpa only [mul_left_comm] using hd

private theorem spinorSize_pos_of_ne_zero_jet {z : Spinor} (hz : z ≠ 0) : 0 < spinorSize z := by
  have h : z.1 ≠ 0 ∨ z.2 ≠ 0 := by
    by_contra! hh
    exact hz (Prod.ext hh.1 hh.2)
  unfold spinorSize
  rcases h with h | h
  · exact add_pos_of_pos_of_nonneg (pow_pos (norm_pos_iff.2 h) _) (sq_nonneg _)
  · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (pow_pos (norm_pos_iff.2 h) _)

private theorem lorentz_jet_smul_pos (g : LorentzSpin) {z : Spinor} (hz : 0 < spinorSize z) :
    0 < spinorSize (g.val • z) := by
  apply spinorSize_pos_of_ne_zero_jet
  intro h
  have he := congrArg (fun w : Spinor => ((g⁻¹ : LorentzSpin).val) • w) h
  change ((g⁻¹ : LorentzSpin).val) • (g.val • z) = ((g⁻¹ : LorentzSpin).val) • (0 : Spinor) at he
  rw [← mul_smul, ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel,
    Matrix.SpecialLinearGroup.coe_one, one_smul, smul_zero] at he
  simp [he, spinorSize] at hz

/-- One physical phase-centered directional derivative on spinor
functions. No choice of Hilbert completion enters its definition. -/
noncomputable def centeredJetDeriv (n : ℕ) (ρ : ℝ) (D : JetDirection) (F : Spinor → ℂ)
    (z : Spinor) : ℂ :=
  deriv (fun r : ℝ => Complex.exp (-(r : ℂ) * jetPolePhaseRate n ρ D.a) *
    F ((lorentzJetPath D.a D.u D.v r).val • z)) 0

/-- Repeated actual directional derivatives, in list order. -/
noncomputable def physicalJetMixed (n : ℕ) (ρ : ℝ) (ds : List JetDirection) : Spinor → ℂ :=
  ds.foldl (fun F D => centeredJetDeriv n ρ D F) (coherentHomogeneous n ρ (0,1))

def initialJetLabel (n : ℕ) : SpinJetLabel := ⟨0, ⟨0,n,0,0⟩⟩

theorem jetBasis_initial (n : ℕ) (ρ : ℝ) (z : Spinor) :
    jetBasis n ρ (initialJetLabel n) z = coherentHomogeneous n ρ (0,1) z := by
  simpa [jetBasis, initialJetLabel, scaledSpinJet, jetWeight] using spinJet_initial n ρ z

theorem physicalJetMixed_eq (n : ℕ) (ρ : ℝ) (ds : List JetDirection) (z : Spinor)
    (hz : 0 < spinorSize z) :
    physicalJetMixed n ρ ds z = jetMixed n ρ ds (initialJetLabel n) z := by
  induction ds using List.reverseRecOn generalizing z with
  | nil => simpa [physicalJetMixed, jetMixed] using (jetBasis_initial n ρ z).symm
  | append_singleton ds D ih =>
    have hfun : (fun r : ℝ => Complex.exp (-(r : ℂ) * jetPolePhaseRate n ρ D.a) *
      physicalJetMixed n ρ ds ((lorentzJetPath D.a D.u D.v r).val • z)) =
      (fun r : ℝ => Complex.exp (-(r : ℂ) * jetPolePhaseRate n ρ D.a) *
      jetMixed n ρ ds (initialJetLabel n) ((lorentzJetPath D.a D.u D.v r).val • z)) := by
        funext r
        rw [ih _ (lorentz_jet_smul_pos _ hz)]
    rw [physicalJetMixed, List.foldl_append]
    change centeredJetDeriv n ρ D (physicalJetMixed n ρ ds) z = _
    unfold centeredJetDeriv
    rw [hfun]
    exact (jetMixed_hasDerivAt_append n ρ ds D (initialJetLabel n) z hz
      0 (SpinJetWindow.initial n)).deriv

private theorem continuousOn_jetMixed_chart (n : ℕ) (ρ θ : ℝ) (ds : List JetDirection)
    (l : SpinJetLabel) :
    ContinuousOn (fun x => jetMixed n ρ ds l (chartSpinor x θ)) (Icc 0 1) := by
  induction ds generalizing l with
  | nil =>
    have hc : Continuous (fun x => chartSpinor x θ) := by unfold chartSpinor; fun_prop
    have hm : Continuous (fun x => spinJetMonomial l.exponents (chartSpinor x θ)) := by
      unfold spinJetMonomial
      fun_prop
    have hc := (continuous_const.mul hm : Continuous (fun x =>
      (↑((jetRoot n) ^ (l.exponents.a + l.exponents.c)) : ℂ) *
        spinJetMonomial l.exponents (chartSpinor x θ)))
    refine hc.continuousOn.congr fun x hx => ?_
    simp [jetMixed, jetBasis, scaledSpinJet, spinJet, spinJetRadial, jetRoot,
      chartSpinor_size x θ hx, unitPhase]
  | cons A ds ih =>
    simp only [jetMixed]
    exact continuousOn_finset_sum _ fun i _ =>
      continuousOn_const.mul (ih (jetNext l i))

noncomputable def jetChartEnergy (n : ℕ) (θ : ℝ) (F : Spinor → ℂ) : ℝ :=
  ((n : ℝ) + 1) * (∫ x in (0 : ℝ)..1, ‖F (chartSpinor x θ)‖ ^ 2)

private theorem jetChartEnergy_sum_le (n : ℕ) (θ : ℝ) (F : Fin 8 → Spinor → ℂ)
    (hF : ∀ i, ContinuousOn (fun x => F i (chartSpinor x θ)) (Icc 0 1)) :
    jetChartEnergy n θ (fun z => ∑ i, F i z) ≤ 8 * ∑ i, jetChartEnergy n θ (F i) := by
  have hp : ContinuousOn (fun x => ‖∑ i, F i (chartSpinor x θ)‖ ^ 2) (Icc 0 1) :=
    (continuousOn_finset_sum _ fun i _ => hF i).norm.pow _
  have hq : ContinuousOn (fun x => (8 : ℝ) * ∑ i, ‖F i (chartSpinor x θ)‖ ^ 2) (Icc 0 1) :=
    continuousOn_const.mul (continuousOn_finset_sum _ fun i _ => (hF i).norm.pow _)
  have hpt (x : ℝ) : ‖∑ i, F i (chartSpinor x θ)‖ ^ 2 ≤
      (8 : ℝ) * ∑ i, ‖F i (chartSpinor x θ)‖ ^ 2 := by
    refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
    simpa [Fintype.card_fin] using
      (Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin 8))
        (fun _ => (1 : ℝ)) (fun i => ‖F i (chartSpinor x θ)‖))
  unfold jetChartEnergy
  calc
    _ ≤ ((n : ℝ) + 1) * (∫ x in (0 : ℝ)..1, (8 : ℝ) * ∑ i, ‖F i (chartSpinor x θ)‖ ^ 2) :=
      mul_le_mul_of_nonneg_left (integral_mono_on (by norm_num)
        (hp.intervalIntegrable_of_Icc (by norm_num)) (hq.intervalIntegrable_of_Icc (by norm_num))
        (fun x _ => hpt x)) (by positivity)
    _ = _ := by
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_finset_sum]
      · rw [← Finset.mul_sum]
        ring
      · intro i _
        exact ((hF i).norm.pow _).intervalIntegrable_of_Icc (by norm_num)

private theorem jetChartEnergy_mul (n : ℕ) (θ : ℝ) (c : ℂ) (F : Spinor → ℂ) :
    jetChartEnergy n θ (fun z => c * F z) = ‖c‖ ^ 2 * jetChartEnergy n θ F := by
  unfold jetChartEnergy
  simp_rw [norm_mul, mul_pow]
  rw [intervalIntegral.integral_const_mul]
  ring

private noncomputable def jetNormBudget (N : ℕ) : ℝ :=
  (((2 * N : ℕ) : ℝ) + 1) ^ (2 * N + 1) * ((2 * N).factorial : ℝ)

/-- Uniform chart energy bound after an arbitrary word of bounded
centered Lorentz generators. -/
theorem jetMixed_energy_le (n N k : ℕ) (γ θ M : ℝ) (hM : 0 ≤ M)
    (ds : List JetDirection) (hds : ∀ D ∈ ds, D.size ≤ M)
    (l : SpinJetLabel) (hl : SpinJetWindow n k l.depth l.exponents)
    (hk : k + ds.length ≤ N) :
    jetChartEnergy n θ (jetMixed n (γ * n / 2) ds l) ≤
      jetNormBudget N *
        (128 * (1 + |γ| + (N : ℝ)) * M * jetRoot n) ^ (2 * ds.length) := by
  let C := 16 * (1 + |γ| + (N : ℝ)) * M * jetRoot n
  have hC : 0 ≤ C := by dsimp [C]; positivity [jetRoot_pos n]
  have hB : 0 ≤ jetNormBudget N := by unfold jetNormBudget; positivity
  have hR : 0 ≤ jetRoot n := (jetRoot_pos n).le
  have hconst : 128 * (1 + |γ| + (N : ℝ)) * M * jetRoot n = 8 * C := by dsimp [C]; ring
  rw [hconst]
  induction ds generalizing k l with
  | nil =>
    simpa [jetChartEnergy, jetMixed, jetBasis, jetNormBudget] using
      (hl.mono (show k ≤ N by simpa using hk)).normalized_sq_norm_le
        (jetWeight n l.depth) (γ * n / 2) θ
  | cons A ds ih =>
    have hc (i : Fin 8) : ‖jetCoeff n (γ * n / 2) A.a A.u A.v l i‖ ≤ C := by
      refine (jetCoeff_norm_le (hl.mono (show k ≤ N by simp only [List.length_cons] at hk; omega))
        γ A.a A.u A.v i).trans ?_
      dsimp [C]
      apply mul_le_mul_of_nonneg_right _ hR
      exact mul_le_mul_of_nonneg_left (hds A (List.mem_cons_self ..)) (by positivity)
    let F (i : Fin 8) (z : Spinor) := jetCoeff n (γ * n / 2) A.a A.u A.v l i *
      jetMixed n (γ * n / 2) ds (jetNext l i) z
    have hF (i : Fin 8) : ContinuousOn (fun x => F i (chartSpinor x θ)) (Icc 0 1) :=
      continuousOn_const.mul (continuousOn_jetMixed_chart n _ θ ds _)
    have hterm (i : Fin 8) : jetChartEnergy n θ (F i) ≤
        C ^ 2 * (jetNormBudget N * (8 * C) ^ (2 * ds.length)) := by
      dsimp [F]
      rw [jetChartEnergy_mul]
      by_cases hi : jetCoeff n (γ * n / 2) A.a A.u A.v l i = 0
      · simp [hi]
        positivity
      · have hh := ih (k + 1) (fun D hD => hds D (List.mem_cons_of_mem _ hD))
            (jetNext l i) (jetNext_window hl (γ * n / 2) A.a A.u A.v i hi)
            (by simp only [List.length_cons] at hk; omega)
        exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hc i) 2) hh
          (by
            unfold jetChartEnergy
            apply mul_nonneg (by positivity)
            exact integral_nonneg (by norm_num) (fun _ _ => sq_nonneg _)) (by positivity)
    change jetChartEnergy n θ (fun z => ∑ i, F i z) ≤ _
    calc
      _ ≤ 8 * ∑ i, jetChartEnergy n θ (F i) := jetChartEnergy_sum_le n θ F hF
      _ ≤ 8 * ∑ _i : Fin 8, C ^ 2 * (jetNormBudget N * (8 * C) ^ (2 * ds.length)) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hterm i) (by norm_num)
      _ = _ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, List.length_cons]
        rw [show 2 * (ds.length + 1) = 2 * ds.length + 2 by omega, pow_add]
        ring

/-- The norm bound applies to repeated centered derivatives of the
actual coherent pole, not just to a formal row iteration. -/
theorem physicalJetMixed_energy_le (n : ℕ) (γ θ M : ℝ) (hM : 0 ≤ M)
    (ds : List JetDirection) (hds : ∀ D ∈ ds, D.size ≤ M) :
    jetChartEnergy n θ (physicalJetMixed n (γ * n / 2) ds) ≤
      jetNormBudget ds.length *
        (128 * (1 + |γ| + (ds.length : ℝ)) * M * jetRoot n) ^ (2 * ds.length) := by
  have heq : jetChartEnergy n θ (physicalJetMixed n (γ * n / 2) ds) =
      jetChartEnergy n θ (jetMixed n (γ * n / 2) ds (initialJetLabel n)) := by
    unfold jetChartEnergy
    congr 1
    apply integral_congr
    intro x hx
    rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hx
    dsimp
    rw [physicalJetMixed_eq _ _ _ _ (by rw [chartSpinor_size x θ hx]; norm_num)]
  rw [heq]
  exact jetMixed_energy_le n ds.length 0 γ θ M hM ds hds
    (initialJetLabel n) (SpinJetWindow.initial n) (by simp)

/-- Uniform fixed-order statement in the usual spin scaling. The
constant is independent of the label, the azimuth, and the chosen
word within the bound on generator coordinates. -/
theorem physicalJetMixed_energy_uniform (N : ℕ) (γ M : ℝ) (hM : 0 ≤ M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) (θ : ℝ) (ds : List JetDirection),
      ds.length = N → (∀ D ∈ ds, D.size ≤ M) →
      jetChartEnergy n θ (physicalJetMixed n (γ * n / 2) ds) ≤ C * ((n : ℝ) + 2) ^ N := by
  let A := 128 * (1 + |γ| + (N : ℝ)) * M
  let C := jetNormBudget N * A ^ (2 * N)
  have hC : 0 ≤ C := by dsimp [C, A, jetNormBudget]; positivity
  refine ⟨C, hC, fun n θ ds hlen hds => ?_⟩
  have h := physicalJetMixed_energy_le n γ θ M hM ds hds
  rw [hlen] at h
  change _ ≤ jetNormBudget N * (A * jetRoot n) ^ (2 * N) at h
  refine h.trans_eq ?_
  rw [mul_pow, pow_mul (jetRoot n) 2 N, jetRoot_sq]
  simp only [C, mul_assoc]

end SpinSummability.GrowingCut
