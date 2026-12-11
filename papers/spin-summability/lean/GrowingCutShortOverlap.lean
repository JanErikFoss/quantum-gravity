import GrowingCutShortJetProjective

/-!
# Suppression of an actual wedge from a gap in pole phases

We iterate the integrated skew identity directly on finite mixed jet
profiles. The proof does not need a self-adjoint extension of a
densely defined generator.
-/
namespace SpinSummability.GrowingCut
open Complex MeasureTheory Set
open scoped Matrix

set_option maxHeartbeats 1000000

private def JetRegular (F : Spinor → ℂ) : Prop :=
  Measurable F ∧ ∀ z, 0 < spinorSize z → ContinuousAt F z

private theorem jetMixed_regular (n : ℕ) (ρ : ℝ) (ds : List JetDirection) (l : SpinJetLabel) :
    JetRegular (jetMixed n ρ ds l) :=
  ⟨measurable_jetMixed n ρ ds l, jetMixed_continuousAt n ρ ds l⟩

private theorem JetRegular.pull {F : Spinor → ℂ} (hF : JetRegular F) (g : LorentzSpin) :
    JetRegular (lorentzSpinPull g F) := by
  refine ⟨lorentzSpinPull_measurable g hF.1, ?_⟩
  intro z hz
  have hp := (JetSpinPath.fixed g).pos_at 0 z hz
  change 0 < spinorSize (g.val • z) at hp
  have hc : Continuous (fun z : Spinor => g.val • z) := by
    simp_rw [Matrix.fin_two_smul_prod]
    fun_prop
  exact (hF.2 _ hp).comp hc.continuousAt

noncomputable def jetProjectivePair (n : ℕ) (F G : Spinor → ℂ) : ℂ :=
  ((n : ℂ) + 1) * ∫ x, star (F (spinRayUnitSection x)) * G (spinRayUnitSection x) ∂spinRayProb

private theorem JetRegular.prod_integrable {F G : Spinor → ℂ}
    (hF : JetRegular F) (hG : JetRegular G) :
    Integrable (fun x => star (F (spinRayUnitSection x)) * G (spinRayUnitSection x)) spinRayProb := by
  apply integrable_spinRayUnitSection (fun z => star (F z) * G z)
  · exact (Complex.continuous_conj.measurable.comp hF.1).mul hG.1
  · intro z hz
    have hp : 0 < spinorSize z := by rw [show spinorSize z = 1 from hz]; norm_num
    exact (((Complex.continuous_conj.continuousAt.comp (hF.2 z hp)).mul
      (hG.2 z hp))).continuousWithinAt

private theorem JetRegular.memLp {F : Spinor → ℂ} (hF : JetRegular F) :
    MemLp (fun x => F (spinRayUnitSection x)) 2 spinRayProb := by
  have hc : ContinuousOn F unitSpinorShell := by
    intro z hz
    have hp : 0 < spinorSize z := by rw [show spinorSize z = 1 from hz]; norm_num
    exact (hF.2 z hp).continuousWithinAt
  obtain ⟨C,hC⟩ := isCompact_unitSpinorShell.bddAbove_image hc.norm
  apply MemLp.of_bound (hF.1.comp spinRayUnitSection_measurable).aestronglyMeasurable C
  filter_upwards [spinRayUnitSection_ae_shell] with x hx
  exact hC ⟨_,hx,rfl⟩

private theorem jetProjectivePair_norm_le (n : ℕ) {F G : Spinor → ℂ}
    (hF : JetRegular F) (hG : JetRegular G) :
    ‖jetProjectivePair n F G‖ ≤
      Real.sqrt (jetProjectiveEnergy n F) * Real.sqrt (jetProjectiveEnergy n G) := by
  let p : SpinRay → ℂ := F ∘ spinRayUnitSection
  let q : SpinRay → ℂ := G ∘ spinRayUnitSection
  have hf : MemLp p (ENNReal.ofReal (2 : ℝ)) spinRayProb := by simpa using hF.memLp
  have hg : MemLp q (ENNReal.ofReal (2 : ℝ)) spinRayProb := by simpa using hG.memLp
  have hpq : (2 : ℝ).HolderConjugate 2 := by
    rw [Real.holderConjugate_iff]
    norm_num
  have hh := integral_mul_norm_le_Lp_mul_Lq hpq hf hg
  have h2 : (1 / ((2 : ℕ) : ℝ)) = (1 / 2 : ℝ) := rfl
  simp only [show (2 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast, h2,
    ← Real.sqrt_eq_rpow] at hh
  have hn : 0 ≤ (n : ℝ) + 1 := by positivity
  have hcn : ‖(n : ℂ) + 1‖ = (n : ℝ) + 1 := by
    rw [show (n : ℂ) + 1 = (↑((n : ℝ) + 1) : ℂ) by push_cast; rfl,
      Complex.norm_real, Real.norm_of_nonneg hn]
  unfold jetProjectivePair jetProjectiveEnergy
  rw [norm_mul, hcn, Real.sqrt_mul hn, Real.sqrt_mul hn]
  have hscale : Real.sqrt ((n : ℝ) + 1) * Real.sqrt ((n : ℝ) + 1) = (n : ℝ) + 1 := by
    rw [← sq, Real.sq_sqrt hn]
  have hmass (u v : ℝ) :
      (Real.sqrt ((n : ℝ) + 1) * u) * (Real.sqrt ((n : ℝ) + 1) * v) =
        ((n : ℝ) + 1) * (u * v) := by
    rw [show ∀ a b c : ℝ, (a*b)*(a*c) = (a*a)*(b*c) by intros; ring, hscale]
  rw [hmass]
  apply mul_le_mul_of_nonneg_left _ hn
  refine (norm_integral_le_integral_norm _).trans ?_
  simp_rw [norm_mul, norm_star]
  exact hh

private theorem jetProjectivePair_sum_left (n : ℕ) {J : Type*} [Fintype J]
    (c : J → ℂ) (F : J → Spinor → ℂ) (G : Spinor → ℂ)
    (hF : ∀ j, JetRegular (F j)) (hG : JetRegular G) :
    jetProjectivePair n (fun z => ∑ j, c j * F j z) G =
      ∑ j, star (c j) * jetProjectivePair n (F j) G := by
  unfold jetProjectivePair
  simp only [star_sum, StarMul.star_mul, Finset.sum_mul]
  have hcomm (x : SpinRay) (j : J) :
      star (F j (spinRayUnitSection x)) * star (c j) * G (spinRayUnitSection x) =
        star (c j) * (star (F j (spinRayUnitSection x)) * G (spinRayUnitSection x)) := by ring
  simp_rw [hcomm]
  rw [MeasureTheory.integral_finset_sum _ (fun i _ => ((hF i).prod_integrable hG).const_mul _)]
  simp_rw [MeasureTheory.integral_const_mul]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

private theorem jetProjectivePair_sum_right (n : ℕ) {J : Type*} [Fintype J]
    (c : J → ℂ) (F : Spinor → ℂ) (G : J → Spinor → ℂ)
    (hF : JetRegular F) (hG : ∀ j, JetRegular (G j)) :
    jetProjectivePair n F (fun z => ∑ j, c j * G j z) =
      ∑ j, c j * jetProjectivePair n F (G j) := by
  unfold jetProjectivePair
  simp only [Finset.mul_sum]
  simp_rw [mul_left_comm (star (F _))]
  rw [MeasureTheory.integral_finset_sum _ (fun i _ => (hF.prod_integrable (hG i)).const_mul _)]
  simp_rw [MeasureTheory.integral_const_mul]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

private theorem jetPolePhase_star (n : ℕ) (ρ : ℝ) (a : ℂ) :
    star (jetPolePhaseRate n ρ a) = -jetPolePhaseRate n ρ a := by
  apply Complex.ext
  · simp [jetPolePhaseRate_re]
  · simp

/-- The first row is the exact generator with the pole phase removed,
pointwise on the nonzero spinor domain. -/
theorem jetBasis_centered_one (n k : ℕ) (ρ : ℝ) (D : JetDirection)
    (l : SpinJetLabel) (hl : SpinJetWindow n k l.depth l.exponents)
    (z : Spinor) (hz : 0 < spinorSize z) :
    jetMixed n ρ [D] l z =
      (↑((jetRoot n) ^ (l.exponents.a + l.exponents.c)) : ℂ) *
        spinJetGenerator (jetWeight n l.depth) ρ l.exponents D.a D.u D.v z -
      jetPolePhaseRate n ρ D.a * jetBasis n ρ l z := by
  let P := JetSpinPath.lorentz D.a D.u D.v
  have he := P.spinJet_deriv (jetWeight n l.depth) ρ l.exponents 0 z hz
  have hphase : HasDerivAt
      (fun r : ℝ => Complex.exp (-(r : ℂ) * jetPolePhaseRate n ρ D.a))
      (-jetPolePhaseRate n ρ D.a) 0 := by
    simpa [Pi.neg_apply] using
      ((((hasDerivAt_id (0 : ℝ)).ofReal_comp).neg).mul_const (jetPolePhaseRate n ρ D.a)).cexp
  have h := hphase.mul (he.const_mul (↑((jetRoot n) ^ (l.exponents.a + l.exponents.c)) : ℂ))
  have hr := jetBasis_hasDerivAt n ρ D.a D.u D.v l z hz hl.1 hl.2.1
  have hn := hr.unique h
  simpa only [jetMixed, P, JetSpinPath.lorentz_point_zero, JetSpinPath.lorentz_vel_zero,
    spinJetGenerator, jetBasis, scaledSpinJet, jetRoot, Complex.ofReal_zero, neg_zero,
    zero_mul, Complex.exp_zero, one_mul, neg_mul, add_comm, sub_eq_add_neg, mul_assoc] using hn

/-- The complex gap in the two pole phase rates. It is purely
imaginary, and its norm is the gap for the symmetric generator. -/
noncomputable def jetPoleGap (n : ℕ) (ρ : ℝ) (D : JetDirection) (g h : LorentzSpin) : ℂ :=
  jetPolePhaseRate n ρ (D.ad g).a - jetPolePhaseRate n ρ (D.ad h).a

theorem jetBasis_phase_transfer (n k j : ℕ) (ρ : ℝ) (D : JetDirection) (g h : LorentzSpin)
    (l m : SpinJetLabel) (hl : SpinJetWindow n k l.depth l.exponents)
    (hm : SpinJetWindow n j m.depth m.exponents) :
    let F := lorentzSpinPull g (jetBasis n ρ l)
    let G := lorentzSpinPull h (jetBasis n ρ m)
    let F' := lorentzSpinPull g (jetMixed n ρ [D.ad g] l)
    let G' := lorentzSpinPull h (jetMixed n ρ [D.ad h] m)
    jetPoleGap n ρ D g h * jetProjectivePair n F G =
      jetProjectivePair n F' G + jetProjectivePair n F G' := by
  let F := lorentzSpinPull g (jetBasis n ρ l)
  let G := lorentzSpinPull h (jetBasis n ρ m)
  let F' := lorentzSpinPull g (jetMixed n ρ [D.ad g] l)
  let G' := lorentzSpinPull h (jetMixed n ρ [D.ad h] m)
  let c := jetPoleGap n ρ D g h
  let a := jetPolePhaseRate n ρ (D.ad g).a
  let b := jetPolePhaseRate n ρ (D.ad h).a
  have hc : c = a - b := rfl
  have hrF : JetRegular F := (jetMixed_regular n ρ [] l).pull g
  have hrG : JetRegular G := (jetMixed_regular n ρ [] m).pull h
  have hrF' : JetRegular F' := (jetMixed_regular n ρ [D.ad g] l).pull g
  have hrG' : JetRegular G' := (jetMixed_regular n ρ [D.ad h] m).pull h
  let C₁ : ℂ := ↑((jetRoot n) ^ (l.exponents.a + l.exponents.c))
  let C₂ : ℂ := ↑((jetRoot n) ^ (m.exponents.a + m.exponents.c))
  let U (z : Spinor) := spinJetGenerator (jetWeight n l.depth) ρ l.exponents
    (D.ad g).a (D.ad g).u (D.ad g).v (g.val • z)
  let V (z : Spinor) := spinJetGenerator (jetWeight n m.depth) ρ m.exponents
    (D.ad h).a (D.ad h).u (D.ad h).v (h.val • z)
  let X (z : Spinor) := spinJet (jetWeight n l.depth) ρ l.exponents (g.val • z)
  let Y (z : Spinor) := spinJet (jetWeight n m.depth) ρ m.exponents (h.val • z)
  have hF (z : Spinor) : F z = C₁ * X z := rfl
  have hG (z : Spinor) : G z = C₂ * Y z := rfl
  have hS : (∫ x, star (U (spinRayUnitSection x)) * Y (spinRayUnitSection x) +
      star (X (spinRayUnitSection x)) * V (spinRayUnitSection x) ∂spinRayProb) = 0 :=
    physicalSpinJetPair_transported_skew n l.depth m.depth ρ l.exponents m.exponents
      hl.1 hl.2.1 hm.1 hm.2.1 g h D
  have hInt : (∫ x, star (F' (spinRayUnitSection x)) * G (spinRayUnitSection x) +
      star (F (spinRayUnitSection x)) * G' (spinRayUnitSection x) -
      c * (star (F (spinRayUnitSection x)) * G (spinRayUnitSection x)) ∂spinRayProb) = 0 := by
    rw [← mul_zero (star C₁ * C₂), ← hS, ← MeasureTheory.integral_const_mul]
    apply MeasureTheory.integral_congr_ae
    filter_upwards [spinRayUnitSection_ae_shell] with x hx
    let z := spinRayUnitSection x
    have hp : 0 < spinorSize z := by rw [show spinorSize z = 1 from hx]; norm_num
    have hpG := (JetSpinPath.fixed g).pos_at 0 z hp
    have hpH := (JetSpinPath.fixed h).pos_at 0 z hp
    change 0 < spinorSize (g.val • z) at hpG
    change 0 < spinorSize (h.val • z) at hpH
    have h₁ : F' z = C₁ * U z - a * F z := jetBasis_centered_one n k ρ (D.ad g) l hl _ hpG
    have h₂ : G' z = C₂ * V z - b * G z := jetBasis_centered_one n j ρ (D.ad h) m hm _ hpH
    change star (F' z) * G z + star (F z) * G' z - c * (star (F z) * G z) =
      star C₁ * C₂ * (star (U z) * Y z + star (X z) * V z)
    rw [h₁, h₂, hc, hF, hG]
    simp only [star_sub, StarMul.star_mul]
    rw [jetPolePhase_star]
    ring
  let S₁ (x : SpinRay) := star (F' (spinRayUnitSection x)) * G (spinRayUnitSection x)
  let S₂ (x : SpinRay) := star (F (spinRayUnitSection x)) * G' (spinRayUnitSection x)
  let S₀ (x : SpinRay) := star (F (spinRayUnitSection x)) * G (spinRayUnitSection x)
  change (∫ x, (S₁ + S₂) x - c * S₀ x ∂spinRayProb) = 0 at hInt
  rw [MeasureTheory.integral_sub (f := S₁ + S₂) (g := fun x => c * S₀ x)
    ((hrF'.prod_integrable hrG).add (hrF.prod_integrable hrG'))
    ((hrF.prod_integrable hrG).const_mul _),
    MeasureTheory.integral_add' (f := S₁) (g := S₂) (hrF'.prod_integrable hrG) (hrF.prod_integrable hrG'),
    MeasureTheory.integral_const_mul] at hInt
  change c * (((n : ℂ) + 1) * (∫ x, S₀ x ∂spinRayProb)) =
    ((n : ℂ) + 1) * (∫ x, S₁ x ∂spinRayProb) +
      ((n : ℂ) + 1) * (∫ x, S₂ x ∂spinRayProb)
  rw [← mul_add, mul_left_comm c, ← (sub_eq_zero.mp hInt)]

private theorem jetProjectivePair_left_cons (n : ℕ) (ρ : ℝ) (A : JetDirection)
    (ds : List JetDirection) (l : SpinJetLabel) (g : LorentzSpin)
    (G : Spinor → ℂ) (hG : JetRegular G) :
    jetProjectivePair n (lorentzSpinPull g (jetMixed n ρ (A :: ds) l)) G =
      ∑ i, star (jetCoeff n ρ A.a A.u A.v l i) *
        jetProjectivePair n (lorentzSpinPull g (jetMixed n ρ ds (jetNext l i))) G := by
  exact jetProjectivePair_sum_left n _ _ G (fun i => (jetMixed_regular n ρ ds (jetNext l i)).pull g) hG

private theorem jetProjectivePair_right_cons (n : ℕ) (ρ : ℝ) (A : JetDirection)
    (ds : List JetDirection) (l : SpinJetLabel) (g : LorentzSpin)
    (F : Spinor → ℂ) (hF : JetRegular F) :
    jetProjectivePair n F (lorentzSpinPull g (jetMixed n ρ (A :: ds) l)) =
      ∑ i, jetCoeff n ρ A.a A.u A.v l i *
        jetProjectivePair n F (lorentzSpinPull g (jetMixed n ρ ds (jetNext l i))) := by
  exact jetProjectivePair_sum_right n _ F _ hF (fun i => (jetMixed_regular n ρ ds (jetNext l i)).pull g)

/-- Move one centered derivative to both sides of the actual
projective pairing, on arbitrary previously differentiated jets. -/
theorem jetMixed_phase_transfer (n : ℕ) (ρ : ℝ) (D : JetDirection) (g h : LorentzSpin)
    (ds es : List JetDirection) (l m : SpinJetLabel) (k j : ℕ)
    (hl : SpinJetWindow n k l.depth l.exponents) (hm : SpinJetWindow n j m.depth m.exponents) :
    let F := lorentzSpinPull g (jetMixed n ρ ds l)
    let G := lorentzSpinPull h (jetMixed n ρ es m)
    let F' := lorentzSpinPull g (jetMixed n ρ (ds ++ [D.ad g]) l)
    let G' := lorentzSpinPull h (jetMixed n ρ (es ++ [D.ad h]) m)
    jetPoleGap n ρ D g h * jetProjectivePair n F G =
      jetProjectivePair n F' G + jetProjectivePair n F G' := by
  induction ds generalizing l k with
  | nil =>
    induction es generalizing m j with
    | nil => exact jetBasis_phase_transfer n k j ρ D g h l m hl hm
    | cons A es ih =>
      dsimp only [List.cons_append]
      rw [jetProjectivePair_right_cons _ _ _ _ _ _ _ ((jetMixed_regular n ρ [] l).pull g),
        jetProjectivePair_right_cons _ _ _ _ _ _ _ ((jetMixed_regular n ρ ([] ++ [D.ad g]) l).pull g),
        jetProjectivePair_right_cons _ _ _ _ _ _ _ ((jetMixed_regular n ρ [] l).pull g),
        Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : jetCoeff n ρ A.a A.u A.v m i = 0
      · simp [hi]
      · have hh := ih (jetNext m i) (j+1) (jetNext_window hm ρ A.a A.u A.v i hi)
        rw [mul_left_comm, hh, mul_add]
  | cons A ds ih =>
    dsimp only [List.cons_append]
    rw [jetProjectivePair_left_cons _ _ _ _ _ _ _ ((jetMixed_regular n ρ es m).pull h),
      jetProjectivePair_left_cons _ _ _ _ _ _ _ ((jetMixed_regular n ρ es m).pull h),
      jetProjectivePair_left_cons _ _ _ _ _ _ _ ((jetMixed_regular n ρ (es ++ [D.ad h]) m).pull h),
      Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : jetCoeff n ρ A.a A.u A.v l i = 0
    · simp [hi]
    · have hh := ih (jetNext l i) (k+1) (jetNext_window hl ρ A.a A.u A.v i hi)
      rw [mul_left_comm, hh, mul_add]

private theorem overlap_recurrence_bound (c : ℂ) (B S : ℝ) (hc : 0 < ‖c‖) (N : ℕ)
    (W : ℕ → ℕ → ℂ) (hstep : ∀ i j, c * W i j = W (i+1) j + W i (j+1))
    (hbase : ∀ i j, i+j ≤ N → ‖W i j‖ ≤ B * S ^ (i+j)) :
    ‖W 0 0‖ ≤ B * (2 * S / ‖c‖) ^ N := by
  have h (k i j : ℕ) (hijk : i+j+k ≤ N) :
      ‖c‖ ^ k * ‖W i j‖ ≤ B * 2 ^ k * S ^ (i+j+k) := by
    induction k generalizing i j with
    | zero => simpa using hbase i j (by omega)
    | succ k ih =>
      have ht : ‖c‖ * ‖W i j‖ ≤ ‖W (i+1) j‖ + ‖W i (j+1)‖ := by
        rw [← norm_mul, hstep]
        exact norm_add_le _ _
      calc
        _ = ‖c‖ ^ k * (‖c‖ * ‖W i j‖) := by rw [pow_succ, mul_assoc]
        _ ≤ ‖c‖ ^ k * (‖W (i+1) j‖ + ‖W i (j+1)‖) :=
          mul_le_mul_of_nonneg_left ht (by positivity)
        _ ≤ B * 2 ^ k * S ^ ((i+1)+j+k) + B * 2 ^ k * S ^ (i+(j+1)+k) := by
          rw [mul_add]
          exact add_le_add (ih (i+1) j (by omega)) (ih i (j+1) (by omega))
        _ = _ := by
          rw [show (i+1)+j+k = i+j+(k+1) by omega, show i+(j+1)+k = i+j+(k+1) by omega, pow_succ (2 : ℝ)]
          ring
  rw [div_pow, ← mul_div_assoc, le_div_iff₀ (pow_pos hc _), mul_comm ‖W 0 0‖, mul_pow, ← mul_assoc]
  simpa using h N 0 0 (by simp)

private theorem jetProjectiveBudget_mono {i j : ℕ} (h : i ≤ j) :
    jetProjectiveBudget i ≤ jetProjectiveBudget j := by
  unfold jetProjectiveBudget
  have h₁ : ((2 * i : ℕ) : ℝ) + 1 ≤ ((2 * j : ℕ) : ℝ) + 1 := by
    exact_mod_cast (show 2*i+1 ≤ 2*j+1 by omega)
  have h₂ : 1 ≤ ((2 * j : ℕ) : ℝ) + 1 := le_add_of_nonneg_left (Nat.cast_nonneg _)
  have h₃ : ((2 * i).factorial : ℝ) ≤ ((2 * j).factorial : ℝ) := by
    exact_mod_cast Nat.factorial_le (show 2*i ≤ 2*j by omega)
  exact mul_le_mul ((pow_le_pow_left₀ (by positivity) h₁ _).trans
    (pow_le_pow_right₀ h₂ (by omega))) h₃ (by positivity) (by positivity)

private theorem jetRepeat_energy_bound (n N i : ℕ) (hi : i ≤ N) (γ R : ℝ)
    (D : JetDirection) (g : LorentzSpin) (hg : lorentzRapidity g ≤ R) :
    let S := 128 * (1 + |γ| + (N : ℝ)) * ((1 + 24 * Real.cosh R) * D.size) * jetRoot n
    jetProjectiveEnergy n
      (lorentzSpinPull g (jetMixed n (γ * n / 2) (List.replicate i (D.ad g)) (initialJetLabel n))) ≤
      jetProjectiveBudget N * S ^ (2*i) := by
  have hD : 0 ≤ D.size := by unfold JetDirection.size; positivity
  have hc := jetProjectiveEnergy_ad_transport_le n γ D.size R hD (List.replicate i D)
    (by intro E hE; rw [(List.mem_replicate.mp hE).2]) g hg
  simp only [List.length_replicate, List.map_replicate] at hc
  refine hc.trans ?_
  apply mul_le_mul (jetProjectiveBudget_mono hi) _ (by positivity [jetRoot_pos n, Real.cosh_pos R])
    (by unfold jetProjectiveBudget; positivity)
  apply pow_le_pow_left₀ (by positivity [jetRoot_pos n, Real.cosh_pos R])
  have h' : (i : ℝ) ≤ N := by exact_mod_cast hi
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (by linarith) (by norm_num))
    (by positivity [Real.cosh_pos R])) (jetRoot_pos n).le

/-- Explicit suppression of the normalized overlap of two independently
transported coherent poles, conditional on their phase gap being
nonzero. All angular and spin bounds here are on the physical pairing. -/
theorem transportedPoleOverlap_le_phaseGap (n N : ℕ) (γ R : ℝ) (D : JetDirection)
    (g h : LorentzSpin) (hg : lorentzRapidity g ≤ R) (hh : lorentzRapidity h ≤ R)
    (hgap : 0 < ‖jetPoleGap n (γ * n / 2) D g h‖) :
    let S := 128 * (1 + |γ| + (N : ℝ)) * ((1 + 24 * Real.cosh R) * D.size) * jetRoot n
    ‖jetProjectivePair n (lorentzSpinPull g (coherentHomogeneous n (γ * n / 2) (0,1)))
        (lorentzSpinPull h (coherentHomogeneous n (γ * n / 2) (0,1)))‖ ≤
      jetProjectiveBudget N * (2 * S / ‖jetPoleGap n (γ * n / 2) D g h‖) ^ N := by
  let ρ := γ * n / 2
  let S := 128 * (1 + |γ| + (N : ℝ)) * ((1 + 24 * Real.cosh R) * D.size) * jetRoot n
  let B := jetProjectiveBudget N
  let J := initialJetLabel n
  let X (i : ℕ) := lorentzSpinPull g (jetMixed n ρ (List.replicate i (D.ad g)) J)
  let Y (j : ℕ) := lorentzSpinPull h (jetMixed n ρ (List.replicate j (D.ad h)) J)
  let W (i j : ℕ) := jetProjectivePair n (X i) (Y j)
  have hstep (i j : ℕ) : jetPoleGap n ρ D g h * W i j = W (i+1) j + W i (j+1) := by
    simpa only [W, X, Y, List.replicate_add, List.replicate_one] using
      jetMixed_phase_transfer n ρ D g h (List.replicate i (D.ad g)) (List.replicate j (D.ad h))
        J J 0 0 (SpinJetWindow.initial n) (SpinJetWindow.initial n)
  have hS : 0 ≤ S := by dsimp [S]; unfold JetDirection.size; positivity [jetRoot_pos n, Real.cosh_pos R]
  have hB : 0 ≤ B := by dsimp [B]; unfold jetProjectiveBudget; positivity
  have hbase (i j : ℕ) (hij : i+j ≤ N) : ‖W i j‖ ≤ B * S ^ (i+j) := by
    have hX := jetRepeat_energy_bound n N i (by omega) γ R D g hg
    have hY := jetRepeat_energy_bound n N j (by omega) γ R D h hh
    have hXY := jetProjectivePair_norm_le n
      ((jetMixed_regular n ρ (List.replicate i (D.ad g)) J).pull g)
      ((jetMixed_regular n ρ (List.replicate j (D.ad h)) J).pull h)
    apply hXY.trans
    change Real.sqrt (jetProjectiveEnergy n (X i)) * Real.sqrt (jetProjectiveEnergy n (Y j)) ≤ _
    calc
      _ ≤ Real.sqrt (B * S ^ (2*i)) * Real.sqrt (B * S ^ (2*j)) :=
        mul_le_mul (Real.sqrt_le_sqrt hX) (Real.sqrt_le_sqrt hY) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      _ = _ := by
        rw [Real.sqrt_mul hB, Real.sqrt_mul hB, Nat.mul_comm 2 i, Nat.mul_comm 2 j,
          pow_mul S i 2, pow_mul S j 2, Real.sqrt_sq (pow_nonneg hS _),
          Real.sqrt_sq (pow_nonneg hS _), pow_add]
        rw [show ∀ a b c : ℝ, (a*b)*(a*c) = a^2*(b*c) by intros; ring, Real.sq_sqrt hB]
  have he := overlap_recurrence_bound (jetPoleGap n ρ D g h) B S hgap N W hstep hbase
  have hinitial : jetMixed n ρ [] J = coherentHomogeneous n ρ (0,1) := funext (jetBasis_initial n ρ)
  simpa only [W, X, Y, List.replicate_zero, hinitial] using he

/-- In particular, the actual Lorentzian wedge between the standard
highest-weight poles has inverse-power suppression in this exact
phase gap. -/
theorem coherentLorentzWedge_poles_le_phaseGap (n N : ℕ) (γ R : ℝ) (D : JetDirection)
    (g : LorentzSpin) (hg : lorentzRapidity g ≤ R)
    (hgap : 0 < ‖jetPoleGap n (γ * n / 2) D 1 g‖) :
    let S := 128 * (1 + |γ| + (N : ℝ)) * ((1 + 24 * Real.cosh R) * D.size) * jetRoot n
    ‖coherentLorentzWedge n (γ * n / 2) g (0,1) (0,1)‖ ≤
      jetProjectiveBudget N * (2 * S / ‖jetPoleGap n (γ * n / 2) D 1 g‖) ^ N := by
  have hr : 0 ≤ R := (lorentz_cartan_intrinsic g).1.trans hg
  have h₀ : lorentzRapidity (1 : LorentzSpin) ≤ R := by simpa using hr
  have he := transportedPoleOverlap_le_phaseGap n N γ R D 1 g h₀ hg hgap
  rw [lorentzSpinPull_one] at he
  have hPair : jetProjectivePair n (coherentHomogeneous n (γ*n/2) (0,1))
      (lorentzSpinPull g (coherentHomogeneous n (γ*n/2) (0,1))) =
      coherentLorentzWedge n (γ*n/2) g (0,1) (0,1) := by
    simp only [jetProjectivePair, coherentLorentzWedge, Nat.cast_add, Nat.cast_one]
    rfl
  rw [hPair] at he
  exact he

/-- Lift a unit coherent spinor to a compact frame at the pole. -/
def coherentPoleFrame (z : Spinor) (hz : spinorSize z = 1) : SpinRotation :=
  spinRotationOf (star z.2) (-star z.1) (by
    simp only [Complex.star_def, normSq_conj, normSq_neg]
    simpa only [spinorSize, Complex.sq_norm, add_comm] using hz)

theorem coherentPoleFrame_transpose (z : Spinor) (hz : spinorSize z = 1) :
    spinRotate (spinRotationTranspose (coherentPoleFrame z hz)) (0,1) = z := by
  rw [spinRotate, spinRotationTranspose_val, Matrix.fin_two_smul_prod]
  change ((coherentPoleFrame z hz).val 0 0 * 0 + (coherentPoleFrame z hz).val 1 0 * 1,
    (coherentPoleFrame z hz).val 0 1 * 0 + (coherentPoleFrame z hz).val 1 1 * 1) = _
  simp [coherentPoleFrame, spinRotationOf, ← starRingEnd_apply]

/-- Short-edge analytic estimate for arbitrary unit coherent
endpoints, expressed in their compact frames. No geometric
mismatch assumption has been substituted for the exact phase gap. -/
theorem coherentLorentzWedge_le_frame_phaseGap (n N : ℕ) (γ R : ℝ) (D : JetDirection)
    (g : LorentzSpin) (hg : lorentzRapidity g ≤ R) (u v : Spinor)
    (hu : spinorSize u = 1) (hv : spinorSize v = 1)
    (hgap : 0 < ‖jetPoleGap n (γ * n / 2) D
      (includeSpinRotation (coherentPoleFrame u hu))
      (includeSpinRotation (coherentPoleFrame v hv) * g)‖) :
    let S := 128 * (1 + |γ| + (N : ℝ)) * ((1 + 24 * Real.cosh R) * D.size) * jetRoot n
    ‖coherentLorentzWedge n (γ * n / 2) g u v‖ ≤
      jetProjectiveBudget N *
        (2 * S / ‖jetPoleGap n (γ * n / 2) D (includeSpinRotation (coherentPoleFrame u hu))
          (includeSpinRotation (coherentPoleFrame v hv) * g)‖) ^ N := by
  let k := coherentPoleFrame u hu
  let l := coherentPoleFrame v hv
  have hleft : lorentzRapidity (includeSpinRotation k) ≤ R := by
    have h := lorentzRapidity_K_biinvariant (1 : LorentzSpin) k 1
    simpa using (show lorentzRapidity (includeSpinRotation k * 1 * includeSpinRotation 1) ≤ R by
      rw [h, lorentzRapidity_one]
      exact (lorentz_cartan_intrinsic g).1.trans hg)
  have hright : lorentzRapidity (includeSpinRotation l * g) ≤ R := by
    simpa using (lorentzRapidity_K_biinvariant g l 1).le.trans hg
  have he := transportedPoleOverlap_le_phaseGap n N γ R D
    (includeSpinRotation k) (includeSpinRotation l * g) hleft hright hgap
  have hPair : jetProjectivePair n
      (lorentzSpinPull (includeSpinRotation k) (coherentHomogeneous n (γ*n/2) (0,1)))
      (lorentzSpinPull (includeSpinRotation l * g) (coherentHomogeneous n (γ*n/2) (0,1))) =
      coherentLorentzWedge n (γ*n/2) g u v := by
    simp only [jetProjectivePair, coherentLorentzWedge, Nat.cast_add, Nat.cast_one]
    congr 1
    apply MeasureTheory.integral_congr_ae
    filter_upwards with x
    change star (coherentHomogeneous n (γ*n/2) (0,1) (spinRotate k (spinRayUnitSection x))) *
      coherentHomogeneous n (γ*n/2) (0,1) ((includeSpinRotation l * g).val • spinRayUnitSection x) =
      lorentzWedgeIntegrand n (γ*n/2) g u v (spinRayUnitSection x)
    rw [Matrix.SpecialLinearGroup.coe_mul, SemigroupAction.mul_smul]
    change _ * coherentHomogeneous n (γ*n/2) (0,1) (spinRotate l (g.val • spinRayUnitSection x)) = _
    rw [coherentHomogeneous_rotate, coherentHomogeneous_rotate,
      coherentPoleFrame_transpose u hu, coherentPoleFrame_transpose v hv]
    rfl
  rw [hPair] at he
  exact he

end SpinSummability.GrowingCut
