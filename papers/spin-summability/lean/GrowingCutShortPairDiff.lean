import GrowingCutShortUnitary
import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Differentiating a physical projective pairing

Unit representatives lie almost everywhere in a fixed compact spinor
shell. Joint continuity there supplies the uniform dominating bound
for differentiation under the probability integral.
-/
namespace SpinSummability.GrowingCut
open Complex Set MeasureTheory Filter Metric
open scoped Topology

set_option maxHeartbeats 1000000

theorem continuous_spinorSize : Continuous spinorSize := by
  unfold spinorSize
  fun_prop

def unitSpinorShell : Set Spinor := {z | spinorSize z = 1}

theorem isCompact_unitSpinorShell : IsCompact unitSpinorShell := by
  apply isCompact_of_isClosed_isBounded
  · exact isClosed_eq continuous_spinorSize continuous_const
  · refine (isBounded_closedBall (x := (0 : Spinor)) (r := 1)).subset ?_
    intro z hz
    change ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2 = 1 at hz
    have h₁ := norm_nonneg z.1
    have h₂ := norm_nonneg z.2
    rw [mem_closedBall_zero_iff, Prod.norm_def, max_le_iff]
    exact ⟨by nlinarith [sq_nonneg ‖z.2‖], by nlinarith [sq_nonneg ‖z.1‖]⟩

theorem affineUnitSection_mem_shell (w : ℂ) : affineUnitSection w ∈ unitSpinorShell := by
  let r : ℝ := Real.sqrt (1 + ‖w‖ ^ 2)
  have hr : 0 < r := by dsimp [r]; positivity
  have hr₂ : r ^ 2 = 1 + ‖w‖ ^ 2 := by dsimp [r]; exact Real.sq_sqrt (by positivity)
  change ‖(↑(r⁻¹) : ℂ) * w‖ ^ 2 + ‖(↑(r⁻¹) : ℂ) * (1 : ℂ)‖ ^ 2 = 1
  rw [mul_one, norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hr.le),
    mul_pow, inv_pow, hr₂]
  field_simp
  ring

theorem spinRayUnitSection_ae_shell :
    ∀ᵐ x ∂spinRayProb, spinRayUnitSection x ∈ unitSpinorShell := by
  unfold spinRayProb
  apply (ae_map_iff spinRay_coe_measurable.aemeasurable
    (isCompact_unitSpinorShell.isClosed.measurableSet.preimage
      spinRayUnitSection_measurable)).2
  exact Eventually.of_forall fun w => by
    rw [spinRayUnitSection_coe]
    exact affineUnitSection_mem_shell w

/-- A measured spinor expression continuous on the unit shell is
integrable against the physical ray probability. -/
theorem integrable_spinRayUnitSection (F : Spinor → ℂ) (hm : Measurable F)
    (hc : ContinuousOn F unitSpinorShell) :
    Integrable (fun x => F (spinRayUnitSection x)) spinRayProb := by
  have hb := isCompact_unitSpinorShell.bddAbove_image hc.norm
  obtain ⟨C, hC⟩ := hb
  refine Integrable.of_bound (hm.comp spinRayUnitSection_measurable).aestronglyMeasurable C ?_
  filter_upwards [spinRayUnitSection_ae_shell] with x hx
  exact hC ⟨_, hx, rfl⟩

/-- Differentiation for a pairing represented on the normalized
spinor shell. No integrability or derivative bound is left as an
extra hypothesis once the chart-level continuity is established. -/
theorem hasDerivAt_projectiveSpinIntegral
    (F F' : ℝ → Spinor → ℂ)
    (hm : ∀ r, Measurable (F r)) (hm' : Measurable (F' 0))
    (hF : ContinuousOn (F 0) unitSpinorShell)
    (hF' : ContinuousOn (fun p : ℝ × Spinor => F' p.1 p.2)
      (Icc (-1 : ℝ) 1 ×ˢ unitSpinorShell))
    (hd : ∀ z ∈ unitSpinorShell, ∀ r ∈ Ioo (-1 : ℝ) 1,
      HasDerivAt (fun s => F s z) (F' r z) r) :
    HasDerivAt (fun r => ∫ x, F r (spinRayUnitSection x) ∂spinRayProb)
      (∫ x, F' 0 (spinRayUnitSection x) ∂spinRayProb) 0 := by
  have hK := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).prod isCompact_unitSpinorShell
  obtain ⟨C, hC⟩ := hK.bddAbove_image hF'.norm
  have hI (r : ℝ) (hr : r ∈ ball (0 : ℝ) 1) : r ∈ Ioo (-1 : ℝ) 1 := by
    rw [mem_ball, Real.dist_eq, sub_zero, abs_lt] at hr
    exact hr
  have hbound : ∀ᵐ x ∂spinRayProb, ∀ r ∈ ball (0 : ℝ) 1, ‖F' r (spinRayUnitSection x)‖ ≤ C := by
    filter_upwards [spinRayUnitSection_ae_shell] with x hx r hr
    exact hC ⟨(r,spinRayUnitSection x), ⟨Ioo_subset_Icc_self (hI r hr),hx⟩, rfl⟩
  have hdiff : ∀ᵐ x ∂spinRayProb, ∀ r ∈ ball (0 : ℝ) 1,
      HasDerivAt (fun s => F s (spinRayUnitSection x)) (F' r (spinRayUnitSection x)) r := by
    filter_upwards [spinRayUnitSection_ae_shell] with x hx r hr
    exact hd _ hx r (hI r hr)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := spinRayProb)
    (bound := fun _ => C) (F := fun r x => F r (spinRayUnitSection x))
    (F' := fun r x => F' r (spinRayUnitSection x)) (by norm_num)
    (Eventually.of_forall fun r => ((hm r).comp spinRayUnitSection_measurable).aestronglyMeasurable)
    (integrable_spinRayUnitSection (F 0) (hm 0) hF)
    (hm'.comp spinRayUnitSection_measurable).aestronglyMeasurable hbound (integrable_const C) hdiff).2

/-- Pointwise first derivative of the jet as a function of base and
velocity. This is the same product-rule expression used in the row
formalization. -/
noncomputable def spinJetDiff (q ρ : ℝ) (e : SpinJetPowers) (z v : Spinor) : ℂ :=
  ((q : ℂ) + (ρ : ℂ) * I) * (spinorSizeTangent z v : ℂ) * spinJet (q - 1) ρ e z +
    spinJetRadial q ρ (spinorSize z) * spinJetMonomialTangent e z v

theorem spinJet_continuousAt (q ρ : ℝ) (e : SpinJetPowers) (z : Spinor)
    (hz : 0 < spinorSize z) : ContinuousAt (spinJet q ρ e) z := by
  have hlog := (Real.continuousAt_log (ne_of_gt hz)).comp continuous_spinorSize.continuousAt
  unfold spinJet spinJetRadial unitPhase spinJetMonomial
  fun_prop

theorem spinJetDiff_continuousAt (q ρ : ℝ) (e : SpinJetPowers) (z v : Spinor)
    (hz : 0 < spinorSize z) :
    ContinuousAt (fun p : Spinor × Spinor => spinJetDiff q ρ e p.1 p.2) (z,v) := by
  have hj : ContinuousAt (fun p : Spinor × Spinor => spinJet (q - 1) ρ e p.1) (z,v) := by
    change ContinuousAt (spinJet (q - 1) ρ e ∘ Prod.fst) (z,v)
    exact (spinJet_continuousAt (q - 1) ρ e z hz).comp
      (continuous_fst.continuousAt (x := (z,v)))
  have hlog := ((Real.continuousAt_log (ne_of_gt hz)).comp
    continuous_spinorSize.continuousAt).comp (continuous_fst.continuousAt (x := (z,v)))
  unfold spinJetDiff spinJetRadial unitPhase spinorSizeTangent spinJetMonomialTangent
  fun_prop

theorem measurable_spinJet (q ρ : ℝ) (e : SpinJetPowers) : Measurable (spinJet q ρ e) := by
  unfold spinJet spinJetRadial unitPhase spinJetMonomial spinorSize
  fun_prop

theorem measurable_spinJetDiff (q ρ : ℝ) (e : SpinJetPowers) :
    Measurable (fun p : Spinor × Spinor => spinJetDiff q ρ e p.1 p.2) := by
  unfold spinJetDiff spinJet spinJetMonomial spinJetRadial unitPhase spinorSizeTangent
    spinJetMonomialTangent spinorSize
  fun_prop

/-- A differentiable spinor path with velocity jointly continuous in
the path parameter and base spinor. -/
structure JetSpinPath where
  point : ℝ × Spinor → Spinor
  vel : ℝ × Spinor → Spinor
  continuous_at : Continuous point
  continuous_vel : Continuous vel
  deriv_fst : ∀ r z, HasDerivAt (fun s => (point (s,z)).1) (vel (r,z)).1 r
  deriv_snd : ∀ r z, HasDerivAt (fun s => (point (s,z)).2) (vel (r,z)).2 r
  pos_at : ∀ r z, 0 < spinorSize z → 0 < spinorSize (point (r,z))

private theorem lorentzSpin_action_pos (g : LorentzSpin) (z : Spinor)
    (hz : 0 < spinorSize z) : 0 < spinorSize (g.val • z) := by
  have hn : g.val • z ≠ 0 := by
    intro h
    have he := congrArg (fun w : Spinor => ((g⁻¹ : LorentzSpin).val) • w) h
    change ((g⁻¹ : LorentzSpin).val) • (g.val • z) = ((g⁻¹ : LorentzSpin).val) • (0 : Spinor) at he
    rw [← mul_smul, ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel,
      Matrix.SpecialLinearGroup.coe_one, one_smul, smul_zero] at he
    simp [he, spinorSize] at hz
  have hh : (g.val • z).1 ≠ 0 ∨ (g.val • z).2 ≠ 0 := by
    by_contra! h
    exact hn (Prod.ext h.1 h.2)
  unfold spinorSize
  rcases hh with h | h
  · exact add_pos_of_pos_of_nonneg (pow_pos (norm_pos_iff.2 h) _) (sq_nonneg _)
  · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (pow_pos (norm_pos_iff.2 h) _)

noncomputable def JetSpinPath.fixed (g : LorentzSpin) : JetSpinPath where
  point p := g.val • p.2
  vel _ := 0
  continuous_at := by
    simp_rw [Matrix.fin_two_smul_prod]
    fun_prop
  continuous_vel := continuous_const
  deriv_fst r z := by simpa using hasDerivAt_const r (g.val • z).1
  deriv_snd r z := by simpa using hasDerivAt_const r (g.val • z).2
  pos_at _ := lorentzSpin_action_pos g

private noncomputable def jetPathX (u v : ℂ) (r : ℝ) (z : Spinor) : ℂ :=
  z.1 + (r : ℂ) * (u * z.2) + (r : ℂ) ^ 2 * (u * v * z.1)

private noncomputable def jetPathY (v : ℂ) (r : ℝ) (z : Spinor) : ℂ :=
  z.2 + (r : ℂ) * (v * z.1)

private noncomputable def jetPathVelocity (a u v : ℂ) (p : ℝ × Spinor) : Spinor :=
  (Complex.exp ((p.1 : ℂ) * a) *
      (a * jetPathX u v p.1 p.2 + u * p.2.2 + 2 * (p.1 : ℂ) * (u * v * p.2.1)),
    Complex.exp (-(p.1 : ℂ) * a) *
      (-a * jetPathY v p.1 p.2 + v * p.2.1))

/-- The exact determinant-one path used to define the mixed derivatives. -/
noncomputable def JetSpinPath.lorentz (a u v : ℂ) : JetSpinPath where
  point p := (lorentzJetPath a u v p.1).val • p.2
  vel := jetPathVelocity a u v
  continuous_at := by
    simp_rw [lorentzJetPath_action]
    fun_prop
  continuous_vel := by unfold jetPathVelocity jetPathX jetPathY; fun_prop
  deriv_fst r z := by
    simp_rw [lorentzJetPath_action]
    have h := (hasDerivAt_id r).ofReal_comp
    have hE := (h.mul_const a).cexp
    have hX := ((h.mul_const (u * z.2)).const_add z.1).add ((h.pow 2).mul_const (u * v * z.1))
    convert hE.mul hX using 1
    simp only [jetPathVelocity, jetPathX, Complex.ofReal_one, one_mul, id_eq, Pi.add_apply, Pi.pow_apply]
    ring
  deriv_snd r z := by
    simp_rw [lorentzJetPath_action]
    have h := (hasDerivAt_id r).ofReal_comp
    have hE := (h.neg.mul_const a).cexp
    have hY := (h.mul_const (v * z.1)).const_add z.2
    convert hE.mul hY using 1
    simp only [jetPathVelocity, jetPathY, Pi.neg_apply, Complex.ofReal_one, id_eq, neg_mul,
      one_mul]
    ring
  pos_at r z := lorentzSpin_action_pos (lorentzJetPath a u v r) z

@[simp] theorem JetSpinPath.lorentz_point_zero (a u v : ℂ) (z : Spinor) :
    (JetSpinPath.lorentz a u v).point (0,z) = z := by
  change (lorentzJetPath a u v 0).val • z = z
  rw [lorentzJetPath_action]
  simp

theorem JetSpinPath.lorentz_vel_zero (a u v : ℂ) (z : Spinor) :
    (JetSpinPath.lorentz a u v).vel (0,z) = (a * z.1 + u * z.2, -a * z.2 + v * z.1) := by
  simp [JetSpinPath.lorentz, jetPathVelocity, jetPathX, jetPathY]

theorem JetSpinPath.spinJet_deriv (P : JetSpinPath) (q ρ : ℝ) (e : SpinJetPowers)
    (r : ℝ) (z : Spinor) (hz : 0 < spinorSize z) :
    HasDerivAt (fun s => spinJet q ρ e (P.point (s,z)))
      (spinJetDiff q ρ e (P.point (r,z)) (P.vel (r,z))) r := by
  simpa only [spinJetDiff, Prod.eta] using
    spinJet_hasDerivAt q ρ e (P.deriv_fst r z) (P.deriv_snd r z) (P.pos_at r z hz)

private theorem jetPath_expression_continuousOn
    (P : JetSpinPath) (q ρ : ℝ) (e : SpinJetPowers) :
    ContinuousOn (fun p => spinJet q ρ e (P.point p))
      (Icc (-1 : ℝ) 1 ×ˢ unitSpinorShell) := by
  intro p hp
  have hz : 0 < spinorSize p.2 := by rw [show spinorSize p.2 = 1 from hp.2]; norm_num
  exact ((spinJet_continuousAt q ρ e _ (P.pos_at p.1 p.2 hz)).comp
    P.continuous_at.continuousAt).continuousWithinAt

private theorem jetPath_differential_continuousOn
    (P : JetSpinPath) (q ρ : ℝ) (e : SpinJetPowers) :
    ContinuousOn (fun p => spinJetDiff q ρ e (P.point p) (P.vel p))
      (Icc (-1 : ℝ) 1 ×ˢ unitSpinorShell) := by
  intro p hp
  have hz : 0 < spinorSize p.2 := by rw [show spinorSize p.2 = 1 from hp.2]; norm_num
  change ContinuousWithinAt ((fun w : Spinor × Spinor => spinJetDiff q ρ e w.1 w.2) ∘
    (fun p : ℝ × Spinor => (P.point p, P.vel p))) _ p
  have h := spinJetDiff_continuousAt q ρ e (P.point p) (P.vel p) (P.pos_at p.1 p.2 hz)
  exact (ContinuousAt.comp (f := fun p : ℝ × Spinor => (P.point p, P.vel p)) h
    ((P.continuous_at.prodMk P.continuous_vel).continuousAt (x := p))).continuousWithinAt

private theorem jetPath_expression_measurable
    (P : JetSpinPath) (q ρ : ℝ) (e : SpinJetPowers) :
    Measurable (fun p : ℝ × Spinor => spinJet q ρ e (P.point p)) := by
  change Measurable (spinJet q ρ e ∘ P.point)
  exact (measurable_spinJet q ρ e).comp P.continuous_at.measurable

private theorem jetPath_differential_measurable
    (P : JetSpinPath) (q ρ : ℝ) (e : SpinJetPowers) :
    Measurable (fun p : ℝ × Spinor => spinJetDiff q ρ e (P.point p) (P.vel p)) := by
  change Measurable ((fun w : Spinor × Spinor => spinJetDiff q ρ e w.1 w.2) ∘
    (fun p : ℝ × Spinor => (P.point p, P.vel p)))
  exact (measurable_spinJetDiff q ρ e).comp (P.continuous_at.prodMk P.continuous_vel).measurable

/-- Product rule under the physical projective pairing, for two
arbitrary homogeneous jets following actual smooth spinor paths. -/
theorem hasDerivAt_projectiveSpinJetPair
    (P T : JetSpinPath) (q s ρ : ℝ) (e b : SpinJetPowers) :
    HasDerivAt (fun r : ℝ => ∫ x : SpinRay,
      star (spinJet q ρ e (P.point (r, spinRayUnitSection x))) *
        spinJet s ρ b (T.point (r, spinRayUnitSection x)) ∂spinRayProb)
      (∫ x : SpinRay,
        star (spinJetDiff q ρ e (P.point (0, spinRayUnitSection x)) (P.vel (0, spinRayUnitSection x))) *
          spinJet s ρ b (T.point (0, spinRayUnitSection x)) +
        star (spinJet q ρ e (P.point (0, spinRayUnitSection x))) *
          spinJetDiff s ρ b (T.point (0, spinRayUnitSection x)) (T.vel (0, spinRayUnitSection x))
        ∂spinRayProb) 0 := by
  let F (r : ℝ) (z : Spinor) := star (spinJet q ρ e (P.point (r,z))) *
    spinJet s ρ b (T.point (r,z))
  let F' (r : ℝ) (z : Spinor) := star (spinJetDiff q ρ e (P.point (r,z)) (P.vel (r,z))) *
      spinJet s ρ b (T.point (r,z)) + star (spinJet q ρ e (P.point (r,z))) *
      spinJetDiff s ρ b (T.point (r,z)) (T.vel (r,z))
  change HasDerivAt (fun r => ∫ x, F r (spinRayUnitSection x) ∂spinRayProb)
    (∫ x, F' 0 (spinRayUnitSection x) ∂spinRayProb) 0
  have hF : Measurable (fun p : ℝ × Spinor => F p.1 p.2) :=
    (Complex.continuous_conj.measurable.comp (jetPath_expression_measurable P q ρ e)).mul
      (jetPath_expression_measurable T s ρ b)
  have hF' : Measurable (fun p : ℝ × Spinor => F' p.1 p.2) :=
    ((Complex.continuous_conj.measurable.comp (jetPath_differential_measurable P q ρ e)).mul
      (jetPath_expression_measurable T s ρ b)).add
    ((Complex.continuous_conj.measurable.comp (jetPath_expression_measurable P q ρ e)).mul
      (jetPath_differential_measurable T s ρ b))
  have hFc : ContinuousOn (fun p : ℝ × Spinor => F p.1 p.2)
      (Icc (-1 : ℝ) 1 ×ˢ unitSpinorShell) :=
    (Complex.continuous_conj.comp_continuousOn (jetPath_expression_continuousOn P q ρ e)).mul
      (jetPath_expression_continuousOn T s ρ b)
  have hF'c : ContinuousOn (fun p : ℝ × Spinor => F' p.1 p.2)
      (Icc (-1 : ℝ) 1 ×ˢ unitSpinorShell) :=
    ((Complex.continuous_conj.comp_continuousOn (jetPath_differential_continuousOn P q ρ e)).mul
      (jetPath_expression_continuousOn T s ρ b)).add
    ((Complex.continuous_conj.comp_continuousOn (jetPath_expression_continuousOn P q ρ e)).mul
      (jetPath_differential_continuousOn T s ρ b))
  have hm (r : ℝ) : Measurable (F r) := by
    change Measurable ((fun p : ℝ × Spinor => F p.1 p.2) ∘ (fun z : Spinor => (r,z)))
    exact hF.comp (measurable_const.prodMk measurable_id)
  have hm' : Measurable (F' 0) := by
    change Measurable ((fun p : ℝ × Spinor => F' p.1 p.2) ∘ (fun z : Spinor => (0,z)))
    exact hF'.comp (measurable_const.prodMk measurable_id)
  have hzero : ContinuousOn (F 0) unitSpinorShell := by
    change ContinuousOn ((fun p : ℝ × Spinor => F p.1 p.2) ∘ (fun z : Spinor => (0,z))) _
    exact hFc.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun _ hz => ⟨by norm_num,hz⟩)
  apply hasDerivAt_projectiveSpinIntegral F F' hm hm' hzero hF'c
  intro z hz r _
  have hz₀ : 0 < spinorSize z := by rw [show spinorSize z = 1 from hz]; norm_num
  have h := P.spinJet_deriv q ρ e r z hz₀
  have hc : HasDerivAt (fun r => star (spinJet q ρ e (P.point (r,z))))
      (star (spinJetDiff q ρ e (P.point (r,z)) (P.vel (r,z)))) r := by
    simpa [Complex.star_def, Function.comp_def] using
      (Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt r h)
  exact hc.mul (T.spinJet_deriv s ρ b r z hz₀)

/-- Infinitesimal skew-symmetry on a pair of jets whose product has
the physical degree −4. Both differentiated terms are integrable on
the normalized projective chart. -/
theorem projectiveSpinJetPair_skew
    (a u v : ℂ) (q s ρ : ℝ) (e b : SpinJetPowers)
    (hweight : ProjectiveWeightFour (fun z => star (spinJet q ρ e z) * spinJet s ρ b z)) :
    let P := JetSpinPath.lorentz a u v
    (∫ x : SpinRay,
      star (spinJetDiff q ρ e (P.point (0, spinRayUnitSection x)) (P.vel (0, spinRayUnitSection x))) *
        spinJet s ρ b (P.point (0, spinRayUnitSection x)) +
      star (spinJet q ρ e (P.point (0, spinRayUnitSection x))) *
        spinJetDiff s ρ b (P.point (0, spinRayUnitSection x)) (P.vel (0, spinRayUnitSection x))
      ∂spinRayProb) = 0 := by
  let P := JetSpinPath.lorentz a u v
  let F (z : Spinor) := star (spinJet q ρ e z) * spinJet s ρ b z
  have hF : Measurable F := (Complex.continuous_conj.measurable.comp
    (measurable_spinJet q ρ e)).mul (measurable_spinJet s ρ b)
  have hc : (fun r : ℝ => ∫ x, F (P.point (r, spinRayUnitSection x)) ∂spinRayProb) =
      fun _ : ℝ => ∫ x, F (spinRayUnitSection x) ∂spinRayProb := by
    funext r
    exact projectiveSpinIntegral_transport (lorentzJetPath a u v r) F hweight hF
  have h := hasDerivAt_projectiveSpinJetPair P P q s ρ e b
  change HasDerivAt (fun r : ℝ => ∫ x, F (P.point (r, spinRayUnitSection x)) ∂spinRayProb) _ 0 at h
  rw [hc] at h
  exact h.unique (hasDerivAt_const _ _)

private theorem spinJetRadial_mul (q ρ X Y : ℝ) (hX : 0 < X) (hY : 0 < Y) :
    spinJetRadial q ρ (X * Y) = spinJetRadial q ρ X * spinJetRadial q ρ Y := by
  unfold spinJetRadial unitPhase
  rw [Real.log_mul hX.ne' hY.ne', mul_add, Real.exp_add, Complex.ofReal_mul,
    mul_add, Complex.ofReal_add, add_mul, Complex.exp_add]
  ring

private theorem spinJetRadial_restore (q ρ S : ℝ) (hS : 0 < S) (d : ℕ) :
    spinJetRadial (q - d) ρ S * (S : ℂ) ^ d = spinJetRadial q ρ S := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [show q - ((d + 1 : ℕ) : ℝ) = (q - d) - 1 by push_cast; ring,
      spinJetRadial_lower _ _ _ hS, pow_succ, mul_comm ((S : ℂ) ^ d) (S : ℂ), ← mul_assoc,
      div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr hS.ne'), ih]

/-- At depth d, the two extra degrees d in the polynomial are exactly
compensated by lowering the radial exponent by d. -/
theorem physicalSpinJet_smul (n d : ℕ) (ρ : ℝ) (e : SpinJetPowers)
    (he : e.a + e.b = n + d) (hf : e.c + e.d = d) (c : ℂ) (z : Spinor)
    (hc : c ≠ 0) (hz : z ≠ 0) :
    spinJet (jetWeight n d) ρ e (c • z) =
      spinHomogeneity n ρ c * spinJet (jetWeight n d) ρ e z := by
  have hc₂ : 0 < ‖c‖ ^ 2 := pow_pos (norm_pos_iff.mpr hc) _
  have hz₂ : 0 < spinorSize z := by
    have h : z.1 ≠ 0 ∨ z.2 ≠ 0 := by
      by_contra! hh
      exact hz (Prod.ext hh.1 hh.2)
    unfold spinorSize
    rcases h with h | h
    · exact add_pos_of_pos_of_nonneg (pow_pos (norm_pos_iff.2 h) _) (sq_nonneg _)
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (pow_pos (norm_pos_iff.2 h) _)
  have hsz : spinorSize (c • z) = ‖c‖ ^ 2 * spinorSize z := by
    change ‖c*z.1‖^2 + ‖c*z.2‖^2 = _
    simp only [norm_mul, mul_pow, spinorSize, mul_add]
  have hm : spinJetMonomial e (c • z) =
      (c ^ (e.a + e.b) * (star c) ^ (e.c + e.d)) * spinJetMonomial e z := by
    change (c*z.1)^e.a * (c*z.2)^e.b * (star (c*z.1))^e.c * (star (c*z.2))^e.d = _
    simp only [spinJetMonomial, StarMul.star_mul, mul_pow, pow_add]
    ring
  have hcc : c * star c = (↑(‖c‖ ^ 2) : ℂ) := by
    rw [Complex.star_def, Complex.mul_conj, Complex.sq_norm]
  unfold spinJet spinHomogeneity
  rw [hsz, hm, he, hf, spinJetRadial_mul _ _ _ _ hc₂ hz₂, pow_add]
  rw [show c ^ n * c ^ d * (star c) ^ d = c ^ n * (c * star c) ^ d by rw [mul_pow, mul_assoc],
    hcc]
  rw [show ∀ A B C D E : ℂ, (A * B) * ((C * D) * E) = (A * D) * C * (B * E) by
    intros; ring]
  rw [jetWeight, spinJetRadial_restore _ _ _ hc₂]

private theorem spinHomogeneity_pair_weight (n : ℕ) (ρ : ℝ) (c : ℂ) (hc : c ≠ 0) :
    star (spinHomogeneity n ρ c) * spinHomogeneity n ρ c = (↑((‖c‖ ^ 4)⁻¹) : ℂ) := by
  have h := lorentzWedgeIntegrand_weight_four n ρ 1 (0,1) (0,1) c (0,1) hc (by simp)
  have hzero : spinJet (jetWeight n 0) ρ ⟨0,n,0,0⟩ ((0,1) : Spinor) = 1 := by
    simp [spinJet, spinJetRadial, unitPhase, spinJetMonomial, spinorSize]
  simpa only [lorentzWedgeIntegrand, Matrix.SpecialLinearGroup.coe_one, one_smul,
    ← spinJet_initial, ← show jetWeight n 0 = -1 - (n : ℝ)/2 by simp [jetWeight],
    physicalSpinJet_smul n 0 ρ ⟨0,n,0,0⟩ (by simp) (by simp) c (0,1) hc (by simp),
    hzero, mul_one, star_one] using h

/-- Any two physical jet labels at the same spin and principal
parameter have the degree required by the projective pairing. -/
theorem physicalSpinJetPair_weight_four (n d f : ℕ) (ρ : ℝ) (e b : SpinJetPowers)
    (he : e.a + e.b = n + d) (he' : e.c + e.d = d)
    (hb : b.a + b.b = n + f) (hb' : b.c + b.d = f) :
    ProjectiveWeightFour (fun z =>
      star (spinJet (jetWeight n d) ρ e z) * spinJet (jetWeight n f) ρ b z) := by
  intro c z hc hz
  change star (spinJet (jetWeight n d) ρ e (c • z)) * spinJet (jetWeight n f) ρ b (c • z) = _
  rw [physicalSpinJet_smul n d ρ e he he' c z hc hz,
    physicalSpinJet_smul n f ρ b hb hb' c z hc hz, StarMul.star_mul]
  rw [show ∀ A B C D : ℂ, A * B * (C * D) = (B * C) * (A * D) by intros; ring,
    spinHomogeneity_pair_weight n ρ c hc]

noncomputable def spinJetGenerator (q ρ : ℝ) (e : SpinJetPowers) (a u v : ℂ)
    (z : Spinor) : ℂ :=
  spinJetDiff q ρ e z (a * z.1 + u * z.2, -a * z.2 + v * z.1)

/-- The verified infinitesimal skew identity for any two physical jet
labels at the same representation parameters. -/
theorem physicalSpinJetPair_skew (n d f : ℕ) (ρ : ℝ) (e b : SpinJetPowers)
    (he : e.a + e.b = n + d) (he' : e.c + e.d = d)
    (hb : b.a + b.b = n + f) (hb' : b.c + b.d = f) (a u v : ℂ) :
    (∫ x : SpinRay,
      star (spinJetGenerator (jetWeight n d) ρ e a u v (spinRayUnitSection x)) *
        spinJet (jetWeight n f) ρ b (spinRayUnitSection x) +
      star (spinJet (jetWeight n d) ρ e (spinRayUnitSection x)) *
        spinJetGenerator (jetWeight n f) ρ b a u v (spinRayUnitSection x)
      ∂spinRayProb) = 0 := by
  have h₀ (z : Spinor) : (JetSpinPath.lorentz a u v).point (0,z) = z := by
    change (lorentzJetPath a u v 0).val • z = z
    rw [lorentzJetPath_action]
    simp
  have hv (z : Spinor) : (JetSpinPath.lorentz a u v).vel (0,z) =
      (a * z.1 + u * z.2, -a * z.2 + v * z.1) := by
    simp [JetSpinPath.lorentz, jetPathVelocity, jetPathX, jetPathY]
  simpa only [h₀, hv, spinJetGenerator] using
    projectiveSpinJetPair_skew a u v (jetWeight n d) (jetWeight n f) ρ e b
      (physicalSpinJetPair_weight_four n d f ρ e b he he' hb hb')

end SpinSummability.GrowingCut
