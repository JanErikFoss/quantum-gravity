import GrowingCutMagneticConcentration

/-! Conditional geometric bound for the retained three-ray set.
A thin interval for the magnitude of the two smaller vectors
multiplies the cap from closure of the largest vector. -/
namespace SpinSummability.GrowingCut
open MeasureTheory Set
open scoped ENNReal RealInnerProductSpace

theorem spinorBloch_phase (u : Spinor) (z : ℂ) (hz : ‖z‖ = 1) :
    spinorBloch (z • u) = spinorBloch u := by
  have hn : Complex.normSq z = 1 := by rw [← Complex.sq_norm, hz, one_pow]
  have hp : z * (starRingEnd ℂ) z = 1 := by
    rw [Complex.mul_conj, hn, Complex.ofReal_one]
  have he : (z*u.1) * (starRingEnd ℂ) (z*u.2) = u.1 * (starRingEnd ℂ) u.2 := by
    rw [map_mul]
    calc
      _ = (z * (starRingEnd ℂ) z) * (u.1 * (starRingEnd ℂ) u.2) := by ring
      _ = _ := by rw [hp, one_mul]
  ext i
  fin_cases i
  · change 2 * ((z*u.1) * (starRingEnd ℂ) (z*u.2)).re = _
    rw [he]
    rfl
  · change 2 * ((z*u.1) * (starRingEnd ℂ) (z*u.2)).im = _
    rw [he]
    rfl
  · change Complex.normSq (z*u.1) - Complex.normSq (z*u.2) = _
    rw [map_mul, map_mul, hn, one_mul, one_mul]
    rfl

theorem rayBloch_spinorRay (z : Spinor) (hz : spinorSize z = 1) :
    rayBloch (spinorRay z) = spinorBloch z := by
  obtain ⟨c,hc,he⟩ := scaled_of_unit_same_ray
    (spinRayUnitSection_size (spinorRay z)) hz (spinRayUnitSection_ray (spinorRay z))
  unfold rayBloch
  rw [← he, spinorBloch_phase z c hc]

theorem rayBloch_surjective_unit (v : BlochSpace) (hv : ‖v‖ = 1) :
    ∃ u : SpinRay, rayBloch u = v := by
  obtain ⟨z,hz,he⟩ := spinorBloch_surjective_unit v hv
  exact ⟨spinorRay z, (rayBloch_spinorRay z hz).trans he⟩

theorem rayPair_norm_sq (b c : ℝ) (u v : SpinRay) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    ‖b • rayBloch u + c • rayBloch v‖^2 = (b-c)^2 + 4*b*c * rayOverlap u v := by
  rw [norm_add_sq_real, norm_smul, norm_smul, rayBloch_norm, rayBloch_norm,
    mul_one, mul_one, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hb, abs_of_nonneg hc,
    real_inner_smul_left, real_inner_smul_right, rayBloch_inner]
  ring

noncomputable def pairDeficit (b c : ℝ) (p : SpinRay × SpinRay) : ℝ :=
  b+c-‖b • rayBloch p.1 + c • rayBloch p.2‖

theorem pairDeficit_measurable (b c : ℝ) : Measurable (pairDeficit b c) :=
  Measurable.const_sub (((rayBloch_measurable.comp measurable_fst).const_smul b).add
    ((rayBloch_measurable.comp measurable_snd).const_smul c)).norm _

theorem pairDeficit_interval_le {b c : ℝ} (hc : 0 < c) (hcb : c ≤ b) (l h : ℝ) :
    (spinRayProb.prod spinRayProb) {p | pairDeficit b c p ∈ Icc l h} ≤
      ENNReal.ofReal ((h-l)/c) := by
  let S : Set (SpinRay × SpinRay) := {p | pairDeficit b c p ∈ Icc l h}
  let L := max 0 (b+c-h)
  let H := min (b+c) (b+c-l)
  have hb := hc.trans_le hcb
  have hL : 0 ≤ L := le_max_left _ _
  have hH : H ≤ b+c := min_le_left _ _
  have htest (u v : SpinRay) (hp : (u,v) ∈ S) :
      ‖b • rayBloch u + c • rayBloch v‖ ∈ Icc L H := by
    have hs : ‖b • rayBloch u + c • rayBloch v‖ ≤ b+c := by
      refine (norm_add_le _ _).trans_eq ?_
      simp only [norm_smul, rayBloch_norm, mul_one, Real.norm_eq_abs,
        abs_of_pos hb, abs_of_pos hc]
    change l ≤ b+c-‖b • rayBloch u + c • rayBloch v‖ ∧
      b+c-‖b • rayBloch u + c • rayBloch v‖ ≤ h at hp
    exact ⟨max_le (norm_nonneg _) (by linarith [hp.2]), le_min hs (by linarith [hp.1])⟩
  by_cases hLH : L ≤ H
  · let F (r : ℝ) := (r^2-(b-c)^2)/(4*b*c)
    have hpos : 0 < 4*b*c := by positivity
    have hsub (u : SpinRay) : (fun v => (u,v)) ⁻¹' S ⊆ {v | rayOverlap u v ∈ Icc (F L) (F H)} := by
      intro v hv
      obtain ⟨hd₁,hd₂⟩ := htest u v hv
      have h₁ := pow_le_pow_left₀ hL hd₁ 2
      have h₂ := pow_le_pow_left₀ (norm_nonneg _) hd₂ 2
      rw [rayPair_norm_sq b c u v hb.le hc.le] at h₁ h₂
      exact ⟨(div_le_iff₀ hpos).2 (by linarith), (le_div_iff₀ hpos).2 (by linarith)⟩
    have hwidth : F H - F L ≤ (h-l)/c := by
      have hu : H ≤ b+c-l := min_le_right _ _
      have hl : b+c-h ≤ L := le_max_right _ _
      have hdiff : H-L ≤ h-l := by linarith
      have hsum : H+L ≤ 4*b := by linarith
      have heq : F H - F L = ((H-L)*(H+L))/(4*b*c) := by
        dsimp [F]
        ring
      rw [heq, le_div_iff₀ hc]
      have heq' : ((H-L)*(H+L))/(4*b*c)*c = ((H-L)*(H+L))/(4*b) := by
        field_simp
      rw [heq', div_le_iff₀ (by positivity : 0 < 4*b)]
      exact mul_le_mul hdiff hsum (by linarith) (by linarith)
    change (spinRayProb.prod spinRayProb) S ≤ _
    have hS : MeasurableSet S := pairDeficit_measurable b c measurableSet_Icc
    rw [Measure.prod_apply hS]
    refine (lintegral_mono fun u => (measure_mono (hsub u)).trans
      ((rayOverlap_interval_le u (F L) (F H)).trans (ENNReal.ofReal_le_ofReal hwidth))).trans_eq ?_
    rw [lintegral_const, measure_univ, mul_one]
  · have he : S = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      rintro ⟨u,v⟩ hp
      exact hLH ((htest u v hp).1.trans (htest u v hp).2)
    change (spinRayProb.prod spinRayProb) S ≤ _
    rw [he, measure_empty]
    exact zero_le _

/-- Conditional cap around the antipode of a nonzero combined vector. -/
theorem rayClosure_conditional_cap {a τ : ℝ} (ha : 0 < a)
    (v : BlochSpace) (hr : a/2 ≤ ‖v‖) :
    spinRayProb {u | ‖a • rayBloch u + v‖ ≤ τ} ≤ ENNReal.ofReal (τ^2/(2*a^2)) := by
  let r := ‖v‖
  have hpos : 0 < r := by linarith
  let x : BlochSpace := r⁻¹ • v
  have hx : ‖x‖ = 1 := by
    rw [show ‖x‖ = ‖r⁻¹‖ * r from norm_smul _ _, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hpos.ne']
  obtain ⟨s, hs⟩ := rayBloch_surjective_unit x hx
  have he : r • rayBloch s = v := by rw [hs]; simp [x, smul_smul, hpos.ne']
  refine (measure_mono (t := {u | rayOverlap s u ≤ τ^2/(2*a^2)}) ?_).trans
    (rayOverlap_cap_le s _)
  intro u hu
  change ‖a • rayBloch u + v‖ ≤ τ at hu
  have hh := pow_le_pow_left₀ (norm_nonneg _) hu 2
  rw [← he, rayPair_norm_sq a r u s ha.le hpos.le] at hh
  have hsym : rayOverlap u s = rayOverlap s u := by
    have hh := rayBloch_inner u s
    rw [real_inner_comm, rayBloch_inner] at hh
    linarith
  change rayOverlap s u ≤ _
  rw [← hsym]
  have ho : 0 ≤ rayOverlap u s := Complex.normSq_nonneg _
  have hd : 2*a^2 ≤ 4*a*r := by nlinarith
  apply (le_div_iff₀ (by positivity : 0 < 2*a^2)).2
  have hfinal : (4*a*r) * rayOverlap u s ≤ τ^2 := by linarith [sq_nonneg (a-r)]
  rw [mul_comm (rayOverlap u s)]
  exact (mul_le_mul_of_nonneg_right hd ho).trans hfinal

/-- Retained rays satisfying both the closure ball and the thin
two-light-spin deficit band. -/
def rayClosureBand (a b c τ l h : ℝ) : Set ThreeCoherentRays :=
  rayClosureWindow a b c τ ∩ Prod.snd ⁻¹' {p | pairDeficit b c p ∈ Icc l h}

theorem rayClosureBand_measurable (a b c τ l h : ℝ) :
    MeasurableSet (rayClosureBand a b c τ l h) :=
  (rayClosureWindow_measurable a b c τ).inter
    ((pairDeficit_measurable b c measurableSet_Icc).preimage measurable_snd)

/-- Geometric part of the refined retained volume. The interval
width is supplied separately by magnetic concentration. -/
theorem threeCoherentRayMeasure_closureBand_le {a b c τ : ℝ}
    (ha : 0 < a) (hc : 0 < c) (hcb : c ≤ b) (hτ : τ ≤ a/2) (l h : ℝ) :
    threeCoherentRayMeasure (rayClosureBand a b c τ l h) ≤
      ENNReal.ofReal (τ^2/(2*a^2)) * ENNReal.ofReal ((h-l)/c) := by
  let μ := spinRayProb.prod spinRayProb
  let S : Set (SpinRay × SpinRay) := {p | pairDeficit b c p ∈ Icc l h}
  let C := ENNReal.ofReal (τ^2/(2*a^2))
  let W := rayClosureBand a b c τ l h
  have hS : MeasurableSet S := pairDeficit_measurable b c measurableSet_Icc
  have hW : MeasurableSet W := rayClosureBand_measurable a b c τ l h
  change (spinRayProb.prod μ) W ≤ _
  rw [Measure.prod_apply_symm hW]
  have hslice (p : SpinRay × SpinRay) :
      spinRayProb ((fun u => (u,p)) ⁻¹' W) ≤ S.indicator (fun _ => C) p := by
    let v := b • rayBloch p.1 + c • rayBloch p.2
    let P := (fun u => (u,p)) ⁻¹' W
    have hs (u : SpinRay) (hu : u ∈ P) : ‖a • rayBloch u + v‖ ≤ τ := by
      have hh := (show (u,p) ∈ W from hu).1
      change ‖(a • rayBloch u + b • rayBloch p.1) + c • rayBloch p.2‖ ≤ τ at hh
      rw [add_assoc] at hh
      exact hh
    by_cases hp : p ∈ S
    · rw [Set.indicator_of_mem hp]
      by_cases hr : a/2 ≤ ‖v‖
      · exact (measure_mono hs).trans (rayClosure_conditional_cap ha v hr)
      · have he : P = ∅ := by
          apply Set.eq_empty_of_forall_notMem
          intro u hu
          have hn : ‖(a • rayBloch u + v) - v‖ = a := by
            rw [add_sub_cancel_right, norm_smul, rayBloch_norm, mul_one,
              Real.norm_eq_abs, abs_of_pos ha]
          have ht := norm_sub_le (a • rayBloch u + v) v
          rw [hn] at ht
          have hh := hs u hu
          exact hr (by linarith)
        change spinRayProb P ≤ _
        simp [he]
    · rw [Set.indicator_of_notMem hp]
      have he : P = ∅ := Set.eq_empty_of_forall_notMem fun u hu =>
        hp (show (u,p) ∈ W from hu).2
      change spinRayProb P ≤ _
      simp [he]
  refine (lintegral_mono hslice).trans ?_
  rw [lintegral_indicator hS, setLIntegral_const]
  exact mul_le_mul_right
    (pairDeficit_interval_le hc hcb l h) C

/-- The volume expressed in the spin weights used by the cut sum.
The two localization hypotheses are Ξ² ≤ a L and width ≤ L√(1+c). -/
theorem threeCoherentRayMeasure_closureBand_spin_le {a b c τ l h L : ℝ}
    (ha : 1 ≤ a) (hc : 1 ≤ c) (hcb : c ≤ b) (hτ : τ ≤ a/2)
    (hL : 0 ≤ L) (hsq : τ^2 ≤ a*L) (hw : h-l ≤ L*Real.sqrt (1+c)) :
    threeCoherentRayMeasure (rayClosureBand a b c τ l h) ≤
      ENNReal.ofReal (2*L^2 / ((1+a)*Real.sqrt (1+c))) := by
  have hap : 0 < a := by linarith
  have hcp : 0 < c := by linarith
  let R := Real.sqrt (1+c)
  have hr : 0 < R := by dsimp [R]; positivity
  have hrr : R^2 = 1+c := Real.sq_sqrt (by linarith)
  have hf : τ^2/(2*a^2) ≤ L/(2*a) := by
    apply (div_le_iff₀ (by positivity : 0 < 2*a^2)).2
    calc
      _ ≤ a*L := hsq
      _ = _ := by field_simp
  have hg : (h-l)/c ≤ 2*L/R := by
    apply (div_le_iff₀ hcp).2
    calc
      _ ≤ L*R := hw
      _ ≤ (2*L/R)*c := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hr]
        nlinarith [mul_nonneg hL (sub_nonneg.mpr hc)]
  refine (threeCoherentRayMeasure_closureBand_le hap hcp hcb hτ l h).trans ?_
  calc
    _ ≤ ENNReal.ofReal (L/(2*a)) * ENNReal.ofReal (2*L/R) :=
      mul_le_mul' (ENNReal.ofReal_le_ofReal hf) (ENNReal.ofReal_le_ofReal hg)
    _ = ENNReal.ofReal (L^2/(a*R)) := by
      rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ L/(2*a))]
      congr 1
      field_simp
    _ ≤ _ := by
      apply ENNReal.ofReal_le_ofReal
      rw [div_le_div_iff₀ (by positivity : 0 < a*R) (by positivity : 0 < (1+a)*R)]
      have hh : (1+a)*R ≤ 2*(a*R) := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_left hh (sq_nonneg L)]

end SpinSummability.GrowingCut
