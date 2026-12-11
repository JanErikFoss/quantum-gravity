import GrowingCutShortPath
import GrowingCutShortDisplacement
import GrowingCutDaughterSplit

/-! The complete gauge-fixed daughter on the short square path.
The three path edges give spin decay, the four gauge edges give
radial decay, and the other three wedges are bounded by one. -/
namespace SpinSummability.GrowingCut
open MeasureTheory Set
open scoped ENNReal

def squareShortSlot : Fin 3 → DaughterSlot := ![(1,2), (2,3), (3,4)]

def squareShortPathSector (R : ℝ) : Set (Fin 4 → LorentzSpin) :=
  {x | relativeRapidity (x 0) (x 1) ≤ R ∧ relativeRapidity (x 1) (x 2) ≤ R ∧
    relativeRapidity (x 2) (x 3) ≤ R}

theorem daughterRelativeRapidity_measurable {m : ℕ} (i j : Fin m) :
    Measurable (fun x : Fin m → LorentzSpin => relativeRapidity (x i) (x j)) := by
  have hi : Measurable (fun x : Fin m → LorentzSpin => x i) := measurable_pi_apply i
  have hj : Measurable (fun x : Fin m → LorentzSpin => x j) := measurable_pi_apply j
  have hg : Measurable (fun x : Fin m → LorentzSpin => (x i)⁻¹ * x j) := hi.inv.mul hj
  exact lorentzRapidity_measurable.comp hg

theorem daughterRelativeRapidity_le_measurable {m : ℕ} (i j : Fin m) (R : ℝ) :
    MeasurableSet {x : Fin m → LorentzSpin | relativeRapidity (x i) (x j) ≤ R} :=
  (daughterRelativeRapidity_measurable i j) (measurableSet_Iic (a := R))

theorem squareShortPathSector_measurable (R : ℝ) :
    MeasurableSet (squareShortPathSector R) :=
  (daughterRelativeRapidity_le_measurable 0 1 R).inter
    ((daughterRelativeRapidity_le_measurable 1 2 R).inter
      (daughterRelativeRapidity_le_measurable 2 3 R))

theorem daughterSlots_explicit : daughterSlots =
    {(0,1), (0,2), (0,3), (0,4), (1,2), (1,3), (1,4), (2,3), (2,4), (3,4)} := by decide

noncomputable def squareShortRadial (a R : ℝ) (g : LorentzSpin) : ℝ :=
  (physicalWedgeRadialConstant a ^ 4 * Real.exp (a * (R + Real.log 4)) ^ 6) *
    Real.exp (-(4 * a) * lorentzRapidity g)

theorem squareShortRadial_nonneg (a R : ℝ) (g : LorentzSpin) : 0 ≤ squareShortRadial a R g := by
  unfold squareShortRadial
  positivity

theorem squareShortRadial_measurable (a R : ℝ) : Measurable (squareShortRadial a R) :=
  (Real.continuous_exp.measurable.comp (lorentzRapidity_measurable.const_mul _)).const_mul _

theorem squareShortRadial_lintegral_lt_top {a : ℝ} (ha : 1/2 < a) (R : ℝ) :
    (∫⁻ g, ENNReal.ofReal (squareShortRadial a R g) ∂lorentzChartHaar) < ⊤ := by
  have h := (lorentzAnyHaar_origin_integrable lorentzChartHaar (4 * a) (by linarith)).const_mul
    (physicalWedgeRadialConstant a ^ 4 * Real.exp (a * (R + Real.log 4)) ^ 6)
  change Integrable (squareShortRadial a R) lorentzChartHaar at h
  simpa only [HasFiniteIntegral, ← ofReal_norm, Real.norm_of_nonneg (squareShortRadial_nonneg a R _)]
    using h.hasFiniteIntegral

noncomputable def squareShortFactor (data : DaughterData) (γ R : ℝ) (i : Fin 3) :
    LorentzSpin → ℝ≥0∞ :=
  let e := squareShortSlot i
  physicalShortEdge γ R (data.doubledSpin e) (data.outgoing e) (data.incoming e)

theorem squareShortFactor_measurable (data : DaughterData) (γ R : ℝ) (i : Fin 3) :
    Measurable (squareShortFactor data γ R i) := physicalShortEdge_measurable _ _ _ _ _

private theorem path_factor_explicit (data : DaughterData) (γ R : ℝ) (x : Fin 4 → LorentzSpin) :
    relativePathProduct 3 (squareShortFactor data γ R) (x 0) (fun i => x i.succ) =
      squareShortFactor data γ R 0 ((x 0)⁻¹ * x 1) *
        (squareShortFactor data γ R 1 ((x 1)⁻¹ * x 2) *
          squareShortFactor data γ R 2 ((x 2)⁻¹ * x 3)) := by
  simp only [relativePathProduct, mul_one]
  rfl

set_option maxHeartbeats 600000 in
theorem coherentDaughter_shortSquare_pointwise (data : DaughterData) (γ R : ℝ)
    (hγ : ∀ i : Fin 3, data.phaseLabel (squareShortSlot i) =
      γ * (data.doubledSpin (squareShortSlot i) : ℝ) / 2)
    {a : ℝ} (ha : 0 ≤ a) (ha' : a < 1) (x : Fin 4 → LorentzSpin)
    (hx : x ∈ squareShortPathSector R) :
    ENNReal.ofReal ‖coherentDaughterIntegrand data x‖ ≤
      ENNReal.ofReal (squareShortRadial a R (x 0)) *
        relativePathProduct 3 (squareShortFactor data γ R) (x 0) (fun i => x i.succ) := by
  let W (e : DaughterSlot) :=
    ‖coherentLorentzWedge (data.doubledSpin e) (data.phaseLabel e)
      ((daughterPosition x e.1)⁻¹ * daughterPosition x e.2) (data.outgoing e) (data.incoming e)‖
  let P := W (1,2) * (W (2,3) * W (3,4))
  let G := W (0,1) * (W (0,2) * (W (0,3) * W (0,4)))
  let Q := W (1,3) * (W (1,4) * W (2,4))
  have hW (e : DaughterSlot) : 0 ≤ W e := norm_nonneg _
  have h1 (e : DaughterSlot) : W e ≤ 1 :=
    coherentLorentzWedge_norm_le_one _ _ _ _ _ (data.outgoing_unit e) (data.incoming_unit e)
  have hQ : Q ≤ 1 := by
    calc
      Q ≤ 1 * (1 * 1) :=
        mul_le_mul (h1 _) (mul_le_mul (h1 _) (h1 _) (hW _) zero_le_one)
          (mul_nonneg (hW _) (hW _)) zero_le_one
      _ = 1 := by simp
  have hPG : 0 ≤ P * G := by dsimp [P, G]; positivity
  have hnorm : ‖coherentDaughterIntegrand data x‖ = P * G * Q := by
    unfold coherentDaughterIntegrand
    rw [norm_prod]
    change (∏ e ∈ daughterSlots, W e) = _
    rw [daughterSlots_explicit]
    dsimp only [P, G, Q]
    simp (config := {decide := true}) only [Finset.prod_insert, Finset.prod_singleton,
      Finset.mem_insert, Finset.mem_singleton, not_false_eq_true]
    ring
  have hraw (i : Fin 4) : W (0, i.succ) ≤
      physicalWedgeRadialConstant a * Real.exp (-a * lorentzRapidity (x i)) := by
    simpa only [W, daughterPosition, Fin.cases_zero, Fin.cases_succ, inv_one, one_mul] using
      coherentLorentzWedge_radial_le (data.doubledSpin (0, i.succ)) (data.phaseLabel (0, i.succ))
        (x i) (data.outgoing (0, i.succ)) (data.incoming (0, i.succ))
        (data.outgoing_unit _) (data.incoming_unit _) ha ha'
  have hG : G ≤ squareShortRadial a R (x 0) := by
    calc
      G = ∏ i : Fin 4, W (0, i.succ) := by
        simp [Fin.prod_univ_succ, G]
      _ ≤ ∏ i : Fin 4, physicalWedgeRadialConstant a * Real.exp (-a * lorentzRapidity (x i)) :=
        Finset.prod_le_prod (fun i _ => hW _) fun i _ => hraw i
      _ = physicalWedgeRadialConstant a ^ 4 * ∏ i : Fin 4, Real.exp (-a * lorentzRapidity (x i)) := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      _ ≤ squareShortRadial a R (x 0) := by
        have h := mul_le_mul_of_nonneg_left (squareGaugeRadial_le_of_short_path x ha hx.1 hx.2.1 hx.2.2)
          (show 0 ≤ physicalWedgeRadialConstant a ^ 4 by positivity)
        simpa only [squareShortRadial, mul_assoc] using h
  have hphase0 : data.phaseLabel (1,2) = γ * (data.doubledSpin (1,2) : ℝ) / 2 := hγ 0
  have hphase1 : data.phaseLabel (2,3) = γ * (data.doubledSpin (2,3) : ℝ) / 2 := hγ 1
  have hphase2 : data.phaseLabel (3,4) = γ * (data.doubledSpin (3,4) : ℝ) / 2 := hγ 2
  have hs0 : (x 0)⁻¹ * x 1 ∈ shortRapidityBall R := hx.1
  have hs1 : (x 1)⁻¹ * x 2 ∈ shortRapidityBall R := hx.2.1
  have hs2 : (x 2)⁻¹ * x 3 ∈ shortRapidityBall R := hx.2.2
  have hp : relativePathProduct 3 (squareShortFactor data γ R) (x 0) (fun i => x i.succ) =
      ENNReal.ofReal P := by
    rw [path_factor_explicit]
    have h0 : squareShortSlot 0 = (1,2) := rfl
    have h1' : squareShortSlot 1 = (2,3) := rfl
    have h2 : squareShortSlot 2 = (3,4) := rfl
    simp only [squareShortFactor, h0, h1', h2, physicalShortEdge,
      indicator_of_mem hs0, indicator_of_mem hs1, indicator_of_mem hs2]
    rw [← hphase0, ← hphase1, ← hphase2]
    rw [show ENNReal.ofReal P = ENNReal.ofReal (W (1,2)) *
      (ENNReal.ofReal (W (2,3)) * ENNReal.ofReal (W (3,4))) by
      dsimp only [P]
      rw [ENNReal.ofReal_mul (hW (1,2)), ENNReal.ofReal_mul (hW (2,3))]]
    rfl
  rw [hp, hnorm, ← ENNReal.ofReal_mul (squareShortRadial_nonneg a R (x 0))]
  apply ENNReal.ofReal_le_ofReal
  calc
    P * G * Q ≤ P * G := mul_le_of_le_one_right hPG hQ
    _ = G * P := mul_comm _ _
    _ ≤ squareShortRadial a R (x 0) * P :=
      mul_le_mul_of_nonneg_right hG (mul_nonneg (hW _) (mul_nonneg (hW _) (hW _)))

/-- Complete daughter bound on the all-short square (in fact on
the larger sector where only its three selected path edges are
short). All four Lorentz Haar integrations are present. -/
theorem coherentDaughter_shortSquare_lintegral (γ R η a : ℝ)
    (hη : 0 < η) (ha : 1/2 < a) (ha' : a < 1) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ data : DaughterData,
      (∀ i : Fin 3, 0 < data.doubledSpin (squareShortSlot i)) →
      (∀ i : Fin 3, data.phaseLabel (squareShortSlot i) =
        γ * (data.doubledSpin (squareShortSlot i) : ℝ) / 2) →
      (∫⁻ x in squareShortPathSector R, ENNReal.ofReal ‖coherentDaughterIntegrand data x‖
        ∂daughterGroupVolume) ≤
        C * ∏ i : Fin 3, ENNReal.ofReal
          (((data.doubledSpin (squareShortSlot i) : ℝ) + 2) ^ (-2 + 4 * η)) := by
  obtain ⟨B, hB, hshort⟩ := coherentLorentzWedge_short_relative_lintegral γ R η hη
  let w (g : LorentzSpin) := ENNReal.ofReal (squareShortRadial a R g)
  let M := ∫⁻ g, w g ∂lorentzChartHaar
  have hM : M < ⊤ := squareShortRadial_lintegral_lt_top ha R
  have hw : Measurable w := ENNReal.measurable_ofReal.comp (squareShortRadial_measurable a R)
  refine ⟨M * B ^ 3, ENNReal.mul_lt_top hM (ENNReal.pow_lt_top hB), ?_⟩
  intro data hn hphase
  let f := squareShortFactor data γ R
  have hf : ∀ i, Measurable (f i) := squareShortFactor_measurable data γ R
  have hdom : ∀ᵐ x ∂daughterGroupVolume.restrict (squareShortPathSector R),
      ENNReal.ofReal ‖coherentDaughterIntegrand data x‖ ≤
        w (x 0) * relativePathProduct 3 f (x 0) (fun i => x i.succ) := by
    filter_upwards [ae_restrict_mem (μ := daughterGroupVolume) (squareShortPathSector_measurable R)]
      with x hx
    exact coherentDaughter_shortSquare_pointwise data γ R hphase (by linarith) ha' x hx
  have hfactor (i : Fin 3) : (∫⁻ g, f i g ∂lorentzChartHaar) ≤
      B * ENNReal.ofReal (((data.doubledSpin (squareShortSlot i) : ℝ) + 2) ^ (-2 + 4 * η)) := by
    let e := squareShortSlot i
    dsimp only [f, squareShortFactor, physicalShortEdge]
    rw [lintegral_indicator (shortRapidityBall_measurable R)]
    simpa [shortRapidityBall] using
      hshort (data.doubledSpin e) (hn i) 1 (data.outgoing e) (data.incoming e)
        (data.outgoing_unit e) (data.incoming_unit e)
  refine (lintegral_mono_ae hdom).trans ((lintegral_mono' Measure.restrict_le_self le_rfl).trans ?_)
  change (∫⁻ x, w (x 0) * relativePathProduct 3 f (x 0) (fun i => x i.succ)
    ∂Measure.pi (fun _ : Fin 4 => lorentzChartHaar)) ≤ _
  rw [relativePathProduct_withRoot_lintegral lorentzChartHaar 3 f hf w hw]
  change M * (∏ i, ∫⁻ g, f i g ∂lorentzChartHaar) ≤ _
  have hpow : (∏ _i : Fin 3, B) = B ^ 3 := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [mul_assoc, ← hpow, ← Finset.prod_mul_distrib]
  exact mul_le_mul_right (Finset.prod_le_prod' fun i _ => hfactor i) _

/-- At the marking threshold, if every selected positive doubled
spin plus two is at least K, the complete sector gains K⁻⁵. This
uses η = 1/12, giving -5/3 on each of the three selected edges. -/
theorem coherentDaughter_shortSquare_shell (γ : ℝ) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ (K : ℝ), 0 < K → ∀ data : DaughterData,
      (∀ i : Fin 3, 0 < data.doubledSpin (squareShortSlot i)) →
      (∀ i : Fin 3, K ≤ (data.doubledSpin (squareShortSlot i) : ℝ) + 2) →
      (∀ i : Fin 3, data.phaseLabel (squareShortSlot i) =
        γ * (data.doubledSpin (squareShortSlot i) : ℝ) / 2) →
      (∫⁻ x in squareShortPathSector (Real.log 24),
        ENNReal.ofReal ‖coherentDaughterIntegrand data x‖ ∂daughterGroupVolume) ≤
        C * ENNReal.ofReal (K ^ (-5 : ℝ)) := by
  obtain ⟨C, hC, h⟩ := coherentDaughter_shortSquare_lintegral γ (Real.log 24) (1/12) (3/4)
    (by norm_num) (by norm_num) (by norm_num)
  refine ⟨C, hC, ?_⟩
  intro K hK data hn hk hp
  refine (h data hn hp).trans (mul_le_mul_right ?_ C)
  have he : (-2 + 4 * (1/12) : ℝ) = -5/3 := by norm_num
  rw [he]
  calc
    _ ≤ ∏ _i : Fin 3, ENNReal.ofReal (K ^ (-5/3 : ℝ)) :=
      Finset.prod_le_prod' fun i _ =>
        ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_nonpos hK (hk i) (by norm_num))
    _ = _ := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← ENNReal.ofReal_pow (Real.rpow_nonneg hK.le _),
        ← Real.rpow_natCast, ← Real.rpow_mul hK.le]
      congr 2
      norm_num

end SpinSummability.GrowingCut
