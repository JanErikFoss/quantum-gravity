import GrowingCutShortSquare

/-! Complete gauge-fixed daughter in the all-short triangle.
Two short links leave three radial links to the fixed gauge node
and three to the integrated spectator. These give a two-link
radial chain of rate 3a without cutting off either surviving boost. -/
namespace SpinSummability.GrowingCut
open MeasureTheory Set
open scoped ENNReal

def triangleShortSlot : Fin 2 → DaughterSlot := ![(1,2), (2,3)]

def triangleShortPathSector (R : ℝ) : Set (Fin 4 → LorentzSpin) :=
  {x | relativeRapidity (x 0) (x 1) ≤ R ∧ relativeRapidity (x 1) (x 2) ≤ R}

theorem triangleShortPathSector_measurable (R : ℝ) :
    MeasurableSet (triangleShortPathSector R) :=
  (daughterRelativeRapidity_le_measurable 0 1 R).inter
    (daughterRelativeRapidity_le_measurable 1 2 R)

noncomputable def triangleRadialLink (a : ℝ) (g : LorentzSpin) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-(3 * a) * lorentzRapidity g))

theorem triangleRadialLink_measurable (a : ℝ) : Measurable (triangleRadialLink a) :=
  ENNReal.measurable_ofReal.comp
    (Real.continuous_exp.measurable.comp (lorentzRapidity_measurable.const_mul _))

theorem triangleRadialLink_lintegral_lt_top {a : ℝ} (ha : 2/3 < a) :
    (∫⁻ g, triangleRadialLink a g ∂lorentzChartHaar) < ⊤ := by
  have h := lorentzAnyHaar_origin_integrable lorentzChartHaar (3 * a) (by linarith)
  simpa only [triangleRadialLink, HasFiniteIntegral, ← ofReal_norm,
    Real.norm_of_nonneg (Real.exp_pos _).le] using h.hasFiniteIntegral

noncomputable def triangleShortRadialConstant (a R : ℝ) : ℝ :=
  physicalWedgeRadialConstant a ^ 6 * Real.exp (a * (R + Real.log 4)) ^ 6

private theorem three_radial_links_le (x : Fin 4 → LorentzSpin) (k : LorentzSpin)
    {a R : ℝ} (ha : 0 ≤ a) (hx : x ∈ triangleShortPathSector R) :
    (∏ i : Fin 3, Real.exp (-a * relativeRapidity (x i.castSucc) k)) ≤
      Real.exp (a * (R + Real.log 4)) ^ 3 * Real.exp (-(3 * a) * relativeRapidity (x 0) k) := by
  let b := Real.exp (a * (R + Real.log 4))
  let w (i : Fin 4) := Real.exp (-a * relativeRapidity (x i) k)
  have hb : 0 ≤ b := (Real.exp_pos _).le
  have h1 : w 1 ≤ b * w 0 := radialLink_le_of_short_displacement (x 0) (x 1) k ha hx.1
  have h2 : w 2 ≤ b * (b * w 0) :=
    (radialLink_le_of_short_displacement (x 1) (x 2) k ha hx.2).trans
      (mul_le_mul_of_nonneg_left h1 hb)
  have hw3 : w 0 ^ 3 = Real.exp (-(3 * a) * relativeRapidity (x 0) k) := by
    dsimp only [w]
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  change (∏ i : Fin 3, w i.castSucc) ≤ b ^ 3 * _
  calc
    _ = w 0 * (w 1 * w 2) := by simp [Fin.prod_univ_succ]
    _ ≤ w 0 * ((b * w 0) * (b * (b * w 0))) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul h1 h2 (Real.exp_pos _).le (mul_nonneg hb (Real.exp_pos _).le))
        (Real.exp_pos _).le
    _ = _ := by rw [← hw3]; ring

noncomputable def triangleShortFactor (data : DaughterData) (γ R : ℝ) (i : Fin 2) :
    LorentzSpin → ℝ≥0∞ :=
  let e := triangleShortSlot i
  physicalShortEdge γ R (data.doubledSpin e) (data.outgoing e) (data.incoming e)

theorem triangleShortFactor_measurable (data : DaughterData) (γ R : ℝ) (i : Fin 2) :
    Measurable (triangleShortFactor data γ R i) := physicalShortEdge_measurable _ _ _ _ _

private theorem triangle_path_factor_explicit (data : DaughterData) (γ R : ℝ) (x : Fin 4 → LorentzSpin) :
    relativePathProduct 2 (triangleShortFactor data γ R) (x 0) (fun i : Fin 2 => x i.succ.castSucc) =
      triangleShortFactor data γ R 0 ((x 0)⁻¹ * x 1) *
        triangleShortFactor data γ R 1 ((x 1)⁻¹ * x 2) := by
  simp only [relativePathProduct, mul_one]
  rfl

set_option maxHeartbeats 600000 in
/-- The radial chain, together with the two short-link factors,
majorizes the actual ten-wedge integrand. -/
theorem coherentDaughter_shortTriangle_pointwise (data : DaughterData) (γ R : ℝ)
    (hγ : ∀ i : Fin 2, data.phaseLabel (triangleShortSlot i) =
      γ * (data.doubledSpin (triangleShortSlot i) : ℝ) / 2)
    {a : ℝ} (ha : 0 ≤ a) (ha' : a < 1) (x : Fin 4 → LorentzSpin)
    (hx : x ∈ triangleShortPathSector R) :
    ENNReal.ofReal ‖coherentDaughterIntegrand data x‖ ≤
      ENNReal.ofReal (triangleShortRadialConstant a R) *
        (triangleRadialLink a (x 0) * triangleRadialLink a ((x 0)⁻¹ * x 3) *
          relativePathProduct 2 (triangleShortFactor data γ R) (x 0) (fun i : Fin 2 => x i.succ.castSucc)) := by
  let W (e : DaughterSlot) :=
    ‖coherentLorentzWedge (data.doubledSpin e) (data.phaseLabel e)
      ((daughterPosition x e.1)⁻¹ * daughterPosition x e.2) (data.outgoing e) (data.incoming e)‖
  let P := W (1,2) * W (2,3)
  let G := W (0,1) * (W (0,2) * W (0,3))
  let S := W (1,4) * (W (2,4) * W (3,4))
  let Q := W (0,4) * W (1,3)
  let b := Real.exp (a * (R + Real.log 4))
  let c := physicalWedgeRadialConstant a
  have hW (e : DaughterSlot) : 0 ≤ W e := norm_nonneg _
  have h1 (e : DaughterSlot) : W e ≤ 1 :=
    coherentLorentzWedge_norm_le_one _ _ _ _ _ (data.outgoing_unit e) (data.incoming_unit e)
  have hQ : Q ≤ 1 := (mul_le_mul (h1 _) (h1 _) (hW _) zero_le_one).trans_eq (one_mul 1)
  have hPGS : 0 ≤ P * (G * S) := by dsimp [P, G, S]; positivity
  have hnorm : ‖coherentDaughterIntegrand data x‖ = P * (G * S) * Q := by
    unfold coherentDaughterIntegrand
    rw [norm_prod]
    change (∏ e ∈ daughterSlots, W e) = _
    rw [daughterSlots_explicit]
    dsimp only [P, G, S, Q]
    simp (config := {decide := true}) only [Finset.prod_insert, Finset.prod_singleton,
      Finset.mem_insert, Finset.mem_singleton, not_false_eq_true]
    ring
  have hraw (e : DaughterSlot) : W e ≤ c *
      Real.exp (-a * relativeRapidity (daughterPosition x e.1) (daughterPosition x e.2)) :=
    coherentLorentzWedge_radial_le _ _ _ _ _ (data.outgoing_unit _) (data.incoming_unit _) ha ha'
  have hG' (i : Fin 3) : W (0, i.castSucc.succ) ≤
      c * Real.exp (-a * relativeRapidity (x i.castSucc) 1) := by
    simpa only [daughterPosition, Fin.cases_zero, Fin.cases_succ,
      relativeRapidity_symm (1 : LorentzSpin) (x i.castSucc)] using hraw (0, i.castSucc.succ)
  have hS' (i : Fin 3) : W (i.castSucc.succ, 4) ≤
      c * Real.exp (-a * relativeRapidity (x i.castSucc) (x 3)) := by
    exact hraw (i.castSucc.succ, 4)
  have hmul (f : Fin 3 → DaughterSlot) (k : LorentzSpin)
      (h : ∀ i : Fin 3, W (f i) ≤ c * Real.exp (-a * relativeRapidity (x i.castSucc) k)) :
      (∏ i, W (f i)) ≤ (c ^ 3 * b ^ 3) * Real.exp (-(3 * a) * relativeRapidity (x 0) k) := by
    calc
      _ ≤ ∏ i : Fin 3, c * Real.exp (-a * relativeRapidity (x i.castSucc) k) :=
        Finset.prod_le_prod (fun i _ => hW _) fun i _ => h i
      _ = c ^ 3 * ∏ i : Fin 3, Real.exp (-a * relativeRapidity (x i.castSucc) k) := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      _ ≤ _ := by
        simpa only [mul_assoc] using mul_le_mul_of_nonneg_left (three_radial_links_le x k ha hx)
          (show 0 ≤ c ^ 3 by
            exact pow_nonneg ((Real.exp_pos _).le.trans (le_max_left _ _)) _)
  have hG : G ≤ (c ^ 3 * b ^ 3) * Real.exp (-(3 * a) * lorentzRapidity (x 0)) := by
    have h := hmul (fun i => (0, i.castSucc.succ)) 1 hG'
    simpa [Fin.prod_univ_succ, relativeRapidity, lorentzRapidity_inv, G] using h
  have hS : S ≤ (c ^ 3 * b ^ 3) * Real.exp (-(3 * a) * lorentzRapidity ((x 0)⁻¹ * x 3)) := by
    have h := hmul (fun i => (i.castSucc.succ, 4)) (x 3) hS'
    simpa [Fin.prod_univ_succ, relativeRapidity, S] using h
  have hphase0 : data.phaseLabel (1,2) = γ * (data.doubledSpin (1,2) : ℝ) / 2 := hγ 0
  have hphase1 : data.phaseLabel (2,3) = γ * (data.doubledSpin (2,3) : ℝ) / 2 := hγ 1
  have hs0 : (x 0)⁻¹ * x 1 ∈ shortRapidityBall R := hx.1
  have hs1 : (x 1)⁻¹ * x 2 ∈ shortRapidityBall R := hx.2
  have hp : relativePathProduct 2 (triangleShortFactor data γ R) (x 0)
      (fun i : Fin 2 => x i.succ.castSucc) = ENNReal.ofReal P := by
    rw [triangle_path_factor_explicit]
    have h0 : triangleShortSlot 0 = (1,2) := rfl
    have h1' : triangleShortSlot 1 = (2,3) := rfl
    simp only [triangleShortFactor, h0, h1', physicalShortEdge, indicator_of_mem hs0, indicator_of_mem hs1]
    rw [← hphase0, ← hphase1, ENNReal.ofReal_mul (hW (1,2))]
    rfl
  rw [hp, hnorm]
  dsimp only [triangleRadialLink]
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul' (show 0 ≤ P by
    exact mul_nonneg (hW _) (hW _)), ← ENNReal.ofReal_mul' (show 0 ≤
      (Real.exp (-(3 * a) * lorentzRapidity (x 0)) *
        Real.exp (-(3 * a) * lorentzRapidity ((x 0)⁻¹ * x 3))) * P by positivity)]
  apply ENNReal.ofReal_le_ofReal
  let U := (c ^ 3 * b ^ 3) * Real.exp (-(3 * a) * lorentzRapidity (x 0))
  let V := (c ^ 3 * b ^ 3) * Real.exp (-(3 * a) * lorentzRapidity ((x 0)⁻¹ * x 3))
  have hU : 0 ≤ U := (mul_nonneg (hW _) (mul_nonneg (hW _) (hW _))).trans hG
  calc
    _ ≤ P * (G * S) := mul_le_of_le_one_right hPGS hQ
    _ ≤ P * (U * V) := mul_le_mul_of_nonneg_left
      (mul_le_mul hG hS (mul_nonneg (hW _) (mul_nonneg (hW _) (hW _))) hU)
      (mul_nonneg (hW _) (hW _))
    _ = _ := by dsimp only [U, V, triangleShortRadialConstant, c, b]; ring

set_option maxHeartbeats 400000 in
/-- The radial chain retains both unbounded Haar integrations,
with the spectator recentered at the surviving path anchor. -/
theorem triangleRadialPath_lintegral (a : ℝ) (f : Fin 2 → LorentzSpin → ℝ≥0∞)
    (hf : ∀ i, Measurable (f i)) :
    (∫⁻ x : Fin 4 → LorentzSpin,
      triangleRadialLink a (x 0) * triangleRadialLink a ((x 0)⁻¹ * x 3) *
        relativePathProduct 2 f (x 0) (fun i : Fin 2 => x i.succ.castSucc)
      ∂daughterGroupVolume) =
    (∫⁻ g, triangleRadialLink a g ∂lorentzChartHaar) ^ 2 *
      ∏ i, ∫⁻ g, f i g ∂lorentzChartHaar := by
  let μ := lorentzChartHaar
  let w := triangleRadialLink a
  let E := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 4 => LorentzSpin) (Fin.last 3)
  let H (y : Fin 3 → LorentzSpin) := w (y 0) * relativePathProduct 2 f (y 0) (fun i => y i.succ)
  let F (z : LorentzSpin × (Fin 3 → LorentzSpin)) := H z.2 * w ((z.2 0)⁻¹ * z.1)
  have hw : Measurable w := triangleRadialLink_measurable a
  have h0 : Measurable (fun y : Fin 3 → LorentzSpin => y 0) := measurable_pi_apply 0
  have hcoord : Measurable (fun y : Fin 3 → LorentzSpin => (y 0, fun i : Fin 2 => y i.succ)) :=
    h0.prodMk (measurable_pi_iff.mpr fun i => measurable_pi_apply i.succ)
  have hpath := (relativePathProduct_measurable 2 f hf).comp hcoord
  have hroot := hw.comp h0
  have hH : Measurable H := by
    exact hroot.mul hpath
  have hrest : Measurable (fun z : LorentzSpin × (Fin 3 → LorentzSpin) => (z.2 0)⁻¹ * z.1) :=
    (h0.comp measurable_snd).inv.mul measurable_fst
  have hprod := (hH.comp (measurable_snd (α := LorentzSpin))).mul (hw.comp hrest)
  have hF : Measurable F := hprod
  have hE : MeasurePreserving E daughterGroupVolume (μ.prod (Measure.pi fun _ : Fin 3 => μ)) :=
    measurePreserving_piFinSuccAbove (fun _ => μ) (Fin.last 3)
  have he (x : Fin 4 → LorentzSpin) :
      triangleRadialLink a (x 0) * triangleRadialLink a ((x 0)⁻¹ * x 3) *
        relativePathProduct 2 f (x 0) (fun i : Fin 2 => x i.succ.castSucc) = F (E x) := by
    have hlast : (E x).1 = x 3 := rfl
    have hinit (i : Fin 3) : (E x).2 i = x i.castSucc := by
      change x ((Fin.last 3).succAbove i) = _
      rw [Fin.succAbove_last]
    dsimp only [F, H]
    simp_rw [hlast, hinit]
    change w (x 0) * w ((x 0)⁻¹ * x 3) * _ =
      w (x 0) * relativePathProduct 2 f (x 0) (fun i : Fin 2 => x i.succ.castSucc) * _
    rw [mul_right_comm]
    rfl
  simp_rw [he]
  rw [hE.lintegral_comp hF, lintegral_prod_symm' F hF]
  have hinner (y : Fin 3 → LorentzSpin) :
      (∫⁻ g, F (g, y) ∂μ) = H y * ∫⁻ g, w g ∂μ := by
    have hg : Measurable (fun g : LorentzSpin => w ((y 0)⁻¹ * g)) :=
      hw.comp (measurable_const_mul _)
    change (∫⁻ g, H y * w ((y 0)⁻¹ * g) ∂μ) = _
    rw [lintegral_const_mul _ hg]
    exact congrArg (H y * ·) ((measurePreserving_mul_left μ (y 0)⁻¹).lintegral_comp hw)
  simp_rw [hinner, lintegral_mul_const _ hH]
  change (∫⁻ y, w (y 0) * relativePathProduct 2 f (y 0) (fun i => y i.succ)
    ∂Measure.pi (fun _ : Fin 3 => μ)) * (∫⁻ g, w g ∂μ) = _
  rw [relativePathProduct_withRoot_lintegral μ 2 f hf w hw, pow_two, mul_right_comm]

set_option maxHeartbeats 400000 in
/-- Complete triangle-sector bound for the physical daughter. Only
the selected path edges are required to be short. -/
theorem coherentDaughter_shortTriangle_lintegral (γ R η a : ℝ)
    (hη : 0 < η) (ha : 2/3 < a) (ha' : a < 1) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ data : DaughterData,
      (∀ i : Fin 2, 0 < data.doubledSpin (triangleShortSlot i)) →
      (∀ i : Fin 2, data.phaseLabel (triangleShortSlot i) =
        γ * (data.doubledSpin (triangleShortSlot i) : ℝ) / 2) →
      (∫⁻ x in triangleShortPathSector R, ENNReal.ofReal ‖coherentDaughterIntegrand data x‖
        ∂daughterGroupVolume) ≤
        C * ∏ i : Fin 2, ENNReal.ofReal
          (((data.doubledSpin (triangleShortSlot i) : ℝ) + 2) ^ (-2 + 4 * η)) := by
  obtain ⟨B, hB, hshort⟩ := coherentLorentzWedge_short_relative_lintegral γ R η hη
  let M := ∫⁻ g, triangleRadialLink a g ∂lorentzChartHaar
  let D := ENNReal.ofReal (triangleShortRadialConstant a R)
  have hM : M < ⊤ := triangleRadialLink_lintegral_lt_top ha
  have hD : D < ⊤ := ENNReal.ofReal_lt_top
  refine ⟨(D * M ^ 2) * B ^ 2,
    ENNReal.mul_lt_top (ENNReal.mul_lt_top hD (ENNReal.pow_lt_top hM)) (ENNReal.pow_lt_top hB), ?_⟩
  intro data hn hphase
  let f := triangleShortFactor data γ R
  have hf : ∀ i, Measurable (f i) := triangleShortFactor_measurable data γ R
  let F (x : Fin 4 → LorentzSpin) :=
    triangleRadialLink a (x 0) * triangleRadialLink a ((x 0)⁻¹ * x 3) *
      relativePathProduct 2 f (x 0) (fun i : Fin 2 => x i.succ.castSucc)
  have hm (j : Fin 4) : Measurable (fun x : Fin 4 → LorentzSpin => x j) := measurable_pi_apply j
  have ht : Measurable (fun x : Fin 4 → LorentzSpin => (x 0, fun i : Fin 2 => x i.succ.castSucc)) :=
    (hm 0).prodMk (measurable_pi_iff.mpr fun i => hm i.succ.castSucc)
  have hw := triangleRadialLink_measurable a
  have hpath := (relativePathProduct_measurable 2 f hf).comp ht
  have hrel : Measurable (fun x : Fin 4 → LorentzSpin => (x 0)⁻¹ * x 3) :=
    (hm 0).inv.mul (hm 3)
  have hprod := ((hw.comp (hm 0)).mul (hw.comp hrel)).mul hpath
  have hF : Measurable F := hprod
  have hdom : ∀ᵐ x ∂daughterGroupVolume.restrict (triangleShortPathSector R),
      ENNReal.ofReal ‖coherentDaughterIntegrand data x‖ ≤ D * F x := by
    filter_upwards [ae_restrict_mem (μ := daughterGroupVolume) (triangleShortPathSector_measurable R)]
      with x hx
    exact coherentDaughter_shortTriangle_pointwise data γ R hphase (by linarith) ha' x hx
  have hfactor (i : Fin 2) : (∫⁻ g, f i g ∂lorentzChartHaar) ≤
      B * ENNReal.ofReal (((data.doubledSpin (triangleShortSlot i) : ℝ) + 2) ^ (-2 + 4 * η)) := by
    let e := triangleShortSlot i
    dsimp only [f, triangleShortFactor, physicalShortEdge]
    rw [lintegral_indicator (shortRapidityBall_measurable R)]
    simpa [shortRapidityBall] using
      hshort (data.doubledSpin e) (hn i) 1 (data.outgoing e) (data.incoming e)
        (data.outgoing_unit e) (data.incoming_unit e)
  refine (lintegral_mono_ae hdom).trans ((lintegral_mono' Measure.restrict_le_self le_rfl).trans ?_)
  rw [lintegral_const_mul D hF]
  change D * (∫⁻ (x : Fin 4 → LorentzSpin),
    triangleRadialLink a (x 0) * triangleRadialLink a ((x 0)⁻¹ * x 3) *
      relativePathProduct 2 f (x 0) (fun i : Fin 2 => x i.succ.castSucc) ∂daughterGroupVolume) ≤ _
  rw [triangleRadialPath_lintegral a f hf]
  change D * (M ^ 2 * _) ≤ _
  have hpow : (∏ _i : Fin 2, B) = B ^ 2 := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [← mul_assoc, mul_assoc (D * M ^ 2), ← hpow, ← Finset.prod_mul_distrib]
  exact mul_le_mul_right (Finset.prod_le_prod' fun i _ => hfactor i) _

/-- At the marking threshold, if every selected positive doubled
spin plus two is at least K, the complete sector gains K^(-10/3). This
uses η = 1/12, giving -5/3 on each of the two selected edges. -/
theorem coherentDaughter_shortTriangle_shell (γ : ℝ) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ (K : ℝ), 0 < K → ∀ data : DaughterData,
      (∀ i : Fin 2, 0 < data.doubledSpin (triangleShortSlot i)) →
      (∀ i : Fin 2, K ≤ (data.doubledSpin (triangleShortSlot i) : ℝ) + 2) →
      (∀ i : Fin 2, data.phaseLabel (triangleShortSlot i) =
        γ * (data.doubledSpin (triangleShortSlot i) : ℝ) / 2) →
      (∫⁻ x in triangleShortPathSector (Real.log 24),
        ENNReal.ofReal ‖coherentDaughterIntegrand data x‖ ∂daughterGroupVolume) ≤
        C * ENNReal.ofReal (K ^ (-10/3 : ℝ)) := by
  obtain ⟨C, hC, h⟩ := coherentDaughter_shortTriangle_lintegral γ (Real.log 24) (1/12) (3/4)
    (by norm_num) (by norm_num) (by norm_num)
  refine ⟨C, hC, ?_⟩
  intro K hK data hn hk hp
  refine (h data hn hp).trans (mul_le_mul_right ?_ C)
  have he : (-2 + 4 * (1/12) : ℝ) = -5/3 := by norm_num
  rw [he]
  calc
    _ ≤ ∏ _i : Fin 2, ENNReal.ofReal (K ^ (-5/3 : ℝ)) :=
      Finset.prod_le_prod' fun i _ =>
        ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_nonpos hK (hk i) (by norm_num))
    _ = _ := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← ENNReal.ofReal_pow (Real.rpow_nonneg hK.le _),
        ← Real.rpow_natCast, ← Real.rpow_mul hK.le]
      congr 2
      norm_num

end SpinSummability.GrowingCut
