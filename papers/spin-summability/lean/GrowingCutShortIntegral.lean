import GrowingCutShortTube
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Integrated bound for one physical short wedge

The tube contribution is limited by its Haar volume. The complementary
contribution uses the physical jet estimate and the mass of the rapidity ball.
-/
namespace SpinSummability.GrowingCut
open MeasureTheory Set
open scoped ENNReal

def shortRapidityBall (R : ℝ) : Set LorentzSpin :=
  {g | lorentzRapidity g ≤ R}

theorem shortRapidityBall_measurable (R : ℝ) : MeasurableSet (shortRapidityBall R) :=
  lorentzRapidity_measurable measurableSet_Iic

def framedShortTube (R ε : ℝ) (k l : SpinRotation) : Set LorentzSpin :=
  {g | lorentzRapidity g ≤ R ∧
    poleBivectorMismatch (includeSpinRotation k) (includeSpinRotation l * g) ≤ ε}

theorem framedShortTube_measurable (R ε : ℝ) (k l : SpinRotation) :
    MeasurableSet (framedShortTube R ε k l) := by
  let f (g : LorentzSpin) := includeSpinRotation l * g * includeSpinRotation k⁻¹
  have hf : Measurable f := (measurable_const_mul _).mul_const _
  have hset : framedShortTube R ε k l = f ⁻¹' boundedPoleTube R ε := by
    ext g
    change (_ ∧ _) ↔ (_ ∧ _)
    rw [framedPoleMismatch_eq_standard g k l]
    change lorentzRapidity g ≤ R ∧ poleBivectorMismatch (f g) 1 ≤ ε ↔
      lorentzRapidity (f g) ≤ R ∧ poleBivectorMismatch (f g) 1 ≤ ε
    rw [show lorentzRapidity (f g) = lorentzRapidity g from
      lorentzRapidity_K_biinvariant g l k⁻¹]
  rw [hset]
  exact hf (boundedPoleTube_measurable R ε)

noncomputable def shortTubeVolumeConstant (R : ℝ) : ℝ :=
  let B := shortTubeEntrySize R
  4 * (4 * B ^ 4) ^ 2 * (2 * B ^ 2) ^ 6

noncomputable def shortWedgeDecayConstant (γ R : ℝ) (N : ℕ) : ℝ :=
  6144 * (1 + |γ| + (N : ℝ)) * (1 + 24 * Real.cosh R)

/-- A uniform two-term bound for the integral of the actual wedge on
a bounded relative-rapidity ball, at any positive cutoff. -/
theorem coherentLorentzWedge_short_lintegral_split
    (n N : ℕ) (hn : 0 < n) (γ R L : ℝ) (hL : 0 < L)
    (u v : Spinor) (hu : spinorSize u = 1) (hv : spinorSize v = 1) :
    (∫⁻ g in shortRapidityBall R,
      ENNReal.ofReal ‖coherentLorentzWedge n (γ * n / 2) g u v‖ ∂lorentzChartHaar) ≤
      ENNReal.ofReal (shortTubeVolumeConstant R * (L / jetRoot n) ^ 4) +
        ENNReal.ofReal (jetProjectiveBudget N * (shortWedgeDecayConstant γ R N / L) ^ N) *
          lorentzChartHaar (shortRapidityBall R) := by
  let S := shortRapidityBall R
  let T := framedShortTube R (L / jetRoot n) (coherentPoleFrame u hu) (coherentPoleFrame v hv)
  let c := ENNReal.ofReal (jetProjectiveBudget N * (shortWedgeDecayConstant γ R N / L) ^ N)
  have hT : MeasurableSet T := framedShortTube_measurable _ _ _ _
  have hTS : T ⊆ S := fun _ h => h.1
  have hpoint : ∀ᵐ g ∂(lorentzChartHaar.restrict S),
      ENNReal.ofReal ‖coherentLorentzWedge n (γ * n / 2) g u v‖ ≤ T.indicator 1 g + c := by
    filter_upwards [ae_restrict_mem (μ := lorentzChartHaar) (shortRapidityBall_measurable R)]
      with g hg
    by_cases h : g ∈ T
    · rw [indicator_of_mem h]
      exact ((ENNReal.ofReal_le_ofReal
        (coherentLorentzWedge_norm_le_one n _ g u v hu hv)).trans_eq ENNReal.ofReal_one).trans
        (le_self_add (α := ℝ≥0∞) ..)
    · rw [indicator_of_notMem h, zero_add]
      have hδ : L / jetRoot n ≤ poleBivectorMismatch (includeSpinRotation (coherentPoleFrame u hu))
          (includeSpinRotation (coherentPoleFrame v hv) * g) :=
        le_of_lt (lt_of_not_ge (fun hd => h ⟨hg,hd⟩))
      exact ENNReal.ofReal_le_ofReal
        (coherentLorentzWedge_le_outside_bivectorTube n N hn γ R L g hg u v hu hv hL hδ)
  refine (lintegral_mono_ae hpoint).trans ?_
  rw [lintegral_add_right _ measurable_const, lintegral_indicator_one hT, lintegral_const,
    Measure.restrict_apply hT, inter_eq_left.mpr hTS, Measure.restrict_apply_univ]
  exact add_le_add (lorentzChartHaar_framedPoleTube_le R _
    (div_nonneg hL.le (jetRoot_pos n).le) _ _) le_rfl

/-- An explicit finite bound on the Haar mass of each short ball. -/
theorem lorentzChartHaar_shortRapidityBall_lt_top (R : ℝ) :
    lorentzChartHaar (shortRapidityBall R) < ⊤ := by
  let F (g : LorentzSpin) := Real.exp (3 * R) * Real.exp (-(3 : ℝ) * lorentzRapidity g)
  have hF : Integrable F lorentzChartHaar :=
    (lorentzAnyHaar_origin_integrable lorentzChartHaar 3 (by norm_num)).const_mul _
  have hFpos (g : LorentzSpin) : 0 ≤ F g := mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le
  have hae : ∀ᵐ g ∂(lorentzChartHaar.restrict (shortRapidityBall R)),
      (1 : ℝ≥0∞) ≤ ENNReal.ofReal (F g) := by
    filter_upwards [ae_restrict_mem (μ := lorentzChartHaar) (shortRapidityBall_measurable R)]
      with g hg
    rw [← ENNReal.ofReal_one]
    apply ENNReal.ofReal_le_ofReal
    dsimp only [F]
    rw [← Real.exp_add, ← Real.exp_zero]
    apply Real.exp_le_exp.mpr
    change lorentzRapidity g ≤ R at hg
    linarith
  have hb := lintegral_mono_ae hae
  rw [lintegral_const, Measure.restrict_apply_univ, one_mul] at hb
  refine hb.trans_lt ((lintegral_mono' Measure.restrict_le_self le_rfl).trans_lt ?_)
  simpa only [HasFiniteIntegral, ← ofReal_norm, Real.norm_of_nonneg (hFpos _)] using hF.hasFiniteIntegral

/-- The integrated short-wedge power for a chosen jet order. This
constant is independent of the spin and of both unit coherent endpoints. -/
theorem coherentLorentzWedge_short_lintegral
    (n N : ℕ) (hn : 0 < n) (γ R η : ℝ) (hη : 0 < η)
    (hN : 2 ≤ (N : ℝ) * η)
    (u v : Spinor) (hu : spinorSize u = 1) (hv : spinorSize v = 1) :
    (∫⁻ g in shortRapidityBall R,
      ENNReal.ofReal ‖coherentLorentzWedge n (γ * n / 2) g u v‖ ∂lorentzChartHaar) ≤
      (ENNReal.ofReal (shortTubeVolumeConstant R) +
        ENNReal.ofReal (jetProjectiveBudget N * shortWedgeDecayConstant γ R N ^ N) *
          lorentzChartHaar (shortRapidityBall R)) *
      ENNReal.ofReal (((n : ℝ) + 2) ^ (-2 + 4 * η)) := by
  let x : ℝ := (n : ℝ) + 2
  have hx : 0 < x := by dsimp [x]; positivity
  have hx₁ : 1 ≤ x := by dsimp [x]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hL := Real.rpow_pos_of_pos hx η
  have hp := coherentLorentzWedge_short_lintegral_split n N hn γ R (x ^ η) hL u v hu hv
  have hroot : jetRoot n = x ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow x
  have tube : (x ^ η / jetRoot n) ^ 4 = x ^ (-2 + 4 * η) := by
    rw [hroot, ← Real.rpow_sub hx, ← Real.rpow_natCast, ← Real.rpow_mul hx.le]
    congr 1
    norm_num
    ring
  have tail : (x ^ η)⁻¹ ^ N ≤ x ^ (-2 + 4 * η) := by
    rw [← Real.rpow_neg hx.le, ← Real.rpow_natCast, ← Real.rpow_mul hx.le]
    apply Real.rpow_le_rpow_of_exponent_le hx₁
    linarith only [hN, hη]
  have hpw : 0 ≤ x ^ (-2 + 4 * η) := Real.rpow_nonneg hx.le _
  have ht : 0 ≤ (x ^ η)⁻¹ ^ N := pow_nonneg (inv_nonneg.mpr hL.le) _
  rw [tube, ENNReal.ofReal_mul' hpw, div_eq_mul_inv (shortWedgeDecayConstant γ R N) (x ^ η), mul_pow, ← mul_assoc,
    ENNReal.ofReal_mul' ht] at hp
  refine hp.trans ?_
  rw [add_mul, mul_right_comm (ENNReal.ofReal (_ * _))]
  exact add_le_add le_rfl (mul_le_mul_right (ENNReal.ofReal_le_ofReal tail) _)

/-- The single-edge estimate with the parent group variable held fixed.
The same finite constant works for every parent and both endpoints. -/
theorem coherentLorentzWedge_short_relative_lintegral (γ R η : ℝ) (hη : 0 < η) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧
      ∀ (n : ℕ), 0 < n → ∀ (parent : LorentzSpin)
        (u v : Spinor), spinorSize u = 1 → spinorSize v = 1 →
        (∫⁻ child in {g : LorentzSpin | lorentzRapidity (parent⁻¹ * g) ≤ R},
          ENNReal.ofReal ‖coherentLorentzWedge n (γ * n / 2) (parent⁻¹ * child) u v‖
          ∂lorentzChartHaar) ≤ C * ENNReal.ofReal (((n : ℝ) + 2) ^ (-2 + 4 * η)) := by
  obtain ⟨N, hN⟩ := exists_nat_ge (2 / η)
  have hN' : 2 ≤ (N : ℝ) * η := (div_le_iff₀ hη).mp hN
  let C := ENNReal.ofReal (shortTubeVolumeConstant R) +
    ENNReal.ofReal (jetProjectiveBudget N * shortWedgeDecayConstant γ R N ^ N) *
      lorentzChartHaar (shortRapidityBall R)
  have hC : C < ⊤ :=
    ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top,
      ENNReal.mul_lt_top ENNReal.ofReal_lt_top (lorentzChartHaar_shortRapidityBall_lt_top R)⟩
  refine ⟨C, hC, ?_⟩
  intro n hn parent u v hu hv
  let T : LorentzSpin → LorentzSpin := fun g => parent⁻¹ * g
  let F : LorentzSpin → ℝ≥0∞ := fun g =>
    ENNReal.ofReal ‖coherentLorentzWedge n (γ * n / 2) g u v‖
  have hp : Measurable (fun g : LorentzSpin => (g, (u, v))) :=
    measurable_id.prodMk measurable_const
  have hF : Measurable F := ENNReal.measurable_ofReal.comp
    ((coherentLorentzWedge_joint_measurable n (γ * n / 2)).comp hp).norm
  have hT : Measurable T := measurable_const_mul parent⁻¹
  have hmap : Measure.map T lorentzChartHaar = lorentzChartHaar :=
    map_mul_left_eq_self lorentzChartHaar parent⁻¹
  have he : (∫⁻ g in shortRapidityBall R, F g ∂Measure.map T lorentzChartHaar) =
      (∫⁻ g in T ⁻¹' shortRapidityBall R, F (T g) ∂lorentzChartHaar) :=
    setLIntegral_map (shortRapidityBall_measurable R) hF hT
  rw [hmap] at he
  change (∫⁻ g in T ⁻¹' shortRapidityBall R, F (T g) ∂lorentzChartHaar) ≤ _
  rw [← he]
  exact coherentLorentzWedge_short_lintegral n N hn γ R η hη hN' u v hu hv

end SpinSummability.GrowingCut
