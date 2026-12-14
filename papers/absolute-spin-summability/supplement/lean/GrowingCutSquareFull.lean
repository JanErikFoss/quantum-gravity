import GrowingCutMixedSquare

/-! Cycle rotations and the marked-sector cover give a full Haar
bound for the active square daughter. -/
namespace SpinSummability.GrowingCut
open MeasureTheory Set
open scoped ENNReal

def squareCyclePerm (i : Fin 4) : Equiv.Perm (Fin 4) :=
  Equiv.addRight i

theorem squareCyclePerm_apply (i j : Fin 4) : squareCyclePerm i j = j+i := rfl

def squareCycleSlot (i : Fin 4) : DaughterSlot :=
  sortedGroupSlot i (i+1)

def squareShellData (γ K : ℝ) (data : DaughterData) : Prop :=
  ∀ i, let e := squareCycleSlot i
    0 < data.doubledSpin e ∧ K ≤ (data.doubledSpin e : ℝ) + 2 ∧
      data.phaseLabel e = γ * (data.doubledSpin e : ℝ) / 2

theorem squareCycleSlot_relabel (i j : Fin 4) :
    orderedDaughterSlot (daughterNodePerm (squareCyclePerm i)) (squareCycleSlot j) =
      squareCycleSlot (j+i) := by
  fin_cases i <;> fin_cases j <;> rfl

theorem squareShellData_relabel {γ K : ℝ} {data : DaughterData} (h : squareShellData γ K data)
    (i : Fin 4) : squareShellData γ K (data.relabel (squareCyclePerm i)) := by
  intro j
  simpa only [DaughterData.relabel, squareCycleSlot_relabel] using h (j+i)

private theorem squareOppositeLongShell :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ (K : ℝ), 1 ≤ K → ∀ data : DaughterData,
      K ≤ (data.doubledSpin (1,2) : ℝ) + 2 →
      K ≤ (data.doubledSpin (3,4) : ℝ) + 2 →
      (∫⁻ y in squareOppositeLongSelection.groupSector,
        ENNReal.ofReal ‖coherentDaughterIntegrand data y‖ ∂daughterGroupVolume) ≤
        C * ENNReal.ofReal (K ^ (-4 : ℝ)) := by
  let a : ℝ := 9/10
  have ha : 4/5 < a := by norm_num [a]
  have ha' : a < 1 := by norm_num [a]
  let c := physicalWedgeRadialConstant a ^ 10
  let m := (∫ g, Real.exp (-(5*a/2)*lorentzRapidity g) ∂lorentzChartHaar)^4
  let D := ENNReal.ofReal (c*m)
  refine ⟨D * ENNReal.ofReal 8 ^ 4,
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.pow_lt_top ENNReal.ofReal_lt_top), ?_⟩
  intro K hK data h01 h23
  have hK0 : 0 < K := by linarith
  have hi : Integrable (fun y => ‖coherentDaughterIntegrand data y‖) daughterGroupVolume :=
    (coherentDaughter_anyHaar_uniform lorentzChartHaar data ha ha').1.norm
  have hmain := coherentDaughter_long_groupSector_le_explicit data squareOppositeLongSelection ha ha'
  rw [← ofReal_integral_eq_lintegral_ofReal hi.integrableOn (ae_of_all _ fun _ => norm_nonneg _)]
  have hc : 0 ≤ c := by positivity
  have hm : 0 ≤ m := by positivity
  let w (e : DaughterSlot) := 8 / ((data.doubledSpin e : ℝ) + 2)
  have hw (e : DaughterSlot) : 0 ≤ w e := by dsimp [w]; positivity
  have hpow : ENNReal.ofReal (K ^ (-1 : ℝ)) ^ 4 = ENNReal.ofReal (K ^ (-4 : ℝ)) := by
    rw [← ENNReal.ofReal_pow (Real.rpow_nonneg hK0.le _), ← Real.rpow_natCast, ← Real.rpow_mul hK0.le]
    congr 2
    norm_num
  calc
    _ ≤ ENNReal.ofReal ((c*m) * (w (1,2)^2 * w (3,4)^2)) := by
      apply ENNReal.ofReal_le_ofReal
      refine hmain.trans_eq ?_
      rw [squareOppositeLongSelection_weight]
      change (c * (w (1,2)^2 * w (3,4)^2)) * m = _
      ring
    _ = D * (ENNReal.ofReal (w (1,2))^2 * ENNReal.ofReal (w (3,4))^2) := by
      rw [ENNReal.ofReal_mul (mul_nonneg hc hm), ENNReal.ofReal_mul (sq_nonneg (w (1,2))),
        ENNReal.ofReal_pow (hw (1,2)), ENNReal.ofReal_pow (hw (3,4))]
    _ ≤ D * ((ENNReal.ofReal 8 * ENNReal.ofReal (K ^ (-1 : ℝ))) ^ 4) := by
      simpa only [← pow_add] using mul_le_mul_right
        (mul_le_mul' (pow_le_pow_left' (endpointScale_inv K hK0 _ h01) 2)
          (pow_le_pow_left' (endpointScale_inv K hK0 _ h23) 2)) D
    _ = _ := by rw [mul_pow, hpow, mul_assoc]

private theorem mixedSquareShell (γ : ℝ) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ (K : ℝ), 1 ≤ K → ∀ data : DaughterData,
      squareShellData γ K data →
      (∫⁻ y in mixedSquarePathSector (Real.log 24),
        ENNReal.ofReal ‖coherentDaughterIntegrand data y‖ ∂daughterGroupVolume) ≤
        C * ENNReal.ofReal (K ^ (-4 : ℝ)) := by
  obtain ⟨C, hC, h⟩ := mixedSquare_full_lintegral γ (Real.log 24) (1/12) (9/10)
    (by norm_num) (Real.log_nonneg (by norm_num)) (by norm_num) (by norm_num)
  let A := ENNReal.ofReal (4 / (1 - 9/10)) * ENNReal.ofReal 8 ^ 2
  have hA : A < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.pow_lt_top ENNReal.ofReal_lt_top)
  refine ⟨C * A, ENNReal.mul_lt_top hC hA, ?_⟩
  intro K hK data hd
  have hK0 : 0 < K := by linarith
  have hn (i : Fin 2) : 0 < data.doubledSpin (mixedSquareShortSlot i) := by
    fin_cases i
    · exact (hd 1).1
    · exact (hd 2).1
  have hp (i : Fin 2) : data.phaseLabel (mixedSquareShortSlot i) =
      γ * (data.doubledSpin (mixedSquareShortSlot i) : ℝ) / 2 := by
    fin_cases i
    · exact (hd 1).2.2
    · exact (hd 2).2.2
  refine (h data hn hp).trans ?_
  let P (r : ℝ) := ENNReal.ofReal (K ^ r)
  have hL : mixedLongGain (9/10) (data.doubledSpin (1,2)) ≤ A * P (-2) := by
    have hbase := endpointScale_inv K hK0 (data.doubledSpin (1,2)) (hd 0).2.1
    have hpow := pow_le_pow_left' hbase 2
    unfold mixedLongGain
    refine (mul_le_mul_right hpow _).trans_eq ?_
    rw [mul_pow]
    change _ = ENNReal.ofReal (4 / (1 - 9/10)) * ENNReal.ofReal 8 ^ 2 * P (-2)
    have he : P (-1) ^ 2 = P (-2) := by
      rw [pow_two]
      exact (ofReal_rpow_mul K hK0 (-1) (-1)).trans (by norm_num [P])
    rw [show ENNReal.ofReal (K ^ (-1 : ℝ)) ^ 2 = P (-2) from he, mul_assoc]
  have hS (i : Fin 2) : ENNReal.ofReal (((data.doubledSpin (mixedSquareShortSlot i) : ℝ) + 2)
      ^ (-2 + 4*(1/12 : ℝ))) ≤ P (-5/3) := by
    have hb : K ≤ (data.doubledSpin (mixedSquareShortSlot i) : ℝ) + 2 := by
      fin_cases i
      · exact (hd 1).2.1
      · exact (hd 2).2.1
    rw [show (-2 + 4*(1/12 : ℝ)) = -5/3 by norm_num]
    exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_nonpos hK0 hb (by norm_num))
  have hh := Finset.prod_le_prod' (fun (i : Fin 2) (_ : i ∈ Finset.univ) => hS i)
  have hprod : (∏ i : Fin 2, ENNReal.ofReal (((data.doubledSpin (mixedSquareShortSlot i) : ℝ) + 2)
      ^ (-2 + 4*(1/12 : ℝ)))) ≤ P (-5/3) * P (-5/3) := by
    simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, pow_two] using hh
  have hPS : P (-2) * (P (-5/3) * P (-5/3)) ≤ P (-4) := by
    rw [show P (-5/3) * P (-5/3) = P (-5/3 + -5/3) from ofReal_rpow_mul K hK0 _ _,
      show P (-2) * P (-5/3 + -5/3) = P (-2 + (-5/3 + -5/3)) from ofReal_rpow_mul K hK0 _ _]
    exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_exponent_le hK (by norm_num))
  calc
    _ ≤ C * ((A * P (-2)) * (P (-5/3) * P (-5/3))) :=
      mul_le_mul_right (mul_le_mul' hL hprod) _
    _ = C * A * (P (-2) * (P (-5/3) * P (-5/3))) := by simp only [mul_assoc]
    _ ≤ _ := mul_le_mul_right hPS _


abbrev SquareMarkingCover := Option (Bool × Fin 4)

def squareCoverSector : SquareMarkingCover → Set (Fin 4 → LorentzSpin)
  | none => squareShortPathSector (Real.log 24)
  | some (false,i) => daughterRelabelEquiv (squareCyclePerm i) ⁻¹' squareOppositeLongSelection.groupSector
  | some (true,i) => daughterRelabelEquiv (squareCyclePerm i) ⁻¹' mixedSquarePathSector (Real.log 24)

set_option maxHeartbeats 600000 in
theorem squareMarking_full_cover : (⋃ i, squareCoverSector i) = univ := by
  classical
  apply eq_univ_of_forall
  intro x
  apply mem_iUnion.mpr
  let p (i : Fin 4) : Prop := Real.log 24 ≤ relativeRapidity (x i) (x (i+1))
  let b (i : Fin 4) : Bool := decide (p i)
  have hlong (i : Fin 4) (h : b i = true) : p i := of_decide_eq_true h
  have hshort (i : Fin 4) (h : b i = false) :
      relativeRapidity (x i) (x (i+1)) ≤ Real.log 24 :=
    (lt_of_not_ge (of_decide_eq_false h : ¬ p i)).le
  have hOpp (i : Fin 4) (h0 : b i = true) (h2 : b (2+i) = true) :
      x ∈ squareCoverSector (some (false,i)) := by
    change daughterRelabelEquiv (squareCyclePerm i) x ∈ squareOppositeLongSelection.groupSector
    rw [daughterRelabelEquiv_apply]
    apply squareOppositeLongSelection_of_long
    · simpa only [Function.comp_apply, squareCyclePerm_apply, zero_add,
        add_comm (1 : Fin 4)] using hlong i h0
    · have h : Real.log 24 ≤ relativeRapidity (x (2+i)) (x ((2+i)+1)) := hlong (2+i) h2
      rw [show (2 : Fin 4)+i+1 = 3+i by calc
        _ = 2+1+i := by abel
        _ = _ := rfl] at h
      exact h
  have hMix (i : Fin 4) (h0 : b i = true) (h1 : b (1+i) = false) (h2 : b (2+i) = false) :
      x ∈ squareCoverSector (some (true,i)) := by
    change daughterRelabelEquiv (squareCyclePerm i) x ∈ mixedSquarePathSector (Real.log 24)
    rw [daughterRelabelEquiv_apply]
    refine ⟨?_,?_,?_⟩
    · simpa only [Function.comp_apply, squareCyclePerm_apply, zero_add,
        add_comm (1 : Fin 4)] using hlong i h0
    · have h := hshort (1+i) h1
      rw [show (1 : Fin 4)+i+1 = 2+i by calc
        _ = 1+1+i := by abel
        _ = _ := rfl] at h
      exact h
    · have h := hshort (2+i) h2
      rw [show (2 : Fin 4)+i+1 = 3+i by calc
        _ = 2+1+i := by abel
        _ = _ := rfl] at h
      exact h
  rcases squareMarking_classification (b 0) (b 1) (b 2) (b 3) with h | h | h
  · exact ⟨none, hshort 0 h.1, hshort 1 h.2.1, hshort 2 h.2.2.1⟩
  · rcases h with h | h
    · exact ⟨some (false,0), hOpp 0 h.1 h.2⟩
    · exact ⟨some (false,1), hOpp 1 h.1 h.2⟩
  · rcases h with h | h | h | h
    · exact ⟨some (true,0), hMix 0 h.1 h.2.1 h.2.2⟩
    · exact ⟨some (true,1), hMix 1 h.1 h.2.1 h.2.2⟩
    · exact ⟨some (true,2), hMix 2 h.1 h.2.1 h.2.2⟩
    · exact ⟨some (true,3), hMix 3 h.1 h.2.1 h.2.2⟩

/-- Complete square daughter estimate with no rapidity marking.
The four active spins obey one common lower scale. -/
theorem coherentDaughter_square_full_shell (γ : ℝ) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ (K : ℝ), 1 ≤ K → ∀ data : DaughterData,
      squareShellData γ K data →
      (∫⁻ y, ENNReal.ofReal ‖coherentDaughterIntegrand data y‖ ∂daughterGroupVolume) ≤
        C * ENNReal.ofReal (K ^ (-4 : ℝ)) := by
  obtain ⟨S, hS, hs⟩ := coherentDaughter_shortSquare_shell γ
  obtain ⟨L, hL, hl⟩ := squareOppositeLongShell
  obtain ⟨B, hB, hb⟩ := mixedSquareShell γ
  let C := S + L + B
  have hC : C < ⊤ := ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr ⟨hS,hL⟩, hB⟩
  refine ⟨Fintype.card SquareMarkingCover • C, ?_, ?_⟩
  · rw [nsmul_eq_mul]
    exact ENNReal.mul_lt_top (ENNReal.natCast_lt_top _) hC
  intro K hK data hd
  let f (y : Fin 4 → LorentzSpin) := ENNReal.ofReal ‖coherentDaughterIntegrand data y‖
  let P := ENNReal.ofReal (K ^ (-4 : ℝ))
  have hK0 : 0 < K := by linarith
  have hShort : (∫⁻ y in squareCoverSector none, f y ∂daughterGroupVolume) ≤ C * P := by
    have h := hs K hK0 data
      (by intro i; fin_cases i; exact (hd 0).1; exact (hd 1).1; exact (hd 2).1)
      (by intro i; fin_cases i; exact (hd 0).2.1; exact (hd 1).2.1; exact (hd 2).2.1)
      (by intro i; fin_cases i; exact (hd 0).2.2; exact (hd 1).2.2; exact (hd 2).2.2)
    refine h.trans (mul_le_mul' ?_ (ENNReal.ofReal_le_ofReal
      (Real.rpow_le_rpow_of_exponent_le hK (by norm_num))))
    dsimp only [C]
    exact (le_self_add ..).trans (le_self_add ..)
  have hPiece (m : SquareMarkingCover) : (∫⁻ y in squareCoverSector m, f y ∂daughterGroupVolume) ≤ C * P := by
    rcases m with _ | ⟨b,i⟩
    · exact hShort
    let p := squareCyclePerm i
    have hd' := squareShellData_relabel hd i
    cases b
    · have hEq := coherentDaughter_lintegral_relabel data p
        (LongSelection.groupSector_measurable squareOppositeLongSelection)
      change (∫⁻ y in daughterRelabelEquiv p ⁻¹' squareOppositeLongSelection.groupSector,
        f y ∂daughterGroupVolume) ≤ _
      rw [← hEq]
      exact (hl K hK (data.relabel p) (hd' 0).2.1 (hd' 2).2.1).trans
        (mul_le_mul_left (by dsimp only [C]; exact (le_add_self ..).trans (le_self_add ..)) _)
    · have hEq := coherentDaughter_lintegral_relabel data p (mixedSquarePathSector_measurable (Real.log 24))
      change (∫⁻ y in daughterRelabelEquiv p ⁻¹' mixedSquarePathSector (Real.log 24),
        f y ∂daughterGroupVolume) ≤ _
      rw [← hEq]
      exact (hb K hK (data.relabel p) hd').trans
        (mul_le_mul_left (by dsimp only [C]; exact le_add_self ..) _)
  change (∫⁻ y, f y ∂daughterGroupVolume) ≤ (Fintype.card SquareMarkingCover • C) * P
  rw [← Measure.restrict_univ (μ := daughterGroupVolume), ← squareMarking_full_cover]
  calc
    _ ≤ ∑ m, ∫⁻ y in squareCoverSector m, f y ∂daughterGroupVolume := by
      simpa only [tsum_fintype] using lintegral_iUnion_le (μ := daughterGroupVolume) squareCoverSector f
    _ ≤ ∑ _m : SquareMarkingCover, C * P := Finset.sum_le_sum fun i _ => hPiece i
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc]


/-- Daughter coefficient bounds follow from the verified absolute
Haar integral, uniformly in the fixed coherent spinor arguments. -/
theorem coherentDaughterAmplitude_le_abs_lintegral (data : DaughterData) :
    ENNReal.ofReal ‖coherentDaughterAmplitude lorentzChartHaar data‖ ≤
      ∫⁻ y, ENNReal.ofReal ‖coherentDaughterIntegrand data y‖ ∂daughterGroupVolume :=
  by
    simpa only [ofReal_norm] using
      (enorm_integral_le_lintegral_enorm (μ := daughterGroupVolume) (coherentDaughterIntegrand data))

end SpinSummability.GrowingCut
