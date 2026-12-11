import GrowingCutDaughterRelabel
import GrowingCutMixedTriangle

/-! Transfer a single mixed triangle to all its orientations and
assemble the all-short, all-long and mixed sectors. -/
namespace SpinSummability.GrowingCut
open MeasureTheory Set
open scoped ENNReal

/-- Physical triangle coordinates with a prescribed long edge
i--j and a prescribed short edge j--k. The order of their
numerical indices is immaterial. -/
def mixedTriangleSectorAt (R : ℝ) (i j k : Fin 4) : Set (Fin 4 → LorentzSpin) :=
  {x | Real.log 24 ≤ relativeRapidity (x i) (x j) ∧ relativeRapidity (x j) (x k) ≤ R}

def sortedGroupSlot (i j : Fin 4) : DaughterSlot :=
  if i < j then (i.succ, j.succ) else (j.succ, i.succ)

theorem orderedDaughterSlot_of_succ (p : Equiv.Perm (Fin 4)) (i j : Fin 4) :
    orderedDaughterSlot (daughterNodePerm p) (i.succ,j.succ) = sortedGroupSlot (p i) (p j) := by
  simp only [orderedDaughterSlot, sortedGroupSlot, daughterNodePerm, Equiv.coe_fn_mk,
    Fin.cases_succ, Fin.succ_lt_succ_iff]

theorem mixedTriangleSector_preimage (p : Equiv.Perm (Fin 4)) (R : ℝ) :
    daughterRelabelEquiv p ⁻¹' mixedTriangleSector R = mixedTriangleSectorAt R (p 0) (p 1) (p 2) := by
  ext x
  simp only [mem_preimage, daughterRelabelEquiv_apply, mixedTriangleSector, mixedTriangleSectorAt,
    mem_setOf_eq, Function.comp_apply]

theorem mixedTriangle_lintegral_relabel (γ R η a : ℝ) (hη : 0 < η) (hR : 0 ≤ R)
    (ha : 4/5 < a) (ha' : a < 1) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ (p : Equiv.Perm (Fin 4)) (data : DaughterData),
      0 < data.doubledSpin (sortedGroupSlot (p 1) (p 2)) →
      data.phaseLabel (sortedGroupSlot (p 1) (p 2)) =
        γ * (data.doubledSpin (sortedGroupSlot (p 1) (p 2)) : ℝ) / 2 →
      (∫⁻ y in mixedTriangleSectorAt R (p 0) (p 1) (p 2),
        ENNReal.ofReal ‖coherentDaughterIntegrand data y‖ ∂daughterGroupVolume) ≤ C *
        (mixedLongGain a (data.doubledSpin (sortedGroupSlot (p 0) (p 1))) *
          ENNReal.ofReal (((data.doubledSpin (sortedGroupSlot (p 1) (p 2)) : ℝ) + 2) ^ (-2 + 4*η))) := by
  obtain ⟨C, hC, h⟩ := mixedTriangle_full_lintegral γ R η a hη hR ha ha'
  refine ⟨C, hC, ?_⟩
  intro p data hn hphase
  have h0 : orderedDaughterSlot (daughterNodePerm p) (1,2) = sortedGroupSlot (p 0) (p 1) :=
    orderedDaughterSlot_of_succ p 0 1
  have h1 : orderedDaughterSlot (daughterNodePerm p) (2,3) = sortedGroupSlot (p 1) (p 2) :=
    orderedDaughterSlot_of_succ p 1 2
  have hnd : 0 < (data.relabel p).doubledSpin (2,3) := by
    simpa only [DaughterData.relabel, h1] using hn
  have hpd : (data.relabel p).phaseLabel (2,3) = γ * ((data.relabel p).doubledSpin (2,3) : ℝ) / 2 := by
    simpa only [DaughterData.relabel, h1] using hphase
  have he := coherentDaughter_lintegral_relabel data p (mixedTriangleSector_measurable R)
  rw [mixedTriangleSector_preimage] at he
  rw [← he]
  simpa only [DaughterData.relabel, h0, h1] using h (data.relabel p) hnd hpd

private theorem trianglePermutation_exists (i j k : Fin 3) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    ∃ p : Equiv.Perm (Fin 4), p 0 = i.castSucc ∧ p 1 = j.castSucc ∧ p 2 = k.castSucc := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    first
    | exact False.elim (hij rfl)
    | exact False.elim (hik rfl)
    | exact False.elim (hjk rfl)
    | exact ⟨Equiv.refl _, rfl, rfl, rfl⟩
    | exact ⟨Equiv.swap (0 : Fin 4) 1, rfl, rfl, rfl⟩
    | exact ⟨Equiv.swap (0 : Fin 4) 2, rfl, rfl, rfl⟩
    | exact ⟨Equiv.swap (1 : Fin 4) 2, rfl, rfl, rfl⟩
    | exact ⟨(Equiv.swap (0 : Fin 4) 1).trans (Equiv.swap 0 2), rfl, rfl, rfl⟩
    | exact ⟨(Equiv.swap (0 : Fin 4) 2).trans (Equiv.swap 0 1), rfl, rfl, rfl⟩

/-- All orientations of a selected consecutive long/short pair
on the triangle, with a single constant for the six choices. -/
theorem mixedTriangle_lintegral_all_pairs (γ R η a : ℝ) (hη : 0 < η) (hR : 0 ≤ R)
    (ha : 4/5 < a) (ha' : a < 1) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ (i j k : Fin 3), i ≠ j → i ≠ k → j ≠ k → ∀ data : DaughterData,
      0 < data.doubledSpin (sortedGroupSlot j.castSucc k.castSucc) →
      data.phaseLabel (sortedGroupSlot j.castSucc k.castSucc) =
        γ * (data.doubledSpin (sortedGroupSlot j.castSucc k.castSucc) : ℝ) / 2 →
      (∫⁻ y in mixedTriangleSectorAt R i.castSucc j.castSucc k.castSucc,
        ENNReal.ofReal ‖coherentDaughterIntegrand data y‖ ∂daughterGroupVolume) ≤ C *
        (mixedLongGain a (data.doubledSpin (sortedGroupSlot i.castSucc j.castSucc)) *
          ENNReal.ofReal (((data.doubledSpin (sortedGroupSlot j.castSucc k.castSucc) : ℝ) + 2) ^ (-2 + 4*η))) := by
  obtain ⟨C, hC, h⟩ := mixedTriangle_lintegral_relabel γ R η a hη hR ha ha'
  refine ⟨C, hC, ?_⟩
  intro i j k hij hik hjk data hn hp
  obtain ⟨p, h0, h1, h2⟩ := trianglePermutation_exists i j k hij hik hjk
  have hh := h p data
  rw [h0, h1, h2] at hh
  exact hh hn hp


theorem LongSelection.groupSector_iff_actual (s : LongSelection) (x : Fin 4 → LorentzSpin) :
    x ∈ s.groupSector ↔ ∀ i e, s.slot i = some e → Real.log 24 ≤
      relativeRapidity (daughterPosition x e.1) (daughterPosition x e.2) := by
  obtain ⟨⟨b,k⟩, rfl⟩ := daughterCoordinates.surjective x
  change s.longAt (daughterCoordinates.symm (daughterCoordinates (b,k))).1 ↔ _
  rw [daughterCoordinates.symm_apply_apply]
  unfold LongSelection.longAt daughterBaseEdgeRapidity
  simp_rw [daughterPosition_split, relativeRapidity_right_compact]

theorem triangleLongSelection_of_three_long (x : Fin 4 → LorentzSpin)
    (h01 : Real.log 24 ≤ relativeRapidity (x 0) (x 1))
    (h12 : Real.log 24 ≤ relativeRapidity (x 1) (x 2))
    (h02 : Real.log 24 ≤ relativeRapidity (x 0) (x 2)) :
    x ∈ triangleLongSelection.groupSector := by
  rw [LongSelection.groupSector_iff_actual]
  intro i e he
  fin_cases i
  · have h : (1,2) = e := Option.some.inj he
    subst e
    exact h01
  · have h : (2,3) = e := Option.some.inj he
    subst e
    exact h12
  · have h : (1,3) = e := Option.some.inj he
    subst e
    exact h02
  · cases he

/-- The all-short, all-long and six consecutive long/short
sectors cover all physical boosts of the active triangle. -/
theorem triangleMarking_cover (x : Fin 4 → LorentzSpin) :
    x ∈ triangleShortPathSector (Real.log 24) ∨ x ∈ triangleLongSelection.groupSector ∨
      ∃ i j k : Fin 3, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
        x ∈ mixedTriangleSectorAt (Real.log 24) i.castSucc j.castSucc k.castSucc := by
  by_cases h01 : Real.log 24 ≤ relativeRapidity (x 0) (x 1)
  · by_cases h12 : Real.log 24 ≤ relativeRapidity (x 1) (x 2)
    · by_cases h02 : Real.log 24 ≤ relativeRapidity (x 0) (x 2)
      · exact Or.inr (Or.inl (triangleLongSelection_of_three_long x h01 h12 h02))
      · have h02' : relativeRapidity (x 2) (x 0) ≤ Real.log 24 := by
          rw [relativeRapidity_symm]
          exact (lt_of_not_ge h02).le
        exact Or.inr (Or.inr ⟨1, 2, 0, by decide, by decide, by decide, h12, h02'⟩)
    · exact Or.inr (Or.inr ⟨0, 1, 2, by decide, by decide, by decide, h01, (lt_of_not_ge h12).le⟩)
  · by_cases h12 : Real.log 24 ≤ relativeRapidity (x 1) (x 2)
    · have h21 : Real.log 24 ≤ relativeRapidity (x 2) (x 1) := by
        rw [relativeRapidity_symm]
        exact h12
      have h10 : relativeRapidity (x 1) (x 0) ≤ Real.log 24 := by
        rw [relativeRapidity_symm]
        exact (lt_of_not_ge h01).le
      exact Or.inr (Or.inr ⟨2, 1, 0, by decide, by decide, by decide, h21, h10⟩)
    · exact Or.inl ⟨(lt_of_not_ge h01).le, (lt_of_not_ge h12).le⟩


private theorem triangleScale_inv (K : ℝ) (hK : 0 < K) (n : ℕ) (h : K ≤ (n : ℝ) + 2) :
    ENNReal.ofReal (8 / ((n : ℝ) + 2)) ≤ ENNReal.ofReal 8 * ENNReal.ofReal (K ^ (-1 : ℝ)) := by
  rw [Real.rpow_neg hK.le, Real.rpow_one, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 8)]
  exact ENNReal.ofReal_le_ofReal (by
    rw [← div_eq_mul_inv]
    exact div_le_div_of_nonneg_left (by norm_num) hK h)

private theorem ofReal_rpow_mul (K : ℝ) (hK : 0 < K) (r s : ℝ) :
    ENNReal.ofReal (K ^ r) * ENNReal.ofReal (K ^ s) = ENNReal.ofReal (K ^ (r+s)) := by
  rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hK.le _), Real.rpow_add hK]

theorem mixedTriangle_all_pairs_shell (γ : ℝ) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ K : ℝ, 1 ≤ K →
      ∀ (i j k : Fin 3), i ≠ j → i ≠ k → j ≠ k → ∀ data : DaughterData,
      0 < data.doubledSpin (sortedGroupSlot j.castSucc k.castSucc) →
      data.phaseLabel (sortedGroupSlot j.castSucc k.castSucc) =
        γ * (data.doubledSpin (sortedGroupSlot j.castSucc k.castSucc) : ℝ) / 2 →
      K ≤ (data.doubledSpin (sortedGroupSlot i.castSucc j.castSucc) : ℝ) + 2 →
      K ≤ (data.doubledSpin (sortedGroupSlot j.castSucc k.castSucc) : ℝ) + 2 →
      (∫⁻ y in mixedTriangleSectorAt (Real.log 24) i.castSucc j.castSucc k.castSucc,
        ENNReal.ofReal ‖coherentDaughterIntegrand data y‖ ∂daughterGroupVolume) ≤
        C * ENNReal.ofReal (K ^ (-3 : ℝ)) := by
  obtain ⟨C, hC, h⟩ := mixedTriangle_lintegral_all_pairs γ (Real.log 24) (1/12) (9/10)
    (by norm_num) (Real.log_nonneg (by norm_num)) (by norm_num) (by norm_num)
  let A := ENNReal.ofReal (4 / (1 - 9/10)) * ENNReal.ofReal 8 ^ 2
  have hA : A < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.pow_lt_top ENNReal.ofReal_lt_top)
  refine ⟨C * A, ENNReal.mul_lt_top hC hA, ?_⟩
  intro K hK i j k hij hik hjk data hn hp hl hs
  have hK0 : 0 < K := by linarith
  refine (h i j k hij hik hjk data hn hp).trans ?_
  let P (r : ℝ) := ENNReal.ofReal (K ^ r)
  let e := sortedGroupSlot i.castSucc j.castSucc
  let s := sortedGroupSlot j.castSucc k.castSucc
  have hL : mixedLongGain (9/10) (data.doubledSpin e) ≤ A * P (-2) := by
    have hbase := triangleScale_inv K hK0 (data.doubledSpin e) hl
    have hpow := pow_le_pow_left' hbase 2
    unfold mixedLongGain
    refine (mul_le_mul_right hpow _).trans_eq ?_
    rw [mul_pow]
    change _ = ENNReal.ofReal (4 / (1 - 9/10)) * ENNReal.ofReal 8 ^ 2 * P (-2)
    have he : P (-1) ^ 2 = P (-2) := by
      rw [pow_two]
      exact (ofReal_rpow_mul K hK0 (-1) (-1)).trans (by norm_num [P])
    rw [show ENNReal.ofReal (K ^ (-1 : ℝ)) ^ 2 = P (-2) from he, mul_assoc]
  have hS : ENNReal.ofReal (((data.doubledSpin s : ℝ) + 2) ^ (-2 + 4*(1/12 : ℝ))) ≤ P (-5/3) := by
    rw [show (-2 + 4*(1/12 : ℝ)) = -5/3 by norm_num]
    exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_nonpos hK0 hs (by norm_num))
  have hPS : P (-2) * P (-5/3) ≤ P (-3) := by
    refine (ofReal_rpow_mul K hK0 _ _).le.trans ?_
    exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_exponent_le hK (by norm_num))
  calc
    _ ≤ C * ((A * P (-2)) * P (-5/3)) := mul_le_mul_right (mul_le_mul' hL hS) _
    _ = C * A * (P (-2) * P (-5/3)) := by simp only [mul_assoc]
    _ ≤ _ := mul_le_mul_right hPS _


private theorem triangleLongShell :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ (K : ℝ), 1 ≤ K → ∀ data : DaughterData,
      K ≤ (data.doubledSpin (1,2) : ℝ) + 2 →
      K ≤ (data.doubledSpin (2,3) : ℝ) + 2 →
      K ≤ (data.doubledSpin (1,3) : ℝ) + 2 →
      (∫⁻ y in triangleLongSelection.groupSector,
        ENNReal.ofReal ‖coherentDaughterIntegrand data y‖ ∂daughterGroupVolume) ≤
        C * ENNReal.ofReal (K ^ (-3 : ℝ)) := by
  let a : ℝ := 9/10
  have ha : 4/5 < a := by norm_num [a]
  have ha' : a < 1 := by norm_num [a]
  let c := physicalWedgeRadialConstant a ^ 10
  let m := (∫ g, Real.exp (-(5*a/2)*lorentzRapidity g) ∂lorentzChartHaar)^4
  let D := ENNReal.ofReal (c*m)
  refine ⟨D * ENNReal.ofReal 8 ^ 3,
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.pow_lt_top ENNReal.ofReal_lt_top), ?_⟩
  intro K hK data h01 h12 h02
  have hK0 : 0 < K := by linarith
  have hi : Integrable (fun y => ‖coherentDaughterIntegrand data y‖) daughterGroupVolume :=
    (coherentDaughter_anyHaar_uniform lorentzChartHaar data ha ha').1.norm
  have hmain := coherentDaughter_long_groupSector_le_explicit data triangleLongSelection ha ha'
  rw [← ofReal_integral_eq_lintegral_ofReal hi.integrableOn (ae_of_all _ fun _ => norm_nonneg _)]
  have hc : 0 ≤ c := by positivity
  have hm : 0 ≤ m := by positivity
  let w (e : DaughterSlot) := 8 / ((data.doubledSpin e : ℝ) + 2)
  have hw (e : DaughterSlot) : 0 ≤ w e := by dsimp [w]; positivity
  have hpow : ENNReal.ofReal (K ^ (-1 : ℝ)) ^ 3 = ENNReal.ofReal (K ^ (-3 : ℝ)) := by
    rw [← ENNReal.ofReal_pow (Real.rpow_nonneg hK0.le _), ← Real.rpow_natCast, ← Real.rpow_mul hK0.le]
    congr 2
    norm_num
  calc
    _ ≤ ENNReal.ofReal ((c*m) * (w (1,2) * w (2,3) * w (1,3))) := by
      apply ENNReal.ofReal_le_ofReal
      refine hmain.trans_eq ?_
      rw [triangleLongSelection_weight]
      change (c * (w (1,2) * w (2,3) * w (1,3))) * m = _
      ring
    _ = D * (ENNReal.ofReal (w (1,2)) * ENNReal.ofReal (w (2,3)) * ENNReal.ofReal (w (1,3))) := by
      rw [ENNReal.ofReal_mul (mul_nonneg hc hm), ENNReal.ofReal_mul (mul_nonneg (hw _) (hw _)),
        ENNReal.ofReal_mul (hw (1,2))]
    _ ≤ D * ((ENNReal.ofReal 8 * ENNReal.ofReal (K ^ (-1 : ℝ))) ^ 3) := by
      rw [pow_succ, pow_two]
      exact mul_le_mul_right (mul_le_mul' (mul_le_mul' (triangleScale_inv K hK0 _ h01)
        (triangleScale_inv K hK0 _ h12)) (triangleScale_inv K hK0 _ h02)) _
    _ = _ := by rw [mul_pow, hpow, mul_assoc]

/-- Complete daughter bound on an active triangle, with no
marking imposed on the three active edges. This integrates
over the full four-group Haar space. -/
theorem coherentDaughter_triangle_full_shell (γ : ℝ) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ (K : ℝ), 1 ≤ K → ∀ data : DaughterData,
      (∀ i j : Fin 3, i ≠ j →
        let e := sortedGroupSlot i.castSucc j.castSucc
        0 < data.doubledSpin e ∧ K ≤ (data.doubledSpin e : ℝ) + 2 ∧
          data.phaseLabel e = γ * (data.doubledSpin e : ℝ) / 2) →
      (∫⁻ y, ENNReal.ofReal ‖coherentDaughterIntegrand data y‖ ∂daughterGroupVolume) ≤
        C * ENNReal.ofReal (K ^ (-3 : ℝ)) := by
  obtain ⟨S, hS, hs⟩ := coherentDaughter_shortTriangle_shell γ
  obtain ⟨L, hL, hl⟩ := triangleLongShell
  obtain ⟨B, hB, hb⟩ := mixedTriangle_all_pairs_shell γ
  let I := Fin 3 × Fin 3 × Fin 3
  let R := Real.log 24
  let U (i : I) : Set (Fin 4 → LorentzSpin) :=
    if i.1 ≠ i.2.1 ∧ i.1 ≠ i.2.2 ∧ i.2.1 ≠ i.2.2 then
      mixedTriangleSectorAt R i.1.castSucc i.2.1.castSucc i.2.2.castSucc
    else ∅
  let C := S + L + Fintype.card I • B
  have hC : C < ⊤ := by
    dsimp only [C]
    rw [nsmul_eq_mul]
    exact ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr ⟨hS,hL⟩,
      ENNReal.mul_lt_top (ENNReal.natCast_lt_top _) hB⟩
  refine ⟨C,hC,?_⟩
  intro K hK data hdata
  let f (y : Fin 4 → LorentzSpin) := ENNReal.ofReal ‖coherentDaughterIntegrand data y‖
  let P := ENNReal.ofReal (K ^ (-3 : ℝ))
  let T := triangleShortPathSector R
  let A := triangleLongSelection.groupSector
  have hK0 : 0 < K := by linarith
  have h01 : 0 < data.doubledSpin (1,2) ∧ K ≤ (data.doubledSpin (1,2) : ℝ) + 2 ∧
      data.phaseLabel (1,2) = γ * (data.doubledSpin (1,2) : ℝ) / 2 := hdata 0 1 (by decide)
  have h12 : 0 < data.doubledSpin (2,3) ∧ K ≤ (data.doubledSpin (2,3) : ℝ) + 2 ∧
      data.phaseLabel (2,3) = γ * (data.doubledSpin (2,3) : ℝ) / 2 := hdata 1 2 (by decide)
  have h02 : K ≤ (data.doubledSpin (1,3) : ℝ) + 2 := (hdata 0 2 (by decide)).2.1
  have hShort : (∫⁻ y in T, f y ∂daughterGroupVolume) ≤ S * P := by
    have h := hs K hK0 data
      (by intro i; fin_cases i; exact h01.1; exact h12.1)
      (by intro i; fin_cases i; exact h01.2.1; exact h12.2.1)
      (by intro i; fin_cases i; exact h01.2.2; exact h12.2.2)
    exact h.trans (mul_le_mul_right (ENNReal.ofReal_le_ofReal
      (Real.rpow_le_rpow_of_exponent_le hK (by norm_num))) _)
  have hLong : (∫⁻ y in A, f y ∂daughterGroupVolume) ≤ L * P :=
    hl K hK data h01.2.1 h12.2.1 h02
  have hMixed (i : I) : (∫⁻ y in U i, f y ∂daughterGroupVolume) ≤ B * P := by
    by_cases hne : i.1 ≠ i.2.1 ∧ i.1 ≠ i.2.2 ∧ i.2.1 ≠ i.2.2
    · rw [show U i = mixedTriangleSectorAt R i.1.castSucc i.2.1.castSucc i.2.2.castSucc
          from if_pos hne]
      have h1 := hdata i.1 i.2.1 hne.1
      have h2 := hdata i.2.1 i.2.2 hne.2.2
      exact hb K hK _ _ _ hne.1 hne.2.1 hne.2.2 data h2.1 h2.2.2 h1.2.1 h2.2.1
    · simp [U, hne]
  have hcover : T ∪ A ∪ (⋃ i : I, U i) = univ := by
    apply eq_univ_of_forall
    intro x
    rcases triangleMarking_cover x with ht | hl | ⟨i,j,k,hij,hik,hjk,hm⟩
    · exact Or.inl (Or.inl ht)
    · exact Or.inl (Or.inr hl)
    · apply Or.inr
      apply mem_iUnion.mpr
      exact ⟨(i,j,k), by simpa only [U, if_pos (And.intro hij (And.intro hik hjk))] using hm⟩
  change (∫⁻ y, f y ∂daughterGroupVolume) ≤ C * P
  rw [← Measure.restrict_univ (μ := daughterGroupVolume), ← hcover]
  calc
    _ ≤ (∫⁻ y in T ∪ A, f y ∂daughterGroupVolume) +
          ∫⁻ y in (⋃ i : I, U i), f y ∂daughterGroupVolume :=
      lintegral_union_le f _ _
    _ ≤ ((∫⁻ y in T, f y ∂daughterGroupVolume) + ∫⁻ y in A, f y ∂daughterGroupVolume) +
          ∑ i : I, ∫⁻ y in U i, f y ∂daughterGroupVolume := by
      refine add_le_add (lintegral_union_le f T A) ?_
      simpa only [tsum_fintype] using lintegral_iUnion_le (μ := daughterGroupVolume) U f
    _ ≤ (S * P + L * P) + ∑ _i : I, B * P :=
      add_le_add (add_le_add hShort hLong) (Finset.sum_le_sum fun i _ => hMixed i)
    _ = _ := by
      dsimp only [C]
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, add_mul, mul_assoc]

end SpinSummability.GrowingCut
