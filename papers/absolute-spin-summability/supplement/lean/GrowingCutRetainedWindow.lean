import GrowingCutRayBandVolume
import GrowingCutRareMagnetic

/-! The single-tetrahedron retained/rejected partition, including zero
labels. The width exponent uses only the smallest internal spin. -/
namespace SpinSummability.GrowingCut
open MeasureTheory Set
open scoped ENNReal Matrix

def retainedInternalLegs : Finset (Fin 4) := {0,1,2}

theorem retainedInternalLegs_sum {E : Type*} [AddCommMonoid E] (f : Fin 4 → E) :
    ∑ i ∈ retainedInternalLegs, f i = f 0 + (f 1 + f 2) := by
  unfold retainedInternalLegs
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]

theorem retainedInternalLegs_compl : (Finset.univ : Finset (Fin 4)) \ retainedInternalLegs = {3} := by
  decide

noncomputable def tetraClosureRadius (n : Fin 4 → ℕ) (L : ℝ) : ℝ :=
  (n 3 : ℝ) + Real.sqrt (2 * partialMagneticCount n retainedInternalLegs * L)

noncomputable def tetraDeficitRadius (n : Fin 4 → ℕ) (L : ℝ) : ℝ :=
  let a := (n 0 : ℝ)
  let c := (n 2 : ℝ)
  let τ := tetraClosureRadius n L
  (n 3 : ℝ) + τ^2/a + 4*(Real.sqrt ((c + τ^2/(2*a))*L) + L)

noncomputable def tetraRetainedWindow (n : Fin 4 → ℕ) (L : ℝ) : Set ThreeCoherentRays :=
  let a := (n 0 : ℝ)
  let b := (n 1 : ℝ)
  let c := (n 2 : ℝ)
  let τ := tetraClosureRadius n L
  let δ := tetraDeficitRadius n L
  if 0 < n 0 ∧ τ ≤ a/2 then
    if n 2 = 0 then rayClosureWindow a b c τ
    else rayClosureBand a b c τ (b+c-a-δ) (b+c-a+δ)
  else univ

theorem tetraRetainedWindow_measurable (n : Fin 4 → ℕ) (L : ℝ) :
    MeasurableSet (tetraRetainedWindow n L) := by
  unfold tetraRetainedWindow
  dsimp only
  split
  · split
    · exact rayClosureWindow_measurable _ _ _ _
    · exact rayClosureBand_measurable _ _ _ _ _ _
  · exact MeasurableSet.univ

noncomputable def tetraInternalRays (z : Fin 4 → Spinor) : ThreeCoherentRays :=
  ⟨spinorRay (z 0), spinorRay (z 1), spinorRay (z 2)⟩

/-- Every omitted ray tuple has an exponentially small physical
projector norm, uniformly in the fourth unit ray. -/
theorem tetraRetainedWindow_projector_rejection (n : Fin 4 → ℕ) (z : Fin 4 → Spinor)
    (hz : ∀ i, spinorSize (z i) = 1) {L : ℝ} (hL : 0 < L)
    (hout : tetraInternalRays z ∉ tetraRetainedWindow n L) :
    (magneticTensorNorm n (physicalInvariantProjector n *ᵥ
      tensorLegKet n (fun i => magneticKet (n i) (z i))))^2 ≤ Real.exp (-L) := by
  let a := (n 0 : ℝ)
  let b := (n 1 : ℝ)
  let c := (n 2 : ℝ)
  let τ := tetraClosureRadius n L
  let δ := tetraDeficitRadius n L
  let R := ‖magneticClosureVector n retainedInternalLegs z‖
  have he : ‖rayClosureVector a b c (tetraInternalRays z)‖ = R := by
    unfold R magneticClosureVector
    rw [retainedInternalLegs_sum]
    change ‖a • rayBloch (spinorRay (z 0)) + b • rayBloch (spinorRay (z 1)) +
      c • rayBloch (spinorRay (z 2))‖ = _
    rw [rayBloch_spinorRay _ (hz 0), rayBloch_spinorRay _ (hz 1),
      rayBloch_spinorRay _ (hz 2), add_assoc]
  have hm : (∑ i ∈ Finset.univ \ retainedInternalLegs, (n i : ℝ)) = n 3 := by
    rw [retainedInternalLegs_compl, Finset.sum_singleton]
  have hcase : 0 < n 0 ∧ τ ≤ a/2 := by
    by_contra hn
    apply hout
    change _ ∈ (if 0 < n 0 ∧ τ ≤ a/2 then
      if n 2 = 0 then rayClosureWindow a b c τ
      else rayClosureBand a b c τ (b+c-a-δ) (b+c-a+δ) else univ)
    rw [if_neg hn]
    exact mem_univ _
  by_cases hclose : R ≤ τ
  · have hclose' : tetraInternalRays z ∈ rayClosureWindow a b c τ := by
      change ‖rayClosureVector a b c (tetraInternalRays z)‖ ≤ τ
      rwa [he]
    have hband : pairDeficit b c (tetraInternalRays z).2 ∉ Icc (b+c-a-δ) (b+c-a+δ) := by
      intro hx
      apply hout
      change _ ∈ (if 0 < n 0 ∧ τ ≤ a/2 then
        if n 2 = 0 then rayClosureWindow a b c τ
        else rayClosureBand a b c τ (b+c-a-δ) (b+c-a+δ) else univ)
      rw [if_pos hcase]
      split
      · exact hclose'
      · exact ⟨hclose',hx⟩
    apply physicalInvariantProjector_deficit_rejection n z hz hcase.1 hL hcase.2
    · change ‖a • spinorBloch (z 0) + (b • spinorBloch (z 1) + c • spinorBloch (z 2))‖ ≤ τ
      convert hclose using 1
      unfold R magneticClosureVector
      rw [retainedInternalLegs_sum]
    · let r := ‖b • spinorBloch (z 1) + c • spinorBloch (z 2)‖
      change δ ≤ |a-r|
      change b+c-‖b • rayBloch (spinorRay (z 1)) + c • rayBloch (spinorRay (z 2))‖ ∉ _ at hband
      rw [rayBloch_spinorRay _ (hz 1), rayBloch_spinorRay _ (hz 2)] at hband
      change ¬ (b+c-a-δ ≤ b+c-r ∧ b+c-r ≤ b+c-a+δ) at hband
      by_contra! hlt
      exact hband ⟨by linarith [(abs_lt.mp hlt).1], by linarith [(abs_lt.mp hlt).2]⟩
  · let N := partialMagneticCount n retainedInternalLegs
    have hN : 0 < N := by
      unfold N partialMagneticCount
      rw [retainedInternalLegs_sum]
      have ha : 0 < a := by change (0:ℝ) < (n 0 : ℝ); exact_mod_cast hcase.1
      positivity
    have hgap : (n 3 : ℝ) < R := by
      have hτr : τ < R := lt_of_not_ge hclose
      have hs := Real.sqrt_nonneg (2*N*L)
      change (n 3 : ℝ) + Real.sqrt (2*N*L) < R at hτr
      linarith
    refine (physicalInvariantProjector_discarded_rays_le n retainedInternalLegs z hz hN
      (by rwa [hm])).trans ?_
    apply Real.exp_le_exp.mpr
    rw [hm]
    change -(R-(n 3 : ℝ))^2/(2*N) ≤ -L
    have hdiff : Real.sqrt (2*N*L) ≤ R-(n 3 : ℝ) := by
      have hτr : τ < R := lt_of_not_ge hclose
      change (n 3 : ℝ) + Real.sqrt (2*N*L) < R at hτr
      linarith
    have hh := pow_le_pow_left₀ (Real.sqrt_nonneg _) hdiff 2
    rw [Real.sq_sqrt (by positivity)] at hh
    apply (div_le_iff₀ (by positivity : 0 < 2*N)).2
    nlinarith

set_option maxHeartbeats 600000 in
/-- The explicit boundary-dependent constant can be enlarged freely.
Here the volume always has one power of the largest dimension and
one half power of the smallest dimension in the denominator. -/
theorem tetraRetainedWindow_volume (n : Fin 4 → ℕ) {L : ℝ} (hL : 1 ≤ L)
    (hab : n 1 ≤ n 0) (hbc : n 2 ≤ n 1) :
    let D := (2 * (n 3 : ℝ)^2 + 12)*L
    threeCoherentRayMeasure (tetraRetainedWindow n L) ≤
      ENNReal.ofReal (800*D^2 / ((1+(n 0 : ℝ))*Real.sqrt (1+(n 2 : ℝ)))) := by
  intro D
  let a := (n 0 : ℝ)
  let b := (n 1 : ℝ)
  let c := (n 2 : ℝ)
  let B := (n 3 : ℝ)
  let τ := tetraClosureRadius n L
  let δ := tetraDeficitRadius n L
  let S := Real.sqrt (1+c)
  have ha : 0 ≤ a := Nat.cast_nonneg _
  have hb : 0 ≤ b := Nat.cast_nonneg _
  have hc : 0 ≤ c := Nat.cast_nonneg _
  have hB : 0 ≤ B := Nat.cast_nonneg _
  have hba : b ≤ a := by change (n 1 : ℝ) ≤ (n 0 : ℝ); exact_mod_cast hab
  have hcb : c ≤ b := by change (n 2 : ℝ) ≤ (n 1 : ℝ); exact_mod_cast hbc
  have hL₀ : 0 ≤ L := by linarith
  have hD : 1 ≤ D := by
    change 1 ≤ (2*B^2+12)*L
    nlinarith [mul_nonneg (sq_nonneg B) hL₀]
  have hLD : L ≤ D := by
    change L ≤ (2*B^2+12)*L
    nlinarith [mul_nonneg (sq_nonneg B) hL₀]
  have hBD : B ≤ D := by
    change B ≤ (2*B^2+12)*L
    have hh := mul_le_mul_of_nonneg_left hL (show 0 ≤ 2*B^2+12 by positivity)
    nlinarith [sq_nonneg (B-1)]
  have hS : 0 < S := by dsimp [S]; positivity
  have hS₂ : S^2 = 1+c := Real.sq_sqrt (by positivity)
  have hS₁ : 1 ≤ S := by nlinarith
  have hSa : S ≤ 1+a := by
    by_contra! hn
    have hh := pow_lt_pow_left₀ hn (by positivity : 0 ≤ 1+a) (by decide : 2 ≠ 0)
    nlinarith [hcb.trans hba]
  have hτ₀ : 0 ≤ τ := add_nonneg hB (Real.sqrt_nonneg _)
  have hτsq (ha₁ : 1 ≤ a) : τ^2 ≤ a*D := by
    let N := partialMagneticCount n retainedInternalLegs
    have hn : N = a + (b+c) := by unfold N partialMagneticCount; rw [retainedInternalLegs_sum]
    let T := Real.sqrt (2*N*L)
    have ht : T^2 = 2*N*L := Real.sq_sqrt (by rw [hn]; positivity)
    have haL : 1 ≤ a*L := by nlinarith [mul_nonneg (sub_nonneg.mpr ha₁) (sub_nonneg.mpr hL)]
    have hB₁ := mul_le_mul_of_nonneg_left haL (sq_nonneg B)
    have hN := mul_le_mul_of_nonneg_right (show N ≤ 3*a by rw [hn]; linarith) hL₀
    change (B+T)^2 ≤ a*((2*B^2+12)*L)
    nlinarith [sq_nonneg (B-T)]
  change _ ≤ ENNReal.ofReal (800*D^2 / ((1+a)*S))
  have hlarge : 0 < n 0 → 1 ≤ a := by
    intro h
    change (1:ℝ) ≤ (n 0 : ℝ)
    exact_mod_cast h
  change threeCoherentRayMeasure (if 0 < n 0 ∧ τ ≤ a/2 then
    if n 2 = 0 then rayClosureWindow a b c τ else rayClosureBand a b c τ (b+c-a-δ) (b+c-a+δ)
    else univ) ≤ _
  by_cases hcase : 0 < n 0 ∧ τ ≤ a/2
  · rw [if_pos hcase]
    have ha₁ := hlarge hcase.1
    have hap : 0 < a := by linarith
    have hs := hτsq ha₁
    by_cases hz : n 2 = 0
    · rw [if_pos hz]
      have hc0 : c = 0 := by simp [c,hz]
      have hS0 : S = 1 := by simp [S,hc0]
      by_cases hbl : a/2 ≤ b
      · have hbp : 0 < b := by linarith
        refine (threeCoherentRayMeasure_closureWindow_le hap hbp hc).trans ?_
        apply ENNReal.ofReal_le_ofReal
        rw [hc0, add_zero, hS0, mul_one]
        have hd : 2*a^2 ≤ 4*a*b := by nlinarith
        calc
          _ ≤ (a*D)/(2*a^2) := div_le_div₀ (by positivity) hs (by positivity) hd
          _ = D/(2*a) := by field_simp
          _ ≤ _ := by
            rw [div_le_div_iff₀ (by positivity : 0 < 2*a) (by positivity : 0 < 1+a)]
            have hh := mul_le_mul_of_nonneg_left (show 1+a ≤ 2*a by linarith) (show 0 ≤ D by linarith)
            have hh' := mul_le_mul_of_nonneg_left hD (show 0 ≤ a*D by positivity)
            nlinarith
      · have hempty : rayClosureWindow a b c τ = ∅ := by
          apply Set.eq_empty_of_forall_notMem
          intro z hz'
          change ‖a • rayBloch z.1 + b • rayBloch z.2.1 + c • rayBloch z.2.2‖ ≤ τ at hz'
          rw [hc0, zero_smul, add_zero] at hz'
          have hh := norm_sub_le (a • rayBloch z.1 + b • rayBloch z.2.1) (b • rayBloch z.2.1)
          rw [add_sub_cancel_right, norm_smul, norm_smul, rayBloch_norm, rayBloch_norm,
            mul_one, mul_one, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg ha,
            abs_of_nonneg hb] at hh
          exact hbl (by linarith [hcase.2])
        rw [hempty, measure_empty]
        exact zero_le _
    · rw [if_neg hz]
      have hc₁ : 1 ≤ c := by
        change (1:ℝ) ≤ (n 2 : ℝ)
        exact_mod_cast Nat.pos_of_ne_zero hz
      have hwt : (b+c-a+δ)-(b+c-a-δ) ≤ (20*D)*S := by
        have hτa : τ^2/a ≤ D := (div_le_iff₀ hap).2 (by linarith)
        have hτa₂ : τ^2/(2*a) ≤ D := by
          rw [show τ^2/(2*a) = (τ^2/a)/2 by ring]
          linarith
        have hcD : c + D ≤ (1+c)*D := by nlinarith [mul_nonneg hc (sub_nonneg.mpr hD)]
        have hX : (c+τ^2/(2*a))*L ≤ (D*S)^2 := by
          calc
            _ ≤ (c+D)*D := mul_le_mul (by linarith) hLD hL₀ (by positivity)
            _ ≤ ((1+c)*D)*D := mul_le_mul_of_nonneg_right hcD (by positivity)
            _ = _ := by rw [mul_pow,hS₂]; ring
        have hroot : Real.sqrt ((c+τ^2/(2*a))*L) ≤ D*S :=
          (Real.sqrt_le_iff.mpr ⟨by positivity,hX⟩)
        have hDS : D ≤ D*S := le_mul_of_one_le_right (by positivity) hS₁
        change _ ≤ _
        dsimp only [δ, tetraDeficitRadius]
        change (b+c-a+(B+τ^2/a+4*(Real.sqrt ((c+τ^2/(2*a))*L)+L))) -
          (b+c-a-(B+τ^2/a+4*(Real.sqrt ((c+τ^2/(2*a))*L)+L))) ≤ _
        linarith
      have hscale : 0 ≤ 20*D := by positivity
      have hsq : τ^2 ≤ a*(20*D) := by nlinarith [mul_nonneg ha (show 0 ≤ D by linarith)]
      refine (threeCoherentRayMeasure_closureBand_spin_le ha₁ hc₁ hcb hcase.2 hscale hsq hwt).trans ?_
      apply ENNReal.ofReal_le_ofReal
      change 2*(20*D)^2 / ((1+a)*S) ≤ 800*D^2 / ((1+a)*S)
      rw [show 2*(20*D)^2 = 800*D^2 by ring]
  · rw [if_neg hcase, measure_univ]
    have had : a ≤ 4*D := by
      by_cases h : 0 < n 0
      · have he : a/2 < τ := lt_of_not_ge fun hh => hcase ⟨h,hh⟩
        have hs := pow_lt_pow_left₀ he (by positivity : 0 ≤ a/2) (by decide : 2 ≠ 0)
        have ht := hτsq (hlarge h)
        by_contra! hh
        have hp := mul_lt_mul_of_pos_left hh (show 0 < a by linarith [hlarge h])
        nlinarith
      · have hh : n 0 = 0 := Nat.eq_zero_of_not_pos h
        simp [a,hh, show 0 ≤ D by linarith]
    have h5 : 1+a ≤ 5*D := by linarith
    have hnum : (1+a)*S ≤ 800*D^2 := by
      have hh := mul_le_mul h5 (hSa.trans h5) hS.le (show 0 ≤ 5*D by positivity)
      nlinarith [sq_nonneg D]
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal ((le_div_iff₀ (by positivity : 0 < (1+a)*S)).2 (by simpa using hnum))

/-- The local theorem in a form uniform over the fixed boundary labels. -/
theorem tetraRetainedWindow_fixed_boundary (n : Fin 4 → ℕ) {L B : ℝ} (hL : 1 ≤ L)
    (hab : n 1 ≤ n 0) (hbc : n 2 ≤ n 1) (hB : (n 3 : ℝ) ≤ B) :
    threeCoherentRayMeasure (tetraRetainedWindow n L) ≤
      ENNReal.ofReal ((800*(2*B^2+12)^2)*L^2 /
        ((1+(n 0 : ℝ))*Real.sqrt (1+(n 2 : ℝ)))) := by
  refine (tetraRetainedWindow_volume n hL hab hbc).trans ?_
  apply ENNReal.ofReal_le_ofReal
  have hBd := pow_le_pow_left₀ (Nat.cast_nonneg (n 3) : 0 ≤ (n 3 : ℝ)) hB 2
  have hD : (2*(n 3 : ℝ)^2+12)*L ≤ (2*B^2+12)*L :=
    mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have hD₂ := pow_le_pow_left₀ (by positivity : 0 ≤ (2*(n 3 : ℝ)^2+12)*L) hD 2
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [mul_pow] at hD₂
  linarith

end SpinSummability.GrowingCut
