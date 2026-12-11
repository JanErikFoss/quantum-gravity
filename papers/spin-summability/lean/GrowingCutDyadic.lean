import GrowingCutOldLabels
import LocalToGlobal

/-! Dyadic summability at the two growing-cut width exponents. -/
namespace SpinSummability.GrowingCut
open Filter

noncomputable def cutShellExponent (s : ℕ) (η : ℝ) : ℝ :=
  1-(s : ℝ)/2+η*(9+(5/2)*(10-(s : ℝ)))

theorem cutShellExponent_four (η : ℝ) : cutShellExponent 4 η = -1+24*η := by
  unfold cutShellExponent
  norm_num <;> ring

theorem cutShellExponent_six (η : ℝ) : cutShellExponent 6 η = -2+19*η := by
  unfold cutShellExponent
  norm_num <;> ring

noncomputable def growingDyadicWidth (C η : ℝ) (m : ℕ) : ℕ :=
  ⌊C*(1+2*(((2:ℕ)^m : ℕ) : ℝ))^η⌋₊

private theorem dyadicWidth_le (C η : ℝ) (hC : 0 ≤ C) (hη : 0 ≤ η) (m : ℕ) :
    (growingDyadicWidth C η m : ℝ)+1 ≤
      (C*(3:ℝ)^η+1)*((((2:ℕ)^m : ℕ) : ℝ)^η) := by
  let K := (((2:ℕ)^m : ℕ) : ℝ)
  have hK : 1 ≤ K := by
    change (1:ℝ) ≤ (((2:ℕ)^m : ℕ):ℝ)
    exact_mod_cast (one_le_pow₀ (by decide : 1 ≤ (2:ℕ)) (n := m))
  have hg : (growingDyadicWidth C η m : ℝ) ≤ C*(1+2*K)^η :=
    Nat.floor_le (by positivity)
  have hh : C*(1+2*K)^η ≤ C*(3*K)^η :=
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) (by linarith) hη) hC
  rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 3) (by linarith)] at hh
  have hk : 1 ≤ K^η := by
    simpa only [Real.one_rpow] using Real.rpow_le_rpow (by norm_num : (0:ℝ) ≤ 1) hK hη
  linarith

private theorem growingWidth_eventually_small (C η : ℝ) (B : ℕ)
    (hC : 0 ≤ C) (hη : 0 ≤ η) (hη₁ : η < 1) :
    ∀ᶠ m : ℕ in atTop, 4*(growingDyadicWidth C η m + B) ≤ (2:ℕ)^m := by
  let D := C*(3:ℝ)^η+1
  let F := 4*(D+(B:ℝ))
  have hF : 0 < F := by dsimp [F,D]; positivity
  have hR₀ : 0 < (2:ℝ)^(η-1) := by positivity
  have hR₁ : (2:ℝ)^(η-1) < 1 := by
    rw [← Real.rpow_zero (2:ℝ)]
    exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
  have hrs := (tendsto_pow_atTop_nhds_zero_of_lt_one hR₀.le hR₁).eventually
    (gt_mem_nhds (show 0 < 1/F by positivity))
  filter_upwards [hrs] with m hm
  let K := (((2:ℕ)^m : ℕ) : ℝ)
  have hK : 0 < K := by positivity
  have hK₁ : 1 ≤ K := by
    change (1:ℝ) ≤ (((2:ℕ)^m : ℕ):ℝ)
    exact_mod_cast (one_le_pow₀ (by decide : 1 ≤ (2:ℕ)) (n := m))
  have hp : K^(η-1) = ((2:ℝ)^(η-1))^m := by
    dsimp [K]
    rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2),
      mul_comm, Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)]
  have hm' : F*K^(η-1) ≤ 1 := by
    rw [hp]
    exact (mul_le_mul_of_nonneg_left hm.le hF.le).trans_eq (by field_simp)
  have hf : F*K^η ≤ K := by
    have he := mul_le_mul_of_nonneg_right hm' hK.le
    rw [mul_assoc, ← Real.rpow_add_one hK.ne', show η-1+1=η by ring, one_mul] at he
    exact he
  have hw := dyadicWidth_le C η hC hη m
  have hpow : 1 ≤ K^η := by
    simpa only [Real.one_rpow] using Real.rpow_le_rpow (by norm_num : (0:ℝ) ≤ 1) hK₁ hη
  have hB := mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg B : 0 ≤ (B:ℝ))
  have hg : 4*((growingDyadicWidth C η m : ℝ)+B) ≤ K := by
    change (growingDyadicWidth C η m : ℝ)+1 ≤ D*K^η at hw
    dsimp [F] at hf
    linarith
  change _ ≤ (((2:ℕ)^m : ℕ):ℝ) at hg
  exact_mod_cast hg

private theorem scaled_rpow_nat (D K η r : ℝ) (s : ℕ) (hD : 0 ≤ D) (hK : 0 ≤ K) :
    (((D*K^η)^r)^s) = (D^r)^s * K^(η*r*(s:ℝ)) := by
  rw [Real.mul_rpow hD (Real.rpow_nonneg hK _), mul_pow,
    ← Real.rpow_mul hK, ← Real.rpow_mul_natCast hK]

private theorem sqrt_exp_neg_le_dyadic (m : ℕ) :
    Real.sqrt (Real.exp (-(120*(1+(m:ℝ))))) ≤ ((((2:ℕ)^m : ℕ) : ℝ)^(-60:ℝ)) := by
  have hl : Real.log 2 ≤ 1 := by
    simpa only [show (2:ℝ)-1=1 by norm_num] using
      Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
  have hm : 0 ≤ (m : ℝ) := Nat.cast_nonneg _
  rw [Real.sqrt_eq_rpow, ← Real.exp_mul,
    Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2),
    Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 2)]
  apply Real.exp_le_exp.mpr
  nlinarith [mul_nonneg hm (sub_nonneg.mpr hl)]

/-- Algebra of the two terms of the finite-shell estimate. A
negative retained exponent is exactly the growing-tube criterion. -/
theorem cutShellExponent_ranges {s : ℕ} {η : ℝ}
    (h : (s = 4 ∧ η < 1/24) ∨ (s = 6 ∧ η < 2/19)) :
    cutShellExponent s η < 0 := by
  rcases h with ⟨rfl,h⟩ | ⟨rfl,h⟩ <;> unfold cutShellExponent <;> norm_num <;> linarith

set_option maxHeartbeats 650000 in
/-- Uniform summable majorants for the admissible widened dyadic
shells. The widened integer shell contains every spin assignment
in the paper's max-dependent tube. -/
theorem growingDyadic_majorant (b : RefinementData) (cut : Cut) (B : ℕ)
    (hB : ∀ t, b.oldSpin t ≤ B) (U η : ℝ) (hU : 0 ≤ U) (hη : 0 ≤ η)
    (hs : ((crossingEdges cut).card = 4 ∧ η < 1/24) ∨
      ((crossingEdges cut).card = 6 ∧ η < 2/19)) :
    ∃ J E : ℝ, 0 ≤ J ∧ 0 ≤ E ∧
      ∀ᶠ m : ℕ in atTop,
        (∑ v ∈ refinementOldShell b cut (2^m) (growingDyadicWidth U η m),
          ‖coherentRefinementCoefficient (refinementWithOldLabels b (fun e => (v e).val))‖) ≤
        J * polynomialGeometric 20 ((2:ℝ)^cutShellExponent (crossingEdges cut).card η) m +
          E * ((2:ℝ)^(-10:ℝ))^m := by
  classical
  let a : ℝ := 9/10
  let s := (crossingEdges cut).card
  let D := U*(3:ℝ)^η+1
  let H := 4*(D+(B:ℝ))+1
  let A := ∏ t : SharedTetrahedron, (b.oldSpin t + 1 : ℝ)
  let V := (800*(2*(B:ℝ)^2+12)^2)^10 * (120:ℝ)^20
  let P (r : ℝ) := ((2:ℝ)^r)^s * (D^r)^(10-s)
  let R := refinementRadialConstant a
  have hR : 0 ≤ R := refinementRadialConstant_nonneg a
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hH : 0 ≤ H := by dsimp [H]; positivity
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hV : 0 ≤ V := by dsimp [V]; positivity
  have hP (r : ℝ) : 0 ≤ P r := by dsimp [P]; positivity
  have hs10 : s ≤ 10 := by rcases hs with ⟨h,_⟩ | ⟨h,_⟩ <;> dsimp [s] <;> omega
  have hη₁ : η < 1 := by rcases hs with ⟨_,h⟩ | ⟨_,h⟩ <;> linarith
  obtain ⟨C,hC,hbound⟩ := refinementOldShell_sum_le b (a := a) (by norm_num [a]) (by norm_num [a])
  let G := (2*H^9)*(C^5 * ((1/2:ℝ)^(-((3*s : ℕ) : ℝ))) * (A*V*P (5/2)))
  let E := (2*H^9)*(A*P 4*R^5)
  refine ⟨G,E,by dsimp [G]; positivity,by dsimp [E]; positivity,?_⟩
  have hlate : ∀ᶠ m : ℕ in atTop, 1 ≤ m := eventually_ge_atTop 1
  filter_upwards [growingWidth_eventually_small U η B hU hη hη₁, hlate] with m hw hml
  let Kn : ℕ := 2^m
  let K : ℝ := Kn
  let w := growingDyadicWidth U η m
  let L : ℝ := 120*(1+(m:ℝ))
  have hL : 1 ≤ L := by dsimp [L]; linarith [(Nat.cast_nonneg m : (0:ℝ) ≤ m)]
  have hKn : 2 ≤ Kn := by
    have hh := pow_le_pow_right₀ (by decide : 1 ≤ (2:ℕ)) hml
    simpa [Kn] using hh
  have hK : 0 < K := by positivity
  have hK₁ : 1 ≤ K := by change (1:ℝ) ≤ (Kn:ℝ); exact_mod_cast (show 1 ≤ Kn by omega)
  have hwidth : 4*(w+B) ≤ Kn := hw
  have hsmall : w < Kn := by omega
  have hw' : (w:ℝ)+1 ≤ D*K^η := dyadicWidth_le U η hU hη m
  have hKη : 1 ≤ K^η := by
    simpa only [Real.one_rpow] using Real.rpow_le_rpow (by norm_num : (0:ℝ) ≤ 1) hK₁ hη
  have hh : (4*(w+B)+1 : ℕ) ≤ H*K^η := by
    have hB' := mul_le_mul_of_nonneg_left hKη (Nat.cast_nonneg B : 0 ≤ (B:ℝ))
    push_cast
    unfold H
    nlinarith
  have hcount : (((2*Kn)*(4*(w+B)+1)^9 : ℕ) : ℝ) ≤ (2*H^9)*K^(1+9*η) := by
    push_cast
    change 2*K*(4*((w:ℝ)+B)+1)^9 ≤ _
    have hh' : 4*((w:ℝ)+B)+1 ≤ H*K^η := by exact_mod_cast hh
    calc
      _ ≤ 2*K*(H*K^η)^9 := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) hh' _) (by positivity)
      _ = (2*H^9)*K^(1+9*η) := by
        rw [mul_pow, ← Real.rpow_mul_natCast hK.le, Real.rpow_add hK, Real.rpow_one]
        norm_num
        ring_nf
  have hpower (r : ℝ) (hr : 0 ≤ r) :
      ((2*K)^r)^s * (((w:ℝ)+1)^r)^(10-s) ≤
        P r * K^(r*(s:ℝ) + η*r*((10-s : ℕ):ℝ)) := by
    have hpow := pow_le_pow_left₀ (Real.rpow_nonneg (by positivity : 0 ≤ (w:ℝ)+1) r)
      (Real.rpow_le_rpow (by positivity) hw' hr) (10-s)
    calc
      _ ≤ ((2*K)^r)^s * ((D*K^η)^r)^(10-s) := mul_le_mul_of_nonneg_left hpow (by positivity)
      _ = _ := by
        rw [scaled_rpow_nat D K η r _ hD hK.le, Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hK.le,
          mul_pow, ← Real.rpow_mul_natCast hK.le, Real.rpow_add hK]
        unfold P
        ring
  have hW : ((800*(2*(B:ℝ)^2+12)^2)*L^2)^10 = V*(1+(m:ℝ))^20 := by
    unfold V L
    rw [mul_pow, mul_pow, ← pow_mul, mul_pow]
    ring
  let X := C^5*((1/2:ℝ)^(-((3*s : ℕ) : ℝ)))*(A*V*P (5/2))
  have hX : 0 ≤ X := by dsimp [X]; positivity
  have hret :
      C^5*(K/2)^(-((3*s : ℕ) : ℝ)) *
        (A*((800*(2*(B:ℝ)^2+12)^2)*L^2)^10*(((2*K)^(5/2:ℝ))^s*
          (((w:ℝ)+1)^(5/2:ℝ))^(10-s)))
        ≤ X*(1+(m:ℝ))^20 *
          K^(-((3*s : ℕ):ℝ)+(5/2)*(s:ℝ)+η*(5/2)*((10-s:ℕ):ℝ)) := by
    have he : K/2 = (1/2:ℝ)*K := by ring
    rw [hW, he, Real.mul_rpow (by norm_num : (0:ℝ) ≤ 1/2) hK.le]
    calc
      _ = C^5*(((1/2:ℝ)^(-((3*s : ℕ):ℝ)))*K^(-((3*s : ℕ):ℝ))) *
          (A*(V*(1+(m:ℝ))^20)*(((2*K)^(5/2:ℝ))^s*(((w:ℝ)+1)^(5/2:ℝ))^(10-s))) := by ac_rfl
      _ ≤ C^5*(((1/2:ℝ)^(-((3*s : ℕ):ℝ)))*K^(-((3*s : ℕ):ℝ))) *
          (A*(V*(1+(m:ℝ))^20)*(P (5/2)*K^((5/2)*(s:ℝ)+η*(5/2)*((10-s:ℕ):ℝ)))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hpower (5/2) (by norm_num))
          (by positivity)) (by positivity)
      _ = _ := by
        rw [show -((3*s : ℕ):ℝ)+(5/2)*(s:ℝ)+η*(5/2)*((10-s:ℕ):ℝ) =
          -((3*s : ℕ):ℝ) + ((5/2)*(s:ℝ)+η*(5/2)*((10-s:ℕ):ℝ)) by ring,
          Real.rpow_add hK (-((3*s : ℕ):ℝ)) ((5/2)*(s:ℝ)+η*(5/2)*((10-s:ℕ):ℝ))]
        unfold X
        ac_rfl
  have h4 : (4:ℝ)*(s:ℝ)+η*4*((10-s:ℕ):ℝ) ≤ 40 := by
    rw [Nat.cast_sub hs10]
    have hsR : (s:ℝ) ≤ 10 := by exact_mod_cast hs10
    change (4:ℝ)*(s:ℝ)+η*4*(10-(s:ℝ)) ≤ 40
    have hmul := mul_le_mul_of_nonneg_right hη₁.le (show 0 ≤ 4*(10-(s:ℝ)) by linarith only [hsR])
    nlinarith only [hmul]
  have htail : A*(((2*K)^((4:ℕ):ℝ))^s * (((w:ℝ)+1)^((4:ℕ):ℝ))^(10-s)) *
      (R^5 * Real.sqrt (Real.exp (-L))) ≤ (A*P 4*R^5)*K^((-20):ℝ) := by
    have hpow := (hpower 4 (by norm_num)).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hK₁ h4) (hP 4))
    calc
      _ ≤ (A*(P 4*K^(40:ℝ)))*(R^5*K^(-60:ℝ)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hpow hA)
          (mul_le_mul_of_nonneg_left (sqrt_exp_neg_le_dyadic m) (by positivity))
          (by positivity) (by positivity)
      _ = _ := by
        rw [show (-20:ℝ)=40+(-60) by norm_num, Real.rpow_add hK 40 (-60)]
        ac_rfl
  have hterm := hbound cut Kn w B L hB hsmall hwidth hKn hL
  refine hterm.trans ?_
  have hn : 0 ≤ C^5*(K/2)^(-((3*s : ℕ) : ℝ)) *
        (A*((800*(2*(B:ℝ)^2+12)^2)*L^2)^10*(((2*K)^(5/2:ℝ))^s*
          (((w:ℝ)+1)^(5/2:ℝ))^(10-s))) +
        A*(((2*K)^((4:ℕ):ℝ))^s * (((w:ℝ)+1)^((4:ℕ):ℝ))^(10-s)) *
          (R^5 * Real.sqrt (Real.exp (-L))) := by positivity
  have hm := mul_le_mul hcount (add_le_add hret htail) hn
    (by positivity : 0 ≤ (2*H^9)*K^(1+9*η))
  refine hm.trans ?_
  rw [mul_add]
  apply add_le_add
  · have hexp : (1+9*η)+(-((3*s:ℕ):ℝ)+(5/2)*(s:ℝ)+η*(5/2)*((10-s:ℕ):ℝ)) =
        cutShellExponent s η := by
      unfold cutShellExponent
      rw [Nat.cast_sub hs10]
      push_cast
      ring
    have hKpow : ∀ r : ℝ, K^r = ((2:ℝ)^r)^m := by
      intro r
      dsimp [K,Kn]
      rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2),
        mul_comm, Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)]
    apply le_of_eq
    unfold polynomialGeometric G X
    rw [← hKpow, ← hexp, Real.rpow_add hK (1+9*η)]
    ac_rfl
  · have he : K^((1+9*η)+(-20)) ≤ ((2:ℝ)^(-10:ℝ))^m := by
      calc
        _ ≤ K^(-10:ℝ) := Real.rpow_le_rpow_of_exponent_le hK₁ (by linarith only [hη₁])
        _ = _ := by
          dsimp [K,Kn]
          rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2),
            mul_comm, Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)]
    calc
      _ = E*K^((1+9*η)+(-20)) := by rw [Real.rpow_add hK (1+9*η) (-20)]; unfold E; ac_rfl
      _ ≤ _ := mul_le_mul_of_nonneg_left he (by dsimp [E]; positivity)

theorem summable_growingDyadic_shells (b : RefinementData) (cut : Cut) (B : ℕ)
    (hB : ∀ t, b.oldSpin t ≤ B) (U η : ℝ) (hU : 0 ≤ U) (hη : 0 ≤ η)
    (hs : ((crossingEdges cut).card = 4 ∧ η < 1/24) ∨
      ((crossingEdges cut).card = 6 ∧ η < 2/19)) :
    Summable (fun m : ℕ => ∑ v ∈ refinementOldShell b cut (2^m) (growingDyadicWidth U η m),
      ‖coherentRefinementCoefficient (refinementWithOldLabels b (fun e => (v e).val))‖) := by
  obtain ⟨J,E,hJ,hE,h⟩ := growingDyadic_majorant b cut B hB U η hU hη hs
  let r := (2:ℝ)^cutShellExponent (crossingEdges cut).card η
  have hr : 0 < r := by dsimp [r]; positivity
  have hr₁ : r < 1 := by
    unfold r
    rw [← Real.rpow_zero (2:ℝ)]
    exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (cutShellExponent_ranges hs)
  have ht : (2:ℝ)^(-10:ℝ) < 1 := by
    rw [← Real.rpow_zero (2:ℝ)]
    exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by norm_num)
  have hg := ((summable_polynomialGeometric 20 hr hr₁).mul_left J).add
    ((summable_geometric_of_lt_one (by positivity) ht).mul_left E)
  obtain ⟨N,hN⟩ := eventually_atTop.1 h
  apply (summable_nat_add_iff N).1
  apply ((summable_nat_add_iff N).mpr hg).of_nonneg_of_le
  · intro k
    exact Finset.sum_nonneg fun _ _ => norm_nonneg _
  · intro k
    exact hN _ (by omega)

end SpinSummability.GrowingCut
