import GrowingCutMagneticWedge
import GrowingCutGluing

/-! Exact finite magnetic expansion of the physical daughter after
Lorentz integration. Integrate each basis coefficient absolutely. -/
namespace SpinSummability.GrowingCut
open MeasureTheory
open scoped Matrix

abbrev DaughterWedge := ↥daughterSlots

abbrev DaughterMagneticIndex (n : DaughterSlot → ℕ) :=
  (e : DaughterWedge) → Fin (n e.val+1) × Fin (n e.val+1)

noncomputable def magneticDaughterIntegrand (n : DaughterSlot → ℕ) (ρ : DaughterSlot → ℝ)
    (v : DaughterMagneticIndex n) (x : Fin 4 → LorentzSpin) : ℂ :=
  ∏ e : DaughterWedge, lorentzOutwardWedge (n e.val) (ρ e.val)
    ((daughterPosition x e.val.1)⁻¹ * daughterPosition x e.val.2) (v e).1 (v e).2

noncomputable def magneticDaughterAmplitude (n : DaughterSlot → ℕ) (ρ : DaughterSlot → ℝ)
    (v : DaughterMagneticIndex n) : ℂ :=
  ∫ x, magneticDaughterIntegrand n ρ v x ∂daughterGroupVolume

theorem magneticDaughterIntegrand_measurable (n : DaughterSlot → ℕ) (ρ : DaughterSlot → ℝ)
    (v : DaughterMagneticIndex n) : Measurable (magneticDaughterIntegrand n ρ v) := by
  unfold magneticDaughterIntegrand
  exact Finset.measurable_prod _ fun e _ =>
    (lorentzOutwardWedge_measurable (n e.val) (ρ e.val) (v e).1 (v e).2).comp
      ((daughterPosition_measurable e.val.1).inv.mul (daughterPosition_measurable e.val.2))

theorem magneticDaughterIntegrand_radial (n : DaughterSlot → ℕ) (ρ : DaughterSlot → ℝ)
    (v : DaughterMagneticIndex n) {a : ℝ} (ha : 0 ≤ a) (ha' : a < 1) (x : Fin 4 → LorentzSpin) :
    ‖magneticDaughterIntegrand n ρ v x‖ ≤
      physicalWedgeRadialConstant a^10 * physicalDaughterRadial a x := by
  let d i j := relativeRapidity (daughterPosition x i) (daughterPosition x j)
  unfold magneticDaughterIntegrand
  rw [norm_prod]
  calc
    _ ≤ ∏ e : DaughterWedge, physicalWedgeRadialConstant a * Real.exp (-a*d e.val.1 e.val.2) := by
      apply Finset.prod_le_prod (fun _ _ => norm_nonneg _)
      intro e _
      exact lorentzOutwardWedge_radial _ _ _ ha ha' _ _
    _ = _ := by
      rw [Finset.prod_coe_sort (f := fun e : DaughterSlot =>
        physicalWedgeRadialConstant a * Real.exp (-a*d e.1 e.2)),
        Finset.prod_mul_distrib, Finset.prod_const, daughterSlots_card, ← Real.exp_sum]
      unfold physicalDaughterRadial completeRadialKernel
      congr 2
      rw [← Finset.mul_sum, ← daughterSlots_twice_sum d
        (fun i j => relativeRapidity_symm _ _) (fun i => relativeRapidity_self _)]
      ring

theorem magneticDaughterIntegrand_integrable (n : DaughterSlot → ℕ) (ρ : DaughterSlot → ℝ)
    (v : DaughterMagneticIndex n) :
    Integrable (magneticDaughterIntegrand n ρ v) daughterGroupVolume := by
  let a : ℝ := 9/10
  have hr := lorentz_gaugeFixed_radial_integrable lorentzChartHaar a
    (lorentzAnyHaar_origin_integrable lorentzChartHaar (5*a/2) (by norm_num [a]))
  refine (hr.const_mul (physicalWedgeRadialConstant a^10)).mono'
    (magneticDaughterIntegrand_measurable n ρ v).aestronglyMeasurable ?_
  exact ae_of_all _ fun x => magneticDaughterIntegrand_radial n ρ v
    (by norm_num [a]) (by norm_num [a]) x

noncomputable def daughterMagneticRayProduct (n : DaughterSlot → ℕ)
    (z : DaughterSlot → Spinor) (v : DaughterMagneticIndex n) : ℂ :=
  ∏ e : DaughterWedge, magneticKet (n e.val) (z e.val) (v e).1 *
    magneticKet (n e.val) (z (e.val.2,e.val.1)) (v e).2

/-- The wired physical daughter agrees exactly with the sum of
its magnetic coefficients times the outward coherent components. -/
theorem refinementDaughter_magnetic_expansion (b : RefinementData) (d : OldVertex) (z : SharedRays) :
    let n := refinementSlotSpin b d
    let ρ (e : DaughterSlot) := b.gamma*(n e : ℝ)/2
    coherentDaughterAmplitude lorentzChartHaar (refinementDaughter b d z) =
      ∑ v : DaughterMagneticIndex n, magneticDaughterAmplitude n ρ v *
        daughterMagneticRayProduct n (refinementOutward b d z) v := by
  intro n ρ
  let u := refinementOutward b d z
  have h (x : Fin 4 → LorentzSpin) :
      coherentDaughterIntegrand (refinementDaughter b d z) x =
        ∑ v : DaughterMagneticIndex n, magneticDaughterIntegrand n ρ v x *
          daughterMagneticRayProduct n u v := by
    let g (e : DaughterWedge) := (daughterPosition x e.val.1)⁻¹ * daughterPosition x e.val.2
    let W (e : DaughterWedge) (j : Fin (n e.val+1) × Fin (n e.val+1)) :=
      lorentzOutwardWedge (n e.val) (ρ e.val) (g e) j.1 j.2 *
        (magneticKet (n e.val) (u e.val) j.1 * magneticKet (n e.val) (u (e.val.2,e.val.1)) j.2)
    unfold coherentDaughterIntegrand
    rw [← Finset.prod_coe_sort]
    calc
      _ = ∏ e, ∑ j, W e j := by
        apply Finset.prod_congr rfl
        intro e _
        change coherentLorentzWedge (n e.val) (ρ e.val) (g e)
          (coherentSpinorDual (u (e.val.2,e.val.1))) (u e.val) = _
        rw [lorentzOutwardWedge_coherent, Fintype.sum_prod_type_right]
        simp only [W,mul_assoc]
      _ = ∑ v : DaughterMagneticIndex n, ∏ e, W e (v e) :=
        Fintype.prod_sum W
      _ = _ := by
        apply Finset.sum_congr rfl
        intro v _
        simp only [W, Finset.prod_mul_distrib, magneticDaughterIntegrand, daughterMagneticRayProduct,g]
  change (∫ x, coherentDaughterIntegrand (refinementDaughter b d z) x ∂daughterGroupVolume) = _
  simp_rw [h]
  rw [integral_finset_sum _ (fun v _ => (magneticDaughterIntegrand_integrable n ρ v).mul_const _)]
  simp_rw [integral_mul_const, magneticDaughterAmplitude]
  rfl

abbrev RefinementMagneticIndex (b : RefinementData) :=
  (d : OldVertex) → DaughterMagneticIndex (refinementSlotSpin b d)

noncomputable def magneticRefinementDaughterProduct (b : RefinementData)
    (v : RefinementMagneticIndex b) : ℂ :=
  ∏ d : OldVertex, magneticDaughterAmplitude (refinementSlotSpin b d)
    (fun e => b.gamma*(refinementSlotSpin b d e : ℝ)/2) (v d)

noncomputable def magneticRefinementRayProduct (b : RefinementData)
    (v : RefinementMagneticIndex b) (z : SharedRays) : ℂ :=
  ∏ d : OldVertex, daughterMagneticRayProduct (refinementSlotSpin b d) (refinementOutward b d z) (v d)

private theorem magneticKet_entry_norm_le_one (n : ℕ) (z : Spinor) (hz : spinorSize z = 1)
    (i : Fin (n+1)) : ‖magneticKet n z i‖ ≤ 1 := by
  have h := magneticKet_norm_unit n z hz
  unfold magneticVectorNorm at h
  have he : (∑ j, ‖magneticKet n z j‖^2) = 1 := by
    have h' := congrArg (fun x : ℝ => x^2) h
    simpa only [Real.sq_sqrt (Finset.sum_nonneg fun j _ => sq_nonneg ‖magneticKet n z j‖), one_pow] using h'
  have hi := Finset.single_le_sum (fun j _ => sq_nonneg ‖magneticKet n z j‖) (Finset.mem_univ i)
  rw [he] at hi
  nlinarith [norm_nonneg (magneticKet n z i)]

theorem magneticRefinementRayProduct_norm_le_one (b : RefinementData)
    (v : RefinementMagneticIndex b) (z : SharedRays) :
    ‖magneticRefinementRayProduct b v z‖ ≤ 1 := by
  unfold magneticRefinementRayProduct
  rw [norm_prod]
  apply Finset.prod_le_one (fun _ _ => norm_nonneg _)
  intro d _
  unfold daughterMagneticRayProduct
  rw [norm_prod]
  apply Finset.prod_le_one (fun _ _ => norm_nonneg _)
  intro e _
  rw [norm_mul]
  exact mul_le_one₀ (magneticKet_entry_norm_le_one _ _ (refinementOutward_unit b d z _) _)
    (norm_nonneg _) (magneticKet_entry_norm_le_one _ _ (refinementOutward_unit b d z _) _)

theorem magneticRefinementRayProduct_measurable (b : RefinementData)
    (v : RefinementMagneticIndex b) : Measurable (magneticRefinementRayProduct b v) := by
  have h (n : ℕ) (j : Fin (n+1)) : Measurable (fun z : Spinor => magneticKet n z j) := by
    refine Continuous.measurable ?_
    unfold magneticKet coherentComponents spinorMonomial
    fun_prop
  unfold magneticRefinementRayProduct daughterMagneticRayProduct
  exact Finset.measurable_prod _ fun d _ => Finset.measurable_prod _ fun e _ =>
    ((h _ _).comp (refinementOutward_measurable b d e.val)).mul
      ((h _ _).comp (refinementOutward_measurable b d (e.val.2,e.val.1)))

theorem magneticRefinementRayProduct_integrable (b : RefinementData)
    (v : RefinementMagneticIndex b) :
    Integrable (magneticRefinementRayProduct b v) refinementRayMeasure := by
  letI : IsProbabilityMeasure refinementRayMeasure :=
    inferInstanceAs (IsProbabilityMeasure (Measure.pi (fun _ : SharedRayAddress => spinRayProb)))
  exact (integrable_const (1:ℝ)).mono' (magneticRefinementRayProduct_measurable b v).aestronglyMeasurable
    (ae_of_all _ (magneticRefinementRayProduct_norm_le_one b v))

/-- The physical Haar integrations can be done in the magnetic
basis first. The remaining integrals are only over the shared
coherent ray labels, with no dependence of a basis amplitude
on those labels. -/
theorem coherentRefinementCoefficient_magnetic_expansion (b : RefinementData) :
    coherentRefinementCoefficient b =
      (refinementDimension b : ℂ) *
        ∑ v : RefinementMagneticIndex b, magneticRefinementDaughterProduct b v *
          ∫ z, magneticRefinementRayProduct b v z ∂refinementRayMeasure := by
  have he (z : SharedRays) :
      refinementRayIntegrand b z = ∑ v : RefinementMagneticIndex b,
        magneticRefinementDaughterProduct b v * magneticRefinementRayProduct b v z := by
    unfold refinementRayIntegrand
    simp_rw [refinementDaughter_magnetic_expansion]
    rw [Fintype.prod_sum]
    apply Finset.sum_congr rfl
    intro v _
    simp only [Finset.prod_mul_distrib, magneticRefinementDaughterProduct, magneticRefinementRayProduct]
  unfold coherentRefinementCoefficient
  simp_rw [he]
  rw [integral_finset_sum _ (fun v _ => (magneticRefinementRayProduct_integrable b v).const_mul _)]
  simp_rw [integral_const_mul]

theorem magneticKet_undual_entry (n : ℕ) (u : Spinor) (j : Fin (n+1)) :
    magneticKet n (coherentSpinorUndual u) j =
      (-1:ℂ)^j.rev.val * star (magneticKet n u j.rev) := by
  have h := congrFun (magneticKet_dual n (coherentSpinorUndual u)) j.rev
  rw [coherentSpinorDual_undual] at h
  simp only [magneticKetDual,Fin.rev_rev] at h
  have hh := congrArg (star : ℂ → ℂ) h
  simp only [StarMul.star_mul, star_pow, star_neg, star_one, star_star] at hh
  have hsq : ((-1:ℂ)^j.rev.val)^2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  calc
    _ = ((-1:ℂ)^j.rev.val)^2 * magneticKet n (coherentSpinorUndual u) j := by rw [hsq,one_mul]
    _ = _ := by
      calc
        _ = (-1:ℂ)^j.rev.val * (magneticKet n (coherentSpinorUndual u) j * (-1:ℂ)^j.rev.val) := by ring
        _ = _ := by rw [hh]

/-- Resolving a single physical shared leg in opposite orientations
gives the signed magnetic evaluation pairing. -/
theorem coherentResolution_oriented_leg (n : ℕ) (i j : Fin (n+1)) :
    (∫ z, (↑(n+1 : ℕ) : ℂ) * magneticRayKet n z i *
      magneticKet n (coherentSpinorUndual (spinRayUnitSection z)) j ∂spinRayProb) =
      if j.rev = i then (-1:ℂ)^j.rev.val else 0 := by
  have h (z : SpinRay) : (↑(n+1 : ℕ) : ℂ) * magneticRayKet n z i *
      magneticKet n (coherentSpinorUndual (spinRayUnitSection z)) j =
      (-1:ℂ)^j.rev.val * coherentResolutionEntry n j.rev i z := by
    rw [magneticKet_undual_entry]
    unfold coherentResolutionEntry magneticRayKet magneticKet
    ring
  simp_rw [h]
  rw [integral_const_mul, coherentResolution_one_leg]
  split <;> simp

end SpinSummability.GrowingCut
