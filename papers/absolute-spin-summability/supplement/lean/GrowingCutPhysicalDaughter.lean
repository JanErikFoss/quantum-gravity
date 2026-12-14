import GrowingCutWedgeBounded

/-! The gauge-fixed coherent daughter uses the ten normalized physical
wedge integrals with the actual relative Lorentz matrices. -/
namespace SpinSummability.GrowingCut

open MeasureTheory

abbrev DaughterSlot := Fin 5 × Fin 5

/-- Each of the ten unoriented wedges occurs once, with the order used
to place the outgoing and incoming coherent spinors. -/
def daughterSlots : Finset DaughterSlot :=
  Finset.univ.filter fun e => e.1 < e.2

theorem daughterSlots_card : daughterSlots.card = 10 := by decide

structure DaughterData where
  doubledSpin : DaughterSlot → ℕ
  phaseLabel : DaughterSlot → ℝ
  outgoing : DaughterSlot → Spinor
  incoming : DaughterSlot → Spinor
  outgoing_unit : ∀ e, spinorSize (outgoing e) = 1
  incoming_unit : ∀ e, spinorSize (incoming e) = 1

def daughterPosition (x : Fin 4 → LorentzSpin) (i : Fin 5) : LorentzSpin :=
  Fin.cases 1 x i

theorem daughterPosition_measurable (i : Fin 5) :
    Measurable (fun x : Fin 4 → LorentzSpin => daughterPosition x i) := by
  refine Fin.cases ?_ (fun j => ?_) i
  · exact measurable_const
  · exact measurable_pi_apply j

noncomputable def coherentDaughterIntegrand (data : DaughterData)
    (x : Fin 4 → LorentzSpin) : ℂ :=
  ∏ e ∈ daughterSlots, coherentLorentzWedge (data.doubledSpin e) (data.phaseLabel e)
    ((daughterPosition x e.1)⁻¹ * daughterPosition x e.2)
    (data.outgoing e) (data.incoming e)

noncomputable def coherentDaughterAmplitude (μ : Measure LorentzSpin) (data : DaughterData) : ℂ :=
  ∫ x, coherentDaughterIntegrand data x ∂(Measure.pi fun _ : Fin 4 => μ)

set_option maxHeartbeats 600000 in
theorem coherentDaughterIntegrand_measurable (data : DaughterData) :
    Measurable (coherentDaughterIntegrand data) := by
  unfold coherentDaughterIntegrand
  apply Finset.measurable_prod
  intro e _
  let G : (Fin 4 → LorentzSpin) → LorentzSpin := fun x =>
    (daughterPosition x e.1)⁻¹ * daughterPosition x e.2
  let B : LorentzSpin → LorentzSpin × (Spinor × Spinor) :=
    fun g => (g, data.outgoing e, data.incoming e)
  let W : LorentzSpin × (Spinor × Spinor) → ℂ := fun y =>
    coherentLorentzWedge (data.doubledSpin e) (data.phaseLabel e) y.1 y.2.1 y.2.2
  have hG : Measurable G :=
    (daughterPosition_measurable e.1).inv.mul (daughterPosition_measurable e.2)
  have hB : Measurable B := measurable_id.prodMk measurable_const
  have hW : Measurable W :=
    coherentLorentzWedge_joint_measurable (data.doubledSpin e) (data.phaseLabel e)
  change Measurable (W ∘ B ∘ G)
  exact hW.comp (hB.comp hG)

theorem daughterSlots_twice_sum (d : Fin 5 → Fin 5 → ℝ)
    (hs : ∀ i j, d i j = d j i) (hd : ∀ i, d i i = 0) :
    2 * (∑ e ∈ daughterSlots, d e.1 e.2) = ∑ i, ∑ j, d i j := by
  have hsum : (∑ e ∈ daughterSlots, d e.1 e.2) =
      ∑ i : Fin 5, ∑ j : Fin 5, if i < j then d i j else 0 := by
    unfold daughterSlots
    rw [Finset.sum_filter, ← Finset.univ_product_univ, Finset.sum_product]
  rw [hsum, two_mul]
  calc
    _ = (∑ i : Fin 5, ∑ j : Fin 5, if i < j then d i j else 0) +
        ∑ i : Fin 5, ∑ j : Fin 5, if j < i then d j i else 0 := by
      conv_rhs => rw [Finset.sum_comm (f := fun i j : Fin 5 => if j < i then d j i else 0)]
    _ = ∑ i : Fin 5, ∑ j : Fin 5,
        ((if i < j then d i j else 0) + (if j < i then d j i else 0)) := by
      simp only [Finset.sum_add_distrib]
    _ = _ := by
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rcases lt_trichotomy i j with hij | h | hji
      · simp [hij,not_lt_of_ge hij.le]
      · subst j
        simp [hd]
      · simp [hji,not_lt_of_ge hji.le,hs j i]

noncomputable def physicalDaughterRadial (a : ℝ) (x : Fin 4 → LorentzSpin) : ℝ :=
  completeRadialKernel a
    (fun i j => relativeRapidity (daughterPosition x i) (daughterPosition x j))

noncomputable def physicalWedgeRadialConstant (a : ℝ) : ℝ :=
  max (Real.exp (a*Real.log 24)) (16/(1-a))

theorem coherentDaughterIntegrand_radial_le (data : DaughterData)
    {a : ℝ} (ha : 0 ≤ a) (ha' : a < 1) (x : Fin 4 → LorentzSpin) :
    ‖coherentDaughterIntegrand data x‖ ≤
      physicalWedgeRadialConstant a ^ 10 * physicalDaughterRadial a x := by
  let d i j := relativeRapidity (daughterPosition x i) (daughterPosition x j)
  unfold coherentDaughterIntegrand
  rw [norm_prod]
  calc
    _ ≤ ∏ e ∈ daughterSlots, physicalWedgeRadialConstant a * Real.exp (-a*d e.1 e.2) := by
      apply Finset.prod_le_prod (fun _ _ => norm_nonneg _)
      intro e _
      exact coherentLorentzWedge_radial_le _ _ _ _ _
        (data.outgoing_unit e) (data.incoming_unit e) ha ha'
    _ = _ := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, daughterSlots_card, ← Real.exp_sum]
      unfold physicalDaughterRadial completeRadialKernel
      congr 2
      rw [← Finset.mul_sum, ← daughterSlots_twice_sum d
        (fun i j => relativeRapidity_symm _ _) (fun i => relativeRapidity_self _)]
      ring

/-- A spin-independent bound for the entire coherent daughter integral.
This uses only the one-link origin integrability of the Lorentz Haar
measure. The stronger sector estimate must also recover spin powers. -/
theorem coherentDaughter_uniform (μ : Measure LorentzSpin) [Measure.IsMulLeftInvariant μ]
    [SigmaFinite μ] (data : DaughterData) {a : ℝ} (ha : 0 ≤ a) (ha' : a < 1)
    (horigin : Integrable (fun g => Real.exp (-(5*a/2) * lorentzRapidity g)) μ) :
    Integrable (coherentDaughterIntegrand data) (Measure.pi fun _ : Fin 4 => μ) ∧
      ‖coherentDaughterAmplitude μ data‖ ≤ physicalWedgeRadialConstant a^10 *
        ∫ x, physicalDaughterRadial a x ∂(Measure.pi fun _ : Fin 4 => μ) := by
  have hR : Integrable (physicalDaughterRadial a) (Measure.pi fun _ : Fin 4 => μ) :=
    lorentz_gaugeFixed_radial_integrable μ a horigin
  have henv := hR.const_mul (physicalWedgeRadialConstant a^10)
  have hD := henv.mono' (coherentDaughterIntegrand_measurable data).aestronglyMeasurable
    (ae_of_all _ (coherentDaughterIntegrand_radial_le data ha ha'))
  refine ⟨hD, ?_⟩
  unfold coherentDaughterAmplitude
  rw [← integral_const_mul]
  exact (norm_integral_le_integral_norm _).trans
    (integral_mono hD.norm henv (coherentDaughterIntegrand_radial_le data ha ha'))

private theorem gaugeFixed_star_integral_eq {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [SigmaFinite μ] (anchor : X) (K : X → X → ℝ) (M : ℝ)
    (hm : Measurable (Function.uncurry K)) (hn : ∀ x y, 0 ≤ K x y)
    (hs : ∀ x y, K x y = K y x) (hd : ∀ x, K x x = 1)
    (hi : ∀ x, Integrable (K x) μ) (hM : ∀ x, (∫ y, K x y ∂μ) = M)
    (center : Fin 5) :
    (∫ x : Fin 4 → X, ∏ j : Fin 5, K (Fin.cases anchor x center) (Fin.cases anchor x j)
      ∂(Measure.pi fun _ : Fin 4 => μ)) = M^4 := by
  refine Fin.cases ?_ (fun i => ?_) center
  · simp only [Fin.cases_zero]
    rw [show (fun x : Fin 4 → X => ∏ j : Fin 5, K anchor (Fin.cases anchor x j)) =
        (fun x => ∏ j : Fin 4, K anchor (x j)) by
      funext x
      rw [Fin.prod_univ_succ]
      simp only [Fin.cases_zero, Fin.cases_succ, hd, one_mul]]
    rw [integral_fintype_prod_eq_pow, hM]
    rfl
  · let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 4 => X) i
    have he := measurePreserving_piFinSuccAbove (fun _ : Fin 4 => μ) i
    let F := fun z : X × (Fin 3 → X) => K anchor z.1 * ∏ j, K z.1 (z.2 j)
    have hf : Integrable F (μ.prod (Measure.pi fun _ : Fin 3 => μ)) :=
      free_star_integrable μ anchor K M hm hn hi hM
    have hshape (x : Fin 4 → X) :
        (∏ j : Fin 5, K (Fin.cases anchor x i.succ) (Fin.cases anchor x j)) = F (e x) := by
      rw [Fin.prod_univ_succ]
      change K (x i) anchor * (∏ j : Fin 4, K (x i) (x j)) =
        K anchor (x i) * (∏ j : Fin 3, K (x i) (x (i.succAbove j)))
      rw [Fin.prod_univ_succAbove (fun j : Fin 4 => K (x i) (x j)) i,
        hd, one_mul, hs (x i) anchor]
    simp_rw [hshape]
    rw [he.integral_comp' (f := e), integral_prod _ hf]
    have hrow (x : X) : (∫ y, F (x,y) ∂(Measure.pi fun _ : Fin 3 => μ)) =
        K anchor x * M^3 := by
      change (∫ y : Fin 3 → X, K anchor x * ∏ j, K x (y j) ∂(Measure.pi fun _ : Fin 3 => μ)) = _
      rw [integral_const_mul, integral_fintype_prod_eq_pow, hM]
      rfl
    simp_rw [hrow]
    rw [integral_mul_const, hM]
    ring

/-- The five star bounds give an explicit fourth power of the one-link
Haar integral as the bound on the entire radial envelope. -/
theorem physicalDaughterRadial_integral_le (μ : Measure LorentzSpin)
    [Measure.IsMulLeftInvariant μ] [SigmaFinite μ] (a : ℝ)
    (horigin : Integrable (fun g => Real.exp (-(5*a/2) * lorentzRapidity g)) μ) :
    (∫ x, physicalDaughterRadial a x ∂(Measure.pi fun _ : Fin 4 => μ)) ≤
      (∫ g, Real.exp (-(5*a/2) * lorentzRapidity g) ∂μ)^4 := by
  let K := fun g h : LorentzSpin => Real.exp (-(5*a/2) * relativeRapidity g h)
  let M := ∫ g, Real.exp (-(5*a/2) * lorentzRapidity g) ∂μ
  have hm : Measurable (Function.uncurry K) :=
    (measurable_const.mul relativeRapidity_measurable).exp
  have hn (g h : LorentzSpin) : 0 ≤ K g h := Real.exp_nonneg _
  have hs (g h : LorentzSpin) : K g h = K h g := by simp [K, relativeRapidity_symm g h]
  have hd (g : LorentzSpin) : K g g = 1 := by simp [K]
  have hi (g : LorentzSpin) : Integrable (K g) μ := horigin.comp_mul_left g⁻¹
  have hM (g : LorentzSpin) : (∫ h, K g h ∂μ) = M := relativeRapidity_exp_integral μ _ g
  let r := fun (x : Fin 4 → LorentzSpin) i j =>
    relativeRapidity (daughterPosition x i) (daughterPosition x j)
  let ν := Measure.pi fun _ : Fin 4 => μ
  have hstar (i : Fin 5) (x : Fin 4 → LorentzSpin) :
      starRadialKernel a (r x) i =
        ∏ j : Fin 5, K (daughterPosition x i) (daughterPosition x j) := by
    simp only [starRadialKernel, r, K, Finset.mul_sum, Real.exp_sum]
  have hsi (i : Fin 5) : Integrable (fun x => starRadialKernel a (r x) i) ν := by
    simp_rw [hstar]
    exact gaugeFixed_star_integrable μ 1 K M hm hn hs hd hi hM i
  have hse (i : Fin 5) : (∫ x, starRadialKernel a (r x) i ∂ν) = M^4 := by
    simp_rw [hstar]
    exact gaugeFixed_star_integral_eq μ 1 K M hm hn hs hd hi hM i
  calc
    _ ≤ ∫ x, ∑ i : Fin 5, (1/5 : ℝ) * starRadialKernel a (r x) i ∂ν :=
      integral_mono (lorentz_gaugeFixed_radial_integrable μ a horigin)
        (integrable_finset_sum _ fun i _ => (hsi i).const_mul _)
        (fun x => completeRadialKernel_le_star_average a (r x))
    _ = _ := by
      rw [integral_finset_sum _ (fun i _ => (hsi i).const_mul _)]
      simp_rw [integral_const_mul, hse]
      change (∑ _ : Fin 5, (1/5 : ℝ) * M^4) = M^4
      simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

theorem coherentDaughter_amplitude_le_explicit (μ : Measure LorentzSpin)
    [Measure.IsMulLeftInvariant μ] [SigmaFinite μ] (data : DaughterData)
    {a : ℝ} (ha : 0 ≤ a) (ha' : a < 1)
    (horigin : Integrable (fun g => Real.exp (-(5*a/2) * lorentzRapidity g)) μ) :
    ‖coherentDaughterAmplitude μ data‖ ≤ physicalWedgeRadialConstant a^10 *
      (∫ g, Real.exp (-(5*a/2) * lorentzRapidity g) ∂μ)^4 :=
  (coherentDaughter_uniform μ data ha ha' horigin).2.trans
    (mul_le_mul_of_nonneg_left (physicalDaughterRadial_integral_le μ a horigin) (by positivity))

end SpinSummability.GrowingCut
