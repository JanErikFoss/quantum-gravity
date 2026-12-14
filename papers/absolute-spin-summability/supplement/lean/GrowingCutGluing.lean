import GrowingCutDaughterRejection
import GrowingCutGraph
import GrowingCutLongSelection

/-! Physical coherent wiring for the five daughters. The old tetrahedron
is the fixed node (index zero) in every daughter. -/
namespace SpinSummability.GrowingCut
open MeasureTheory

abbrev SharedTetrahedron := {t : OldVertex × OldVertex // t.1 < t.2}

/-- Two omitted old vertices label a shared tetrahedron. -/
def sharedTetrahedron (d q : OldVertex) (h : d ≠ q) : SharedTetrahedron :=
  if hl : d < q then ⟨(d,q), hl⟩ else ⟨(q,d), lt_of_le_of_ne (le_of_not_gt hl) h.symm⟩

theorem sharedTetrahedron_swap (d q : OldVertex) (h : d ≠ q) :
    sharedTetrahedron d q h = sharedTetrahedron q d h.symm := by
  rcases lt_or_gt_of_ne h with hl | hl
  · simp [sharedTetrahedron, hl, not_lt_of_ge hl.le]
  · simp [sharedTetrahedron, hl, not_lt_of_ge hl.le]

theorem sharedTetrahedron_ne_third (d q r : OldVertex) (h : d ≠ q)
    (hdr : r ≠ d) (hqr : r ≠ q) :
    r ≠ (sharedTetrahedron d q h).val.1 ∧ r ≠ (sharedTetrahedron d q h).val.2 := by
  unfold sharedTetrahedron
  split <;> exact ⟨by assumption, by assumption⟩

abbrev OmittedTriangle := {t : Finset OldVertex // t.card = 3}

def omittedTriangle (d q r : OldVertex) (hdq : d ≠ q) (hdr : d ≠ r) (hqr : q ≠ r) :
    OmittedTriangle :=
  ⟨{d,q,r}, by simp [hdq, hdr, hqr]⟩

/-- One old triangular leg and three apex legs per shared tetrahedron. -/
abbrev SharedRayAddress := {t : SharedTetrahedron × Option OldVertex //
  ∀ r ∈ t.2, r ≠ t.1.val.1 ∧ r ≠ t.1.val.2}

def sharedOldRay (t : SharedTetrahedron) : SharedRayAddress :=
  ⟨(t,none), by simp⟩

def sharedApexRay (d q r : OldVertex) (h : d ≠ q) (hdr : r ≠ d) (hqr : r ≠ q) :
    SharedRayAddress :=
  ⟨(sharedTetrahedron d q h,some r), by simpa using sharedTetrahedron_ne_third d q r h hdr hqr⟩

theorem sharedApexRay_swap (d q r : OldVertex) (h : d ≠ q) (hdr : r ≠ d) (hqr : r ≠ q) :
    sharedApexRay d q r h hdr hqr = sharedApexRay q d r h.symm hqr hdr := by
  apply Subtype.ext
  exact Prod.ext (sharedTetrahedron_swap d q h) rfl

abbrev SharedRays := SharedRayAddress → SpinRay

/-- Internal labels correspond to complementary old pairs via omitted triples. -/
structure RefinementData where
  gamma : ℝ
  internalSpin : OmittedTriangle → ℕ
  oldSpin : SharedTetrahedron → ℕ
  boundaryRay : OldVertex → SharedTetrahedron → SpinRay

def refinementRaySpin (b : RefinementData) (t : SharedRayAddress) : ℕ :=
  match h : t.val.2 with
  | none => b.oldSpin t.val.1
  | some r =>
      have hr := t.property r (by simp [h])
      b.internalSpin (omittedTriangle t.val.1.val.1 t.val.1.val.2 r
        (ne_of_lt t.val.1.property) hr.1.symm hr.2.symm)

def refinementApex (d : OldVertex) (i : Fin 4) : OldVertex := d.succAbove i

theorem refinementApex_ne (d : OldVertex) (i : Fin 4) :
    refinementApex d i ≠ d := Fin.succAbove_ne _ _

theorem refinementApex_injective (d : OldVertex) : Function.Injective (refinementApex d) :=
  Fin.succAbove_right_injective

def refinementLocalRay (d : OldVertex) (i j : Fin 4) : SharedRayAddress :=
  let q := refinementApex d i
  let r := refinementApex d j
  if h : j = i then sharedOldRay (sharedTetrahedron d q (refinementApex_ne d i).symm)
  else sharedApexRay d q r (refinementApex_ne d i).symm (refinementApex_ne d j)
    (fun hqr => h (refinementApex_injective d hqr))

def refinementOldRay (d : OldVertex) (i : Fin 4) : SharedRayAddress :=
  sharedOldRay (sharedTetrahedron d (refinementApex d i) (refinementApex_ne d i).symm)

theorem omittedTriangle_swap_left (d q r : OldVertex) (hdq : d ≠ q) (hdr : d ≠ r) (hqr : q ≠ r) :
    omittedTriangle d q r hdq hdr hqr = omittedTriangle q d r hdq.symm hqr hdr := by
  apply Subtype.ext
  ext v
  simp [omittedTriangle, or_left_comm]

theorem refinementRaySpin_apex (b : RefinementData) (d q r : OldVertex)
    (h : d ≠ q) (hdr : r ≠ d) (hqr : r ≠ q) :
    refinementRaySpin b (sharedApexRay d q r h hdr hqr) =
      b.internalSpin (omittedTriangle d q r h hdr.symm hqr.symm) := by
  by_cases hl : d < q
  · simp only [refinementRaySpin, sharedApexRay, sharedTetrahedron, dif_pos hl]
  · rw [sharedApexRay_swap d q r h hdr hqr, omittedTriangle_swap_left]
    have hlt : q < d := lt_of_le_of_ne (le_of_not_gt hl) h.symm
    simp only [refinementRaySpin, sharedApexRay, sharedTetrahedron, dif_pos hlt]

theorem refinementLocalRay_spin_symm (b : RefinementData) (d : OldVertex) (i j : Fin 4) :
    refinementRaySpin b (refinementLocalRay d i j) = refinementRaySpin b (refinementLocalRay d j i) := by
  by_cases h : i = j
  · subst j
    rfl
  · have hji : j ≠ i := Ne.symm h
    simp only [refinementLocalRay, dif_neg h, dif_neg hji, refinementRaySpin_apex]
    congr 1
    apply Subtype.ext
    ext v
    simp [omittedTriangle, or_comm]

def refinementSlotSpin (b : RefinementData) (d : OldVertex) (e : DaughterSlot) : ℕ :=
  Fin.cases (Fin.cases 0 (fun j => refinementRaySpin b (refinementOldRay d j)) e.2)
    (fun i => Fin.cases (refinementRaySpin b (refinementOldRay d i))
      (fun j => refinementRaySpin b (refinementLocalRay d i j)) e.2) e.1

/-- Opposite daughter incidences use dual orientations of the same
outward ray. The outgoing-slot dual separately converts it into a bra. -/
noncomputable def orientedRefinementRay (d : OldVertex) (z : SharedRays) (t : SharedRayAddress) : Spinor :=
  let u := spinRayUnitSection (z t)
  if d = t.val.1.val.1 then u else coherentSpinorUndual u

theorem orientedRefinementRay_unit (d : OldVertex) (z : SharedRays) (t : SharedRayAddress) :
    spinorSize (orientedRefinementRay d z t) = 1 := by
  unfold orientedRefinementRay
  split
  · exact spinRayUnitSection_size _
  · exact (coherentSpinorUndual_size _).trans (spinRayUnitSection_size _)

theorem coherentSpinorDual_size_wiring (z : Spinor) :
    spinorSize (coherentSpinorDual z) = spinorSize z := by
  simp [coherentSpinorDual, spinorSize, add_comm]

noncomputable def refinementOutward (b : RefinementData) (d : OldVertex) (z : SharedRays) :
    DaughterSlot → Spinor := fun e =>
  Fin.cases (Fin.cases (1,0)
    (fun j => spinRayUnitSection (b.boundaryRay d (refinementOldRay d j).val.1)) e.2)
    (fun i => Fin.cases (orientedRefinementRay d z (refinementOldRay d i))
      (fun j => orientedRefinementRay d z (refinementLocalRay d i j)) e.2) e.1

theorem refinementOutward_unit (b : RefinementData) (d : OldVertex) (z : SharedRays) (e : DaughterSlot) :
    spinorSize (refinementOutward b d z e) = 1 := by
  rcases e with ⟨i,j⟩
  refine Fin.cases ?_ (fun i => ?_) i
  · refine Fin.cases ?_ (fun j => ?_) j
    · norm_num [refinementOutward, spinorSize]
    · exact spinRayUnitSection_size _
  · refine Fin.cases ?_ (fun j => ?_) j
    · exact orientedRefinementRay_unit _ _ _
    · exact orientedRefinementRay_unit _ _ _

noncomputable def refinementDaughter (b : RefinementData) (d : OldVertex) (z : SharedRays) :
    DaughterData where
  doubledSpin := refinementSlotSpin b d
  phaseLabel e := b.gamma * (refinementSlotSpin b d e : ℝ) / 2
  outgoing e := coherentSpinorDual (refinementOutward b d z (e.2,e.1))
  incoming e := refinementOutward b d z e
  outgoing_unit _ := (coherentSpinorDual_size_wiring _).trans (refinementOutward_unit b d z _)
  incoming_unit e := refinementOutward_unit b d z e

/-- The outward ray seen by the compact projector is the one
wired at the moving tetrahedron, in either wedge orientation. -/
theorem refinementDaughter_incidence_ray (b : RefinementData) (d : OldVertex) (z : SharedRays)
    (p j : Fin 4) :
    daughterIncidenceRay (refinementDaughter b d z) p j =
      refinementOutward b d z (p.succ, daughterIncidenceNeighbor p j) := by
  by_cases h : p.succ < daughterIncidenceNeighbor p j
  · simp [daughterIncidenceRay, daughterIncidenceSlot, h, refinementDaughter]
  · simp [daughterIncidenceRay, daughterIncidenceSlot, h, refinementDaughter,
      coherentSpinorUndual, coherentSpinorDual]


noncomputable def refinementRayMeasure : Measure SharedRays :=
  Measure.pi fun _ : SharedRayAddress => spinRayProb

noncomputable def refinementDimension (b : RefinementData) : ℝ :=
  (∏ f : OmittedTriangle, (b.internalSpin f + 1 : ℝ)) *
    ∏ t : SharedRayAddress, (refinementRaySpin b t + 1 : ℝ)

noncomputable def refinementRayIntegrand (b : RefinementData) (z : SharedRays) : ℂ :=
  ∏ d : OldVertex, coherentDaughterAmplitude lorentzChartHaar (refinementDaughter b d z)

/-- The coherent-integral representation with the linear face weights
and one resolution dimension per independent shared leg. -/
noncomputable def coherentRefinementCoefficient (b : RefinementData) : ℂ :=
  (refinementDimension b : ℂ) * ∫ z, refinementRayIntegrand b z ∂refinementRayMeasure

theorem orientedRefinementRay_measurable (d : OldVertex) (t : SharedRayAddress) :
    Measurable (fun z : SharedRays => orientedRefinementRay d z t) := by
  have h : Measurable (fun z : SharedRays => spinRayUnitSection (z t)) :=
    spinRayUnitSection_measurable.comp (measurable_pi_apply t)
  by_cases he : d = t.val.1.val.1
  · simpa [orientedRefinementRay, he] using h
  · simpa [orientedRefinementRay, he, coherentSpinorUndual] using
      (Complex.continuous_conj.measurable.comp h.snd).prodMk
        (Complex.continuous_conj.measurable.comp h.fst).neg

theorem refinementOutward_measurable (b : RefinementData) (d : OldVertex) (e : DaughterSlot) :
    Measurable (fun z : SharedRays => refinementOutward b d z e) := by
  rcases e with ⟨i,j⟩
  refine Fin.cases ?_ (fun i => ?_) i
  · refine Fin.cases ?_ (fun j => ?_) j <;> exact measurable_const
  · refine Fin.cases ?_ (fun j => ?_) j <;> exact orientedRefinementRay_measurable _ _

set_option maxHeartbeats 800000 in
theorem refinementDaughter_joint_measurable (b : RefinementData) (d : OldVertex) :
    Measurable (fun z : SharedRays × (Fin 4 → LorentzSpin) =>
      coherentDaughterIntegrand (refinementDaughter b d z.1) z.2) := by
  unfold coherentDaughterIntegrand
  apply Finset.measurable_prod
  intro e _
  let G (z : SharedRays × (Fin 4 → LorentzSpin)) :=
    (daughterPosition z.2 e.1)⁻¹ * daughterPosition z.2 e.2
  let U (z : SharedRays × (Fin 4 → LorentzSpin)) := refinementOutward b d z.1 (e.2,e.1)
  let V (z : SharedRays × (Fin 4 → LorentzSpin)) := refinementOutward b d z.1 e
  let H (z : LorentzSpin × (Spinor × Spinor)) :=
    coherentLorentzWedge (refinementSlotSpin b d e)
      (b.gamma * (refinementSlotSpin b d e : ℝ) / 2) z.1 z.2.1 z.2.2
  have hG : Measurable G :=
    ((daughterPosition_measurable e.1).inv.mul (daughterPosition_measurable e.2)).comp
      (measurable_snd (α := SharedRays))
  have hU : Measurable U :=
    (refinementOutward_measurable b d (e.2,e.1)).comp (measurable_fst (β := Fin 4 → LorentzSpin))
  have hV : Measurable V :=
    (refinementOutward_measurable b d e).comp (measurable_fst (β := Fin 4 → LorentzSpin))
  have hD : Measurable (fun x : Spinor => coherentSpinorDual x) := by
    unfold coherentSpinorDual
    apply Measurable.prodMk
    · exact (Complex.continuous_conj.measurable.comp (measurable_snd (α := ℂ))).neg
    · exact Complex.continuous_conj.measurable.comp (measurable_fst (β := ℂ))
  have hH : Measurable H := coherentLorentzWedge_joint_measurable _ _
  change Measurable (fun z => H (G z, (coherentSpinorDual (U z), V z)))
  exact hH.comp (hG.prodMk ((hD.comp hU).prodMk hV))

theorem refinementDaughter_amplitude_measurable (b : RefinementData) (d : OldVertex) :
    Measurable (fun z : SharedRays => coherentDaughterAmplitude lorentzChartHaar
      (refinementDaughter b d z)) := by
  exact (refinementDaughter_joint_measurable b d).stronglyMeasurable.integral_prod_right'.measurable

theorem refinementRayIntegrand_measurable (b : RefinementData) :
    Measurable (refinementRayIntegrand b) :=
  Finset.measurable_prod _ (fun d _ => refinementDaughter_amplitude_measurable b d)

noncomputable def refinementRadialConstant (a : ℝ) : ℝ :=
  physicalWedgeRadialConstant a ^ 10 *
    ∫ g, physicalDaughterRadial a g ∂daughterGroupVolume

theorem refinementRadialConstant_nonneg (a : ℝ) : 0 ≤ refinementRadialConstant a := by
  apply mul_nonneg (by positivity)
  apply integral_nonneg
  intro g
  exact (Real.exp_pos _).le

theorem refinementDaughter_uniform (b : RefinementData) (d : OldVertex) (z : SharedRays)
    {a : ℝ} (ha : 4/5 < a) (ha' : a < 1) :
    ‖coherentDaughterAmplitude lorentzChartHaar (refinementDaughter b d z)‖ ≤
      refinementRadialConstant a :=
  (coherentDaughter_uniform lorentzChartHaar (refinementDaughter b d z) (by linarith) ha'
    (lorentzAnyHaar_origin_integrable lorentzChartHaar (5*a/2) (by linarith))).2

theorem refinementRayIntegrand_uniform (b : RefinementData) (z : SharedRays)
    {a : ℝ} (ha : 4/5 < a) (ha' : a < 1) :
    ‖refinementRayIntegrand b z‖ ≤ refinementRadialConstant a ^ 5 := by
  unfold refinementRayIntegrand
  rw [norm_prod]
  calc
    _ ≤ ∏ _ : OldVertex, refinementRadialConstant a :=
      Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun d _ =>
        refinementDaughter_uniform b d z ha ha'
    _ = _ := by simp

theorem refinementRayIntegrand_integrable (b : RefinementData) :
    Integrable (refinementRayIntegrand b) refinementRayMeasure := by
  letI : IsProbabilityMeasure refinementRayMeasure :=
    inferInstanceAs (IsProbabilityMeasure (Measure.pi (fun _ : SharedRayAddress => spinRayProb)))
  have hi : Integrable (fun _ : SharedRays => refinementRadialConstant (9/10) ^ 5)
      refinementRayMeasure := integrable_const _
  apply hi.mono' (refinementRayIntegrand_measurable b).aestronglyMeasurable
  exact Filter.Eventually.of_forall fun z =>
    refinementRayIntegrand_uniform b z (by norm_num) (by norm_num)

/-- One offending incidence supplies the suppression for the whole product.
No ray partition needs to be put inside any compact average. -/
theorem refinementRayIntegrand_discarded_le (b : RefinementData) (z : SharedRays)
    (d : OldVertex) (p : Fin 4) (s : Finset (Fin 4)) {a : ℝ} (ha : 4/5 < a) (ha' : a < 1)
    (hN : 0 < partialMagneticCount (daughterIncidenceSpin (refinementDaughter b d z) p) s)
    (hgap : (∑ i ∈ Finset.univ \ s, (daughterIncidenceSpin (refinementDaughter b d z) p i : ℝ)) <
      ‖magneticClosureVector (daughterIncidenceSpin (refinementDaughter b d z) p) s
        (daughterIncidenceRay (refinementDaughter b d z) p)‖) :
    let n := daughterIncidenceSpin (refinementDaughter b d z) p
    let R := ‖magneticClosureVector n s (daughterIncidenceRay (refinementDaughter b d z) p)‖
    let B := ∑ i ∈ Finset.univ \ s, (n i : ℝ)
    ‖refinementRayIntegrand b z‖ ≤ refinementRadialConstant a ^ 5 *
      Real.sqrt (Real.exp (-(R - B)^2 / (2 * partialMagneticCount n s))) := by
  intro n R B
  let T := Real.sqrt (Real.exp (-(R-B)^2 / (2 * partialMagneticCount n s)))
  let C := refinementRadialConstant a
  let F (i : OldVertex) := ‖coherentDaughterAmplitude lorentzChartHaar (refinementDaughter b i z)‖
  have hbad : F d ≤ C*T := by
    have hh := coherentDaughterAmplitude_discarded_le (refinementDaughter b d z) p s ha ha' hN hgap
    change F d ≤ (physicalWedgeRadialConstant a ^ 10 * T) * _ at hh
    rw [daughterBaseRadial_integral_eq ha] at hh
    unfold C refinementRadialConstant
    convert hh using 1; ring
  unfold refinementRayIntegrand
  rw [norm_prod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ d)]
  change F d * (∏ i ∈ Finset.univ.erase d, F i) ≤ C^5 * T
  calc
    _ ≤ (C*T) * ∏ _ ∈ Finset.univ.erase d, C :=
      mul_le_mul hbad (Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun i _ =>
        refinementDaughter_uniform b i z ha ha') (Finset.prod_nonneg fun _ _ => norm_nonneg _)
        ((norm_nonneg _).trans hbad)
    _ = _ := by
      rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ d)]
      simp
      ring

/-- Split the actual refinement coefficient into retained and rejected rays.
The upper bounds are applied to the integrated daughter amplitudes. -/
theorem coherentRefinementCoefficient_partition_le (b : RefinementData)
    (S : Set SharedRays) (hS : MeasurableSet S) (U E : ℝ)
    (hU : ∀ z ∈ S, ‖refinementRayIntegrand b z‖ ≤ U)
    (hE : ∀ z ∈ Sᶜ, ‖refinementRayIntegrand b z‖ ≤ E) :
    ‖coherentRefinementCoefficient b‖ ≤ refinementDimension b *
      (U * (refinementRayMeasure.real S) + E * (refinementRayMeasure.real Sᶜ)) := by
  letI : IsProbabilityMeasure refinementRayMeasure :=
    inferInstanceAs (IsProbabilityMeasure (Measure.pi (fun _ : SharedRayAddress => spinRayProb)))
  have hdim : 0 ≤ refinementDimension b := by
    unfold refinementDimension
    positivity
  let F := refinementRayIntegrand b
  have hF := refinementRayIntegrand_integrable b
  have hbound (A : Set SharedRays) (hA : MeasurableSet A) (V : ℝ)
      (hV : ∀ z ∈ A, ‖F z‖ ≤ V) :
      ‖∫ z in A, F z ∂refinementRayMeasure‖ ≤ V * refinementRayMeasure.real A := by
    refine (norm_integral_le_integral_norm _).trans ?_
    calc
      _ ≤ ∫ _ in A, V ∂refinementRayMeasure :=
        integral_mono_ae hF.norm.integrableOn (integrable_const _) (by
          filter_upwards [ae_restrict_mem hA] with z hz
          exact hV z hz)
      _ = _ := by simp [mul_comm]
  unfold coherentRefinementCoefficient
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hdim]
  apply mul_le_mul_of_nonneg_left _ hdim
  rw [← integral_add_compl hS hF]
  exact (norm_add_le _ _).trans (add_le_add (hbound _ hS _ hU) (hbound _ hS.compl _ hE))

end SpinSummability.GrowingCut
