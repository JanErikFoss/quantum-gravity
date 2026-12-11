import GrowingCutPhysicalIncidence
import GrowingCutShortOverlap
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! The retained ray window at a cut with two large and one
subordinate internal spin. Dropping the subordinate vector by
the triangle inequality reduces the retained window to an exact
two-ray cap. -/
namespace SpinSummability.GrowingCut
open MeasureTheory Set
open scoped ENNReal RealInnerProductSpace Matrix

abbrev BlochSpace := EuclideanSpace ℝ (Fin 3)

noncomputable def spinorBloch (z : Spinor) : BlochSpace :=
  WithLp.toLp 2 ![2 * (z.1 * (starRingEnd ℂ) z.2).re,
    2 * (z.1 * (starRingEnd ℂ) z.2).im, Complex.normSq z.1 - Complex.normSq z.2]

noncomputable def rayBloch (z : SpinRay) : BlochSpace :=
  spinorBloch (spinRayUnitSection z)

theorem spinorBloch_continuous : Continuous spinorBloch := by
  unfold spinorBloch
  apply (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
  apply continuous_pi
  intro i
  have hm : Continuous (fun z : Spinor => z.1 * (starRingEnd ℂ) z.2) :=
    continuous_fst.mul (Complex.continuous_conj.comp continuous_snd)
  fin_cases i
  · change Continuous (fun z : Spinor => 2 * (z.1 * (starRingEnd ℂ) z.2).re)
    exact continuous_const.mul (Complex.continuous_re.comp hm)
  · change Continuous (fun z : Spinor => 2 * (z.1 * (starRingEnd ℂ) z.2).im)
    exact continuous_const.mul (Complex.continuous_im.comp hm)
  · change Continuous (fun z : Spinor => Complex.normSq z.1 - Complex.normSq z.2)
    exact (Complex.continuous_normSq.comp continuous_fst).sub
      (Complex.continuous_normSq.comp continuous_snd)

theorem rayBloch_measurable : Measurable rayBloch :=
  spinorBloch_continuous.measurable.comp spinRayUnitSection_measurable

private theorem spinorSize_eq_normSq (z : Spinor) :
    spinorSize z = Complex.normSq z.1 + Complex.normSq z.2 := by
  simp only [spinorSize, ← Complex.sq_norm]

/-- The Bloch dot product converts the spinor transition
probability into an ordinary spherical cap coordinate. -/
theorem spinorBloch_inner (u v : Spinor) :
    ⟪spinorBloch u, spinorBloch v⟫ =
      2 * Complex.normSq (spinorHermitian u v) - spinorSize u * spinorSize v := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  change ((2*(v.1 * (starRingEnd ℂ) v.2).re) * (2*(u.1 * (starRingEnd ℂ) u.2).re) +
    (2*(v.1 * (starRingEnd ℂ) v.2).im) * (2*(u.1 * (starRingEnd ℂ) u.2).im) +
    (Complex.normSq v.1 - Complex.normSq v.2) * (Complex.normSq u.1 - Complex.normSq u.2)) = _
  simp only [spinorHermitian, Complex.star_def, spinorSize_eq_normSq, Complex.normSq_apply,
    Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.add_re, Complex.add_im]
  ring

theorem spinorHermitian_self (u : Spinor) : spinorHermitian u u = (spinorSize u : ℂ) := by
  unfold spinorHermitian
  rw [mul_comm (star u.1) u.1, mul_comm (star u.2) u.2]
  simp only [Complex.star_def, Complex.mul_conj, ← Complex.ofReal_add, spinorSize_eq_normSq]

theorem spinorBloch_norm_of_unit (u : Spinor) (hu : spinorSize u = 1) : ‖spinorBloch u‖ = 1 := by
  have h := spinorBloch_inner u u
  rw [real_inner_self_eq_norm_sq, spinorHermitian_self, hu] at h
  norm_num at h
  rcases h with h | h
  · exact h
  · linarith [norm_nonneg (spinorBloch u)]

theorem rayBloch_norm (u : SpinRay) : ‖rayBloch u‖ = 1 :=
  spinorBloch_norm_of_unit _ (spinRayUnitSection_size _)

noncomputable def rayOverlap (u v : SpinRay) : ℝ :=
  Complex.normSq (spinorHermitian (spinRayUnitSection u) (spinRayUnitSection v))

theorem rayOverlap_measurable : Measurable (fun p : SpinRay × SpinRay => rayOverlap p.1 p.2) := by
  have h : Continuous (fun p : Spinor × Spinor => spinorHermitian p.1 p.2) := by
    unfold spinorHermitian
    exact ((Complex.continuous_conj.comp (continuous_fst.comp continuous_fst)).mul
      (continuous_fst.comp continuous_snd)).add
      ((Complex.continuous_conj.comp (continuous_snd.comp continuous_fst)).mul
        (continuous_snd.comp continuous_snd))
  have hp : Measurable (fun p : SpinRay × SpinRay =>
      (spinRayUnitSection p.1, spinRayUnitSection p.2)) :=
    (spinRayUnitSection_measurable.comp measurable_fst).prodMk
      (spinRayUnitSection_measurable.comp measurable_snd)
  have hm := (Complex.continuous_normSq.comp h).measurable.comp hp
  exact hm

theorem rayBloch_inner (u v : SpinRay) : ⟪rayBloch u, rayBloch v⟫ = 2 * rayOverlap u v - 1 := by
  rw [rayBloch, rayBloch, spinorBloch_inner, spinRayUnitSection_size, spinRayUnitSection_size, one_mul]
  rfl

private theorem spinRayPole_map_prob : Measure.map spinRayPole spinRayProb =
    volume.restrict (Ioo (0 : ℝ) 1) := by
  unfold spinRayProb
  rw [Measure.map_map spinRayPole_measurable spinRay_coe_measurable]
  simpa only [Function.comp_def, spinRayPole_coe] using affinePole_map

/-- Rotate the first ray to the south pole. The overlap is
one minus the uniformly distributed pole coordinate of the second ray. -/
theorem rayOverlap_uniform_coordinate (u : SpinRay) :
    ∃ F : SpinRay → ℝ, Measurable F ∧
      Measure.map F spinRayProb = volume.restrict (Ioo (0 : ℝ) 1) ∧
      ∀ v, rayOverlap u v = 1 - F v := by
  let w := spinRayUnitSection u
  have hw := spinRayUnitSection_size u
  let g := spinRotationTranspose (coherentPoleFrame w hw)
  have hg : spinRotate g ((0,1) : Spinor) = w := coherentPoleFrame_transpose w hw
  have he (v : SpinRay) : rayOverlap u v = 1 - spinRayPole (g⁻¹ • v) := by
    let z := spinRayUnitSection v
    let y := spinRotate g⁻¹ z
    have hy : spinorSize y = 1 := (spinRotate_size _ _).trans (spinRayUnitSection_size v)
    have hz : spinRotate g y = z := magneticSpinRotate_inv g z
    have hs : spinorRay y = g⁻¹ • v := by
      change spinorRay (spinRotate g⁻¹ z) = _
      rw [spinorRay_rotate _ (spinorSize_unit_ne_zero (spinRayUnitSection_size v)), spinRayUnitSection_ray]
    have h := spinorHermitian_rotate g ((0,1) : Spinor) y
    rw [hg,hz] at h
    change Complex.normSq (spinorHermitian w z) = _
    rw [h, ← hs, spinorRay_pole _ hy]
    simp only [spinorHermitian, star_zero, star_one, zero_mul, one_mul, zero_add]
    rw [spinorSize_eq_normSq] at hy
    rw [Complex.sq_norm]
    linarith
  let F (v : SpinRay) := spinRayPole (g⁻¹ • v)
  have hF : Measurable F := spinRayPole_measurable.comp (measurable_const_smul _)
  have hmap : Measure.map F spinRayProb = volume.restrict (Ioo (0 : ℝ) 1) := by
    change Measure.map (spinRayPole ∘ (g⁻¹ • ·)) spinRayProb = _
    rw [← Measure.map_map spinRayPole_measurable (measurable_const_smul _),
      spinRayProb_invariant, spinRayPole_map_prob]
  exact ⟨F, hF, hmap, he⟩

/-- For a fixed first ray, the small-overlap cap of the second
ray has at most its uniform pole width. -/
theorem rayOverlap_cap_le (u : SpinRay) (δ : ℝ) :
    spinRayProb {v | rayOverlap u v ≤ δ} ≤ ENNReal.ofReal δ := by
  obtain ⟨F,hF,hmap,he⟩ := rayOverlap_uniform_coordinate u
  have hset : {v : SpinRay | rayOverlap u v ≤ δ} = F ⁻¹' Ici (1-δ) := by
    ext v
    change rayOverlap u v ≤ δ ↔ 1-δ ≤ F v
    rw [he]
    constructor <;> intro hh <;> linarith
  rw [hset, ← Measure.map_apply hF measurableSet_Ici, hmap,
    Measure.restrict_apply measurableSet_Ici]
  have hsub : Ici (1-δ) ∩ Ioo (0 : ℝ) 1 ⊆ Ico (1-δ) 1 :=
    fun _ h => ⟨h.1,h.2.2⟩
  refine (measure_mono hsub).trans_eq ?_
  rw [Real.volume_Ico, show 1 - (1-δ) = δ by ring]

/-- The same pole law controls every overlap interval, not just a cap. -/
theorem rayOverlap_interval_le (u : SpinRay) (l h : ℝ) :
    spinRayProb {v | rayOverlap u v ∈ Icc l h} ≤ ENNReal.ofReal (h-l) := by
  obtain ⟨F,hF,hmap,he⟩ := rayOverlap_uniform_coordinate u
  have hs : {v : SpinRay | rayOverlap u v ∈ Icc l h} = F ⁻¹' Icc (1-h) (1-l) := by
    ext v
    simp only [mem_setOf_eq, he, mem_preimage, mem_Icc]
    constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith
  rw [hs, ← Measure.map_apply hF measurableSet_Icc, hmap, Measure.restrict_apply measurableSet_Icc]
  refine (measure_mono Set.inter_subset_left).trans_eq ?_
  rw [Real.volume_Icc]
  congr 1
  ring

abbrev ThreeCoherentRays := SpinRay × SpinRay × SpinRay

noncomputable def threeCoherentRayMeasure : Measure ThreeCoherentRays :=
  spinRayProb.prod (spinRayProb.prod spinRayProb)

instance : IsProbabilityMeasure threeCoherentRayMeasure := by
  unfold threeCoherentRayMeasure
  infer_instance

noncomputable def rayClosureVector (a b c : ℝ) (z : ThreeCoherentRays) : BlochSpace :=
  a • rayBloch z.1 + b • rayBloch z.2.1 + c • rayBloch z.2.2

def rayClosureWindow (a b c τ : ℝ) : Set ThreeCoherentRays :=
  {z | ‖rayClosureVector a b c z‖ ≤ τ}

theorem rayClosureWindow_measurable (a b c τ : ℝ) : MeasurableSet (rayClosureWindow a b c τ) := by
  have h1 : Measurable (fun z : ThreeCoherentRays => rayBloch z.1) := rayBloch_measurable.comp measurable_fst
  have h2 : Measurable (fun z : ThreeCoherentRays => rayBloch z.2.1) :=
    rayBloch_measurable.comp (measurable_fst.comp measurable_snd)
  have h3 : Measurable (fun z : ThreeCoherentRays => rayBloch z.2.2) :=
    rayBloch_measurable.comp (measurable_snd.comp measurable_snd)
  exact ((((h1.const_smul a).add (h2.const_smul b)).add (h3.const_smul c)).norm) measurableSet_Iic

/-- A small vector-closure residual forces the two large rays to
lie in an antipodal cap. The third spin only enters the radius. -/
theorem rayClosureWindow_subset_cap {a b c τ : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 ≤ c)
    (z : ThreeCoherentRays) (hz : z ∈ rayClosureWindow a b c τ) :
    rayOverlap z.1 z.2.1 ≤ (τ+c)^2 / (4*a*b) := by
  let u := rayBloch z.1
  let v := rayBloch z.2.1
  let w := rayBloch z.2.2
  have hu : ‖u‖ = 1 := rayBloch_norm _
  have hv : ‖v‖ = 1 := rayBloch_norm _
  have hw : ‖w‖ = 1 := rayBloch_norm _
  have hn : ‖a • u + b • v‖ ≤ τ + c := by
    have he : a • u + b • v = rayClosureVector a b c z - c • w := by
      change _ = (a • u + b • v + c • w) - c • w
      exact (add_sub_cancel_right _ _).symm
    rw [he]
    refine (norm_sub_le _ _).trans (add_le_add hz ?_)
    rw [norm_smul, hw, Real.norm_eq_abs, abs_of_nonneg hc, mul_one]
  have hh : ‖a • u + b • v‖ ^ 2 =
      (a-b)^2 + (4*a*b) * rayOverlap z.1 z.2.1 := by
    rw [norm_add_sq_real, norm_smul, norm_smul, hu, hv, mul_one, mul_one,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos ha, abs_of_pos hb, real_inner_smul_left,
      real_inner_smul_right]
    have he : ⟪u,v⟫ = 2 * rayOverlap z.1 z.2.1 - 1 := rayBloch_inner _ _
    rw [he]
    ring
  have hs := pow_le_pow_left₀ (norm_nonneg _) hn 2
  rw [hh] at hs
  apply (le_div_iff₀ (by positivity : 0 < 4*a*b)).2
  linarith [sq_nonneg (a-b)]

/-- The conditional cap law makes the same bound valid after
integrating all three independent rays. -/
theorem threeCoherentRayMeasure_cap_le (δ : ℝ) :
    threeCoherentRayMeasure {z | rayOverlap z.1 z.2.1 ≤ δ} ≤ ENNReal.ofReal δ := by
  let S : Set ThreeCoherentRays := {z | rayOverlap z.1 z.2.1 ≤ δ}
  have hp : Measurable (fun z : ThreeCoherentRays => (z.1,z.2.1)) :=
    measurable_fst.prodMk (measurable_fst.comp measurable_snd)
  have hS : MeasurableSet S := (rayOverlap_measurable.comp hp) measurableSet_Iic
  change (spinRayProb.prod (spinRayProb.prod spinRayProb)) S ≤ _
  rw [Measure.prod_apply hS]
  have he (u : SpinRay) : (fun p : SpinRay × SpinRay => (u,p)) ⁻¹' S =
      {v : SpinRay | rayOverlap u v ≤ δ} ×ˢ (univ : Set SpinRay) := by
    ext p
    simp [S]
  simp_rw [he, Measure.prod_prod, measure_univ, mul_one]
  refine (lintegral_mono fun u => rayOverlap_cap_le u δ).trans_eq ?_
  rw [lintegral_const, measure_univ, mul_one]

theorem threeCoherentRayMeasure_closureWindow_le {a b c τ : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hc : 0 ≤ c) :
    threeCoherentRayMeasure (rayClosureWindow a b c τ) ≤ ENNReal.ofReal ((τ+c)^2 / (4*a*b)) :=
  (measure_mono (fun z hz => rayClosureWindow_subset_cap ha hb hc z hz)).trans
    (threeCoherentRayMeasure_cap_le _)

/-- A convenient shell version. If both large spins are at least
K and the subordinate label is at most the residual scale, a
residual of size sqrt(K L) leaves at most L/K of the ray volume. -/
theorem rayClosureWindow_shell_le {a b c K L : ℝ}
    (hK : 0 < K) (ha : K ≤ a) (hb : K ≤ b) (hc : 0 ≤ c)
    (hcτ : c ≤ Real.sqrt (K*L)) (hL : 0 ≤ L) :
    threeCoherentRayMeasure (rayClosureWindow a b c (Real.sqrt (K*L))) ≤
      ENNReal.ofReal (L/K) := by
  have hτ := Real.sqrt_nonneg (K*L)
  refine (threeCoherentRayMeasure_closureWindow_le (hK.trans_le ha) (hK.trans_le hb) hc).trans ?_
  apply ENNReal.ofReal_le_ofReal
  have hnum : (Real.sqrt (K*L) + c)^2 ≤ 4*(K*L) := by
    have hs := pow_le_pow_left₀ (add_nonneg hτ hc)
      (show Real.sqrt (K*L) + c ≤ 2 * Real.sqrt (K*L) by linarith) 2
    rw [mul_pow, Real.sq_sqrt (mul_nonneg hK.le hL)] at hs
    norm_num at hs
    exact hs
  have hd : 4*K*K ≤ 4*a*b :=
    mul_le_mul (mul_le_mul_of_nonneg_left ha (by norm_num)) hb hK.le (mul_nonneg (by norm_num) (hK.le.trans ha))
  calc
    _ ≤ (4*(K*L))/(4*K*K) :=
      div_le_div₀ (by positivity) hnum (by positivity) hd
    _ = L/K := by field_simp


/-- The window gains multiply for independent shared-ray
variables. Spectator factors can be integrated out first since
their ray measures are probabilities. -/
theorem independentRayClosureWindows_le {ι : Type*} [Fintype ι]
    (a b c : ι → ℝ) {K L : ℝ} (hK : 0 < K) (hL : 0 ≤ L)
    (ha : ∀ i, K ≤ a i) (hb : ∀ i, K ≤ b i) (hc : ∀ i, 0 ≤ c i)
    (ht : ∀ i, c i ≤ Real.sqrt (K*L)) :
    (Measure.pi (fun _ : ι => threeCoherentRayMeasure))
      (univ.pi (fun i => rayClosureWindow (a i) (b i) (c i) (Real.sqrt (K*L)))) ≤
        ENNReal.ofReal (L/K) ^ Fintype.card ι := by
  rw [Measure.pi_pi]
  calc
    _ ≤ ∏ _i : ι, ENNReal.ofReal (L/K) := Finset.prod_le_prod' fun i _ =>
      rayClosureWindow_shell_le hK (ha i) (hb i) (hc i) (ht i) hL
    _ = _ := by rw [Finset.prod_const, Finset.card_univ]

end SpinSummability.GrowingCut
