import GrowingCutShortDisplacement
import GrowingCutShortIntegral
import GrowingCutDaughterSplit
import GrowingCutThickening

/-!
# Collapsed radial majorant with physical Lorentz Haar fibers

A collapsed short forest is used only for the radial envelope. To
bound that envelope, reopen its discarded coordinates in fixed-size
relative-rapidity balls, with no bound on the surviving groups.
-/
namespace SpinSummability.GrowingCut
open MeasureTheory Set
open scoped ENNReal Matrix

theorem lorentzRapidity_continuous : Continuous lorentzRapidity := by
  have hn (i j : Fin 2) : Continuous (fun g : LorentzSpin => Complex.normSq (g.val i j)) :=
    Complex.continuous_normSq.comp
      ((continuous_apply j).comp ((continuous_apply i).comp continuous_subtype_val))
  let F (g : LorentzSpin) := (g.valᴴ * g.val).trace.re / 2
  have hF : Continuous F := by
    unfold F
    simp_rw [lorentzGramTrace_eq]
    exact (((hn 0 0).add (hn 1 0)).add ((hn 0 1).add (hn 1 1))).div_const _
  have hpos (g : LorentzSpin) : 0 < F g := by
    obtain ⟨_, k, l, hk⟩ := lorentz_cartan_intrinsic g
    change 0 < (g.valᴴ * g.val).trace.re / 2
    rw [lorentzGramTrace_cartan g k l (lorentzRapidity g) hk]
    exact Real.cosh_pos _
  apply continuous_iff_continuousAt.mpr
  intro g
  change ContinuousAt (fun g => Real.log (F g + Real.sqrt (F g ^ 2 - 1))) g
  have hT : Continuous (fun g => F g + Real.sqrt (F g ^ 2 - 1)) :=
    hF.add (Real.continuous_sqrt.comp ((hF.pow 2).sub continuous_const))
  exact hT.continuousAt.log (add_pos_of_pos_of_nonneg (hpos g) (Real.sqrt_nonneg _)).ne'

theorem lorentzChartHaar_shortRapidityBall_pos {R : ℝ} (hR : 0 < R) :
    0 < lorentzChartHaar (shortRapidityBall R) := by
  let U := {g : LorentzSpin | lorentzRapidity g < R}
  have hU : IsOpen U := lorentzRapidity_continuous.isOpen_preimage _ isOpen_Iio
  have hn : U.Nonempty := ⟨1, by simpa [U] using hR⟩
  have hsub : U ⊆ shortRapidityBall R := by
    intro g hg
    change lorentzRapidity g < R at hg
    exact hg.le
  exact (hU.measure_pos lorentzChartHaar hn).trans_le (measure_mono hsub)

def centeredShortRapidityBall (g : LorentzSpin) (R : ℝ) : Set LorentzSpin :=
  (fun h : LorentzSpin => g⁻¹ * h) ⁻¹' shortRapidityBall R

theorem centeredShortRapidityBall_measurable (g : LorentzSpin) (R : ℝ) :
    MeasurableSet (centeredShortRapidityBall g R) :=
  measurable_const_mul _ (shortRapidityBall_measurable R)

theorem centeredShortRapidityBall_measure (g : LorentzSpin) (R : ℝ) :
    lorentzChartHaar (centeredShortRapidityBall g R) =
      lorentzChartHaar (shortRapidityBall R) := by
  unfold centeredShortRapidityBall
  rw [← Measure.map_apply (measurable_const_mul _) (shortRapidityBall_measurable R),
    map_mul_left_eq_self]

theorem relativeRapidity_le_of_two_displacements (g h g' h' : LorentzSpin) :
    relativeRapidity g h ≤ relativeRapidity g' h' +
      relativeRapidity g g' + relativeRapidity h h' + 2 * Real.log 4 := by
  have h1 := relativeRapidity_le_short_path_step g g' h
  have h2 := relativeRapidity_le_short_path_step g' h' h
  rw [relativeRapidity_symm h' h] at h2
  linarith

/-- Moving all five positions by bounded rapidity has a uniform cost
for the full radial kernel. The displaced positions need not lie
in a bounded region. -/
theorem lorentzCompleteRadial_le_of_displacement (p q : Fin 5 → LorentzSpin)
    (ε : Fin 5 → ℝ) {a : ℝ} (ha : 0 ≤ a)
    (h : ∀ i, relativeRapidity (p i) (q i) ≤ ε i) :
    completeRadialKernel a (fun i j => relativeRapidity (q i) (q j)) ≤
      Real.exp (a * (5 * ∑ i, ε i) + 25 * a * Real.log 4) *
        completeRadialKernel a (fun i j => relativeRapidity (p i) (p j)) := by
  unfold completeRadialKernel
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hpair (i j : Fin 5) : relativeRapidity (p i) (p j) ≤
      relativeRapidity (q i) (q j) + ε i + ε j + 2 * Real.log 4 := by
    linarith [relativeRapidity_le_of_two_displacements (p i) (p j) (q i) (q j), h i, h j]
  have ht := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    Finset.sum_le_sum (s := Finset.univ) fun j _ => hpair i j
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← Finset.mul_sum] at ht
  have hl := mul_le_mul_of_nonneg_left ht (show 0 ≤ a / 2 by positivity)
  dsimp only
  push_cast at hl
  linarith only [hl]

theorem lorentzCompleteRadial_measurable {X : Type*} [MeasurableSpace X]
    (a : ℝ) (p : X → Fin 5 → LorentzSpin) (hp : ∀ i, Measurable (fun x => p x i)) :
    Measurable (fun x => completeRadialKernel a (fun i j => relativeRapidity (p x i) (p x j))) := by
  have hm (i j : Fin 5) : Measurable (fun x => relativeRapidity (p x i) (p x j)) :=
    lorentzRapidity_measurable.comp ((hp i).inv.mul (hp j))
  exact (measurable_const.mul (Finset.measurable_sum _ (fun i _ =>
    Finset.measurable_sum _ (fun j _ => hm i j)))).exp

/-- Radial thickening in the actual SL(2,C) Haar measure, with as
many removed coordinates as the short forest has edges. The
hypotheses describe a coordinate rearrangement and the individual
displacements, not an assumed analytic majorant. -/
theorem physicalCollapsedRadial_integrable {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [SigmaFinite μ] (m : ℕ)
    (fill : X × (Fin m → LorentzSpin) → (Fin 4 → LorentzSpin))
    (hfill : MeasurePreserving fill (μ.prod (Measure.pi fun _ : Fin m => lorentzChartHaar))
      daughterGroupVolume)
    (collapsed : X → Fin 5 → LorentzSpin) (hc : ∀ i, Measurable (fun x => collapsed x i))
    (centers : X → Fin m → LorentzSpin) {a R : ℝ} (ha : 4/5 < a) (hR : 0 < R)
    (ε : Fin 5 → ℝ)
    (hmove : ∀ x y, (∀ i, y i ∈ centeredShortRapidityBall (centers x i) R) →
      ∀ j, relativeRapidity (daughterPosition (fill (x,y)) j) (collapsed x j) ≤ ε j) :
    Integrable (fun x => completeRadialKernel a
      (fun i j => relativeRapidity (collapsed x i) (collapsed x j))) μ := by
  let ν := Measure.pi (fun _ : Fin m => lorentzChartHaar)
  let fibers (x : X) := Set.univ.pi (fun i => centeredShortRapidityBall (centers x i) R)
  let K := lorentzChartHaar (shortRapidityBall R)
  have hKtop : K < ⊤ := lorentzChartHaar_shortRapidityBall_lt_top R
  have hKpos : 0 < K := lorentzChartHaar_shortRapidityBall_pos hR
  have hvol (x : X) : ν (fibers x) = K ^ m := by
    unfold fibers ν
    rw [Measure.pi_pi]
    simp_rw [centeredShortRapidityBall_measure]
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  let C (x : X) := completeRadialKernel a (fun i j => relativeRapidity (collapsed x i) (collapsed x j))
  let B (w : X × (Fin m → LorentzSpin)) := physicalDaughterRadial a (fill w)
  have hi : Integrable (physicalDaughterRadial a) daughterGroupVolume :=
    lorentz_gaugeFixed_radial_integrable lorentzChartHaar a
      (lorentzAnyHaar_origin_integrable lorentzChartHaar (5*a/2) (by linarith))
  have hBi : Integrable B (μ.prod ν) := hfill.integrable_comp_of_integrable hi
  let L := Real.exp (a * (5 * ∑ i, ε i) + 25 * a * Real.log 4)
  refine (collapsed_radial_bound μ ν B C fibers
    (v := (K ^ m).toReal) (L := L)
    (ENNReal.toReal_pos (pow_ne_zero _ hKpos.ne') (ENNReal.pow_lt_top hKtop).ne)
    (Real.exp_pos _).le hBi (fun _ _ => (Real.exp_pos _).le)
    ((lorentzCompleteRadial_measurable a collapsed hc).aestronglyMeasurable)
    (fun _ => (Real.exp_pos _).le) ?_ ?_ ?_ ?_).1
  · intro x
    exact MeasurableSet.univ_pi fun i => centeredShortRapidityBall_measurable (centers x i) R
  · intro x
    rw [hvol]
    exact (ENNReal.pow_lt_top hKtop).ne
  · intro x
    rw [Measure.real, hvol]
  · intro x y hy
    exact lorentzCompleteRadial_le_of_displacement (daughterPosition (fill (x,y))) (collapsed x) ε
      (by linarith) (hmove x y (fun i => (Set.mem_univ_pi.mp hy) i))

/-- Insert a child group at an arbitrary slot, preserving full product Haar. -/
def insertChildGroup (i : Fin 4)
    (z : (Fin 3 → LorentzSpin) × (Fin 1 → LorentzSpin)) : Fin 4 → LorentzSpin :=
  i.insertNth (z.2 0) z.1

noncomputable def threeGroupVolume : Measure (Fin 3 → LorentzSpin) :=
  Measure.pi fun _ : Fin 3 => lorentzChartHaar

instance : SigmaFinite threeGroupVolume := by
  unfold threeGroupVolume
  infer_instance

theorem insertChildGroup_measurePreserving (i : Fin 4) :
    MeasurePreserving (insertChildGroup i)
      (threeGroupVolume.prod (Measure.pi fun _ : Fin 1 => lorentzChartHaar)) daughterGroupVolume := by
  let μ := lorentzChartHaar
  let ν := Measure.pi fun _ : Fin 1 => μ
  let E := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 4 => LorentzSpin) i
  let e := MeasurableEquiv.funUnique (Fin 1) LorentzSpin
  have hE : MeasurePreserving E daughterGroupVolume (μ.prod threeGroupVolume) :=
    measurePreserving_piFinSuccAbove (fun _ => μ) i
  have he : MeasurePreserving e ν μ := measurePreserving_funUnique μ (Fin 1)
  have hprod : MeasurePreserving (Prod.map e id) (ν.prod threeGroupVolume) (μ.prod threeGroupVolume) := by
    refine ⟨e.measurable.prodMap measurable_id, ?_⟩
    rw [← Measure.map_prod_map _ _ e.measurable measurable_id, he.map_eq, Measure.map_id]
  exact ((hE.symm E).comp hprod).comp Measure.measurePreserving_swap

/-- A pointwise replacement of one short child by its anchor. This
is the direction used before integrating the short wedge itself. -/
theorem oneLeafPhysicalRadial_le (i : Fin 4) (anchor : Fin 3)
    (x : Fin 3 → LorentzSpin) (child : LorentzSpin) {a R : ℝ}
    (ha : 0 ≤ a) (hR : 0 ≤ R)
    (hchild : child ∈ centeredShortRapidityBall (x anchor) R) :
    physicalDaughterRadial a (i.insertNth child x) ≤
      Real.exp (a * (25 * R) + 25 * a * Real.log 4) *
        physicalDaughterRadial a (i.insertNth (x anchor) x) := by
  let p := daughterPosition (i.insertNth (x anchor) x)
  let q := daughterPosition (i.insertNth child x)
  have h (j : Fin 5) : relativeRapidity (p j) (q j) ≤ R := by
    refine Fin.cases ?_ (fun k => ?_) j
    · simpa [p, q, daughterPosition] using hR
    · let P (l : Fin 4) := relativeRapidity
          (@Fin.insertNth 3 (fun _ => LorentzSpin) i (x anchor) x l)
          (@Fin.insertNth 3 (fun _ => LorentzSpin) i child x l) ≤ R
      change P k
      refine ((Fin.forall_iff_succAbove (P := P) i).mpr ?_) k
      constructor
      · simpa only [P, Fin.insertNth_apply_same] using hchild
      · intro l
        simpa only [P, Fin.insertNth_apply_succAbove, relativeRapidity_self] using hR
  have hh := lorentzCompleteRadial_le_of_displacement p q (fun _ => R) ha h
  have hsum : (5 * ∑ _i : Fin 5, R) = 25 * R := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    norm_num
    ring
  simpa only [hsum] using hh

/-- This supplies the collapsed radial kernel for any one-leaf
mixed marking, including the mixed triangle and the one-short-leaf
square. The anchor may be any of the three retained variables. -/
theorem oneLeafCollapsedRadial_integrable (i : Fin 4) (anchor : Fin 3) {a : ℝ}
    (ha : 4/5 < a) :
    Integrable (fun x : Fin 3 → LorentzSpin => physicalDaughterRadial a
      (i.insertNth (x anchor) x)) threeGroupVolume := by
  let collapsed (x : Fin 3 → LorentzSpin) := daughterPosition (i.insertNth (x anchor) x)
  have hc (j : Fin 5) : Measurable (fun x => collapsed x j) := by
    refine Fin.cases ?_ (fun k => ?_) j
    · exact measurable_const
    · let P (l : Fin 4) := Measurable (fun x : Fin 3 → LorentzSpin =>
        @Fin.insertNth 3 (fun _ => LorentzSpin) i (x anchor) x l)
      change P k
      refine ((Fin.forall_iff_succAbove (P := P) i).mpr ?_) k
      constructor
      · simpa only [P, Fin.insertNth_apply_same] using
          (measurable_pi_apply anchor : Measurable (fun x : Fin 3 → LorentzSpin => x anchor))
      · intro j
        simpa only [P, Fin.insertNth_apply_succAbove] using
          (measurable_pi_apply j : Measurable (fun x : Fin 3 → LorentzSpin => x j))
  refine physicalCollapsedRadial_integrable threeGroupVolume 1 (insertChildGroup i)
    (insertChildGroup_measurePreserving i) collapsed hc (fun x _ => x anchor)
    ha (R := 1) zero_lt_one (fun _ => 1) ?_
  intro x y hy j
  refine Fin.cases ?_ (fun k => ?_) j
  · simp [daughterPosition, collapsed]
  · let P (l : Fin 4) := relativeRapidity
        (@Fin.insertNth 3 (fun _ => LorentzSpin) i (y 0) x l)
        (@Fin.insertNth 3 (fun _ => LorentzSpin) i (x anchor) x l) ≤ 1
    change P k
    refine ((Fin.forall_iff_succAbove (P := P) i).mpr ?_) k
    constructor
    · dsimp only [P]
      rw [Fin.insertNth_apply_same, Fin.insertNth_apply_same, relativeRapidity_symm]
      exact hy 0
    · intro l
      simp only [P, Fin.insertNth_apply_succAbove, relativeRapidity_self, zero_le_one]

end SpinSummability.GrowingCut
