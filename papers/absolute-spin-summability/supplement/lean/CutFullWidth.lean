import CutRates
import CutReal32
import CutReal41
import LocalToGlobal

/-! Connect the real broad-cut bounds to the overlapping narrow regimes
and to dyadic summability. -/
namespace SpinSummability.CutBudget

theorem fullWidth32_exponent_or_narrow {u v h L : ℝ} {p : Fin 9 → ℝ}
    (hu : u ≤ 1) (hvh : v ≤ h) (hh : h ≤ 1) (hL : 0 ≤ L) (hLv : L ≤ v)
    (hLa : L ≤ rowMax32 p false) (hLb : L ≤ rowMax32 p true)
    (hp : ∀ i, 0 ≤ p i ∧ p i ≤ (![u,v,h,h] : Fin 4 → ℝ) (mixedOwner32 i)) :
    broadBudget32 u v h L p ≤ -59/200 ∨ u < 23/125 ∨ v < 105/424 := by
  rcases cut32_rate_cover u v with ⟨ha,hb⟩ | hn | hn
  · exact Or.inl (broadBudget32_real_bound ⟨ha,hu,hb,hvh,hh,hL,hLv,hLa,hLb,hp⟩)
  · exact Or.inr (Or.inl hn)
  · exact Or.inr (Or.inr hn)

theorem fullWidth41_exponent_or_narrow {U p : Fin 6 → ℝ} {L : Fin 4 → ℝ}
    (hu : oldUltra41 U) (hp : ∀ i, U i ≤ 1 ∧ 0 ≤ p i ∧ p i ≤ U i)
    (hL : ∀ i, 0 ≤ L i ∧ L i ≤ faceMinimum41 U i ∧ L i ≤ faceMaximum41 p i) :
    (∃ order ∈ vertexOrders41, ∃ sh m g h,
      U ∘ edgeOrder41 order = chartRates41 sh m g h ∧
      compatible41 (chartRates41 sh m g h) (p ∘ edgeOrder41 order) (L ∘ faceOrder41 order) ∧
      atlasBudget41 worstSignedCost41 sh m g h (p ∘ edgeOrder41 order) (L ∘ faceOrder41 order) ≤ -27/200) ∨
      ∃ i, U i < 23/250 := by
  by_cases hfloor : ∀ i, (9/100 : ℝ) ≤ U i
  · exact Or.inl (broadAtlas41_real_bound ⟨hu,fun i => ⟨hfloor i,hp i⟩,hL⟩)
  · push_neg at hfloor
    obtain ⟨i,hi⟩ := hfloor
    exact Or.inr ⟨i,hi.trans (by linarith [cut41_overlap])⟩

/-- The negative audited exponent yields a summable envelope even after
the fixed polynomial factor in the dyadic shell index is restored. -/
theorem summable_of_negative_cut_exponent (p : ℕ) {e : ℝ} (he : e < 0) :
    Summable (polynomialGeometric p ((2 : ℝ)^e)) :=
  summable_polynomialGeometric p (Real.rpow_pos_of_pos (by norm_num) _)
    (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) he)

end SpinSummability.CutBudget
