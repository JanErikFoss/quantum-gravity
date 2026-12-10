import CutLedger41
import CutSignedRankData
import Mathlib.Data.List.Dedup

/-! Exact coverage of the nested 4+1 grid. No permutation or tie-breaking
reduction is assumed by this check. -/
namespace SpinSummability.CutBudget

def slowGrid41 : List Rat := [9/100,1]

def innerRates41 (m g h : Rat) : List Rat := [0,m,g,h].dedup

def pChoices41 (m g h : Rat) (sh : Shape41) (i : Fin 6) : List Rat :=
  (innerRates41 m g h).filter (fun q => decide (q ≤ chartRates41 sh m g h i))

def slackChoices41 (m g h : Rat) (sh : Shape41) (f : Fin 4) : List Rat :=
  (innerRates41 m g h).filter (fun q => decide (q ≤ faceMinimum41 (chartRates41 sh m g h) f))

def checkEveryGridPoint41 : Bool :=
  let tables := signedRankTables41
  shapes41.all fun sh =>
  slowGrid41.all fun m =>
  (slowGrid41.filter (fun g => decide (m ≤ g))).all fun g =>
  (slowGrid41.filter (fun h => decide (g ≤ h))).all fun h =>
    let U := chartRates41 sh m g h
    let ps := rateVectors 6 (pChoices41 m g h sh)
    (rateVectors 4 (slackChoices41 m g h sh)).all fun L =>
      let q := worstSignedCostFrom41 tables (joinedWeights41 U L)
      ps.all fun p => if ∀ f, L f ≤ faceMaximum41 p f then
        decide (atlasBudgetWithSlowValue41 sh m g h p L q ≤ -27/200) else true

theorem atlasBudget41_on_rationalGrid_of (hcheck : checkEveryGridPoint41 = true)
    {sh : Shape41} {m g h : Rat} {p : Fin 6 → Rat} {L : Fin 4 → Rat}
    (hm : m ∈ slowGrid41) (hg : g ∈ slowGrid41) (hh : h ∈ slowGrid41) (hmg : m ≤ g) (hgh : g ≤ h)
    (hp : ∀ i, p i ∈ innerRates41 m g h) (hL : ∀ f, L f ∈ innerRates41 m g h)
    (hc : compatible41 (chartRates41 sh m g h) p L) :
    atlasBudget41 worstSignedCost41 sh m g h p L ≤ -27/200 := by
  have hshape : sh ∈ shapes41 := by cases sh <;> simp [shapes41]
  have hg' : g ∈ slowGrid41.filter (fun q => decide (m ≤ q)) :=
    List.mem_filter.mpr ⟨hg,decide_eq_true hmg⟩
  have hh' : h ∈ slowGrid41.filter (fun q => decide (g ≤ q)) :=
    List.mem_filter.mpr ⟨hh,decide_eq_true hgh⟩
  have hp' : p ∈ rateVectors 6 (pChoices41 m g h sh) := by
    apply (mem_rateVectors ..).mpr
    intro i
    exact List.mem_filter.mpr ⟨hp i,decide_eq_true (hc.2.1 i).2.2.2⟩
  have hL' : L ∈ rateVectors 4 (slackChoices41 m g h sh) := by
    apply (mem_rateVectors ..).mpr
    intro i
    exact List.mem_filter.mpr ⟨hL i,decide_eq_true (hc.2.2 i).2.1⟩
  have hs := List.all_eq_true.mp hcheck sh hshape
  have hm₂ := List.all_eq_true.mp hs m hm
  have hg₂ := List.all_eq_true.mp hm₂ g hg'
  have hh₂ := List.all_eq_true.mp hg₂ h hh'
  have hL₂ := List.all_eq_true.mp hh₂ L hL'
  have hentry := List.all_eq_true.mp hL₂ p hp'
  have hslack (f : Fin 4) := (hc.2.2 f).2.2
  rw [if_pos hslack] at hentry
  exact of_decide_eq_true hentry

theorem everyGridPoint41_checked : checkEveryGridPoint41 = true := by decide +native

theorem atlasBudget41_on_rationalGrid {sh : Shape41} {m g h : Rat} {p : Fin 6 → Rat} {L : Fin 4 → Rat}
    (hm : m ∈ slowGrid41) (hg : g ∈ slowGrid41) (hh : h ∈ slowGrid41) (hmg : m ≤ g) (hgh : g ≤ h)
    (hp : ∀ i, p i ∈ innerRates41 m g h) (hL : ∀ f, L f ∈ innerRates41 m g h)
    (hc : compatible41 (chartRates41 sh m g h) p L) :
    atlasBudget41 worstSignedCost41 sh m g h p L ≤ -27/200 :=
  atlasBudget41_on_rationalGrid_of everyGridPoint41_checked hm hg hh hmg hgh hp hL hc

end SpinSummability.CutBudget
