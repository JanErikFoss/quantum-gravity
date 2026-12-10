import CutInterpolation
import CutMoves

/-! Fix the face ordering on each closed chart, without re-sorting when
two rates meet on a boundary. -/
namespace SpinSummability.CutBudget

open FourPoint

def chartRates41 {R : Type*} (sh : Shape41) (m g h : R) : Fin 6 → R :=
  match sh with
  | .star => ![h,h,h,m,g,g]
  | .square => ![m,h,h,h,h,g]
  | .diamond => ![m,h,h,h,h,h]

def rowSlots41 (sh : Shape41) : Fin 4 → Fin 3 → Fin 6 :=
  match sh with
  | .star => ![![3,4,5],![5,1,2],![4,0,2],![3,0,1]]
  | .square => ![![5,3,4],![5,1,2],![0,2,4],![0,1,3]]
  | .diamond => ![![3,4,5],![1,2,5],![0,2,4],![0,1,3]]

def faceOrder41 (order : List (Fin 4)) (i : Fin 4) : Fin 4 := order[i.val]!

theorem faceIncidence41_checked : vertexOrders41.all (fun order =>
    (List.ofFn (id : Fin 4 → Fin 4)).all (fun i =>
      decide (((face41 i).map (edgeOrder41 order)).Perm (face41 (faceOrder41 order i))))) = true := by
  decide +native

theorem faceIncidence41 (order : List (Fin 4)) (ho : order ∈ vertexOrders41) (i : Fin 4) :
    ((face41 i).map (edgeOrder41 order)).Perm (face41 (faceOrder41 order i)) :=
  of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp faceIncidence41_checked order ho)
    i (List.mem_ofFn.mpr ⟨i,rfl⟩))

theorem chartRates41_profile {R : Type*} (sh : Shape41) (m g h : R) :
    List.ofFn (chartRates41 sh m g h) = profile41 m g h sh := by
  cases sh <;> rfl

theorem chartRates41_map {R S : Type*} (f : R → S) (sh : Shape41) (m g h : R) :
    f ∘ chartRates41 sh m g h = chartRates41 sh (f m) (f g) (f h) := by
  cases sh <;> funext i <;> fin_cases i <;> rfl

section
variable {R : Type*} [LinearOrder R]

theorem faceMin41_layout (sh : Shape41) {m g h : R} (hm : m ≤ g) (hg : g ≤ h) (i : Fin 4) :
    faceMinimum41 (chartRates41 sh m g h) i = chartRates41 sh m g h (rowSlots41 sh i 0) := by
  cases sh <;> fin_cases i <;> first
    | show min m (min g g) = m; rw [min_self,min_eq_left hm]
    | show min h (min h g) = g; rw [min_eq_right hg,min_eq_right hg]
    | show min h (min g h) = g; rw [min_eq_left hg,min_eq_right hg]
    | show min h (min m h) = m; rw [min_eq_left (hm.trans hg),min_eq_right (hm.trans hg)]
    | show min h (min h m) = m; rw [min_eq_right (hm.trans hg),min_eq_right (hm.trans hg)]
    | show min m (min h h) = m; rw [min_self,min_eq_left (hm.trans hg)]
    | show min h (min h h) = h; rw [min_self,min_self]

theorem faceOrdered41_layout (sh : Shape41) {m g h : R} (hm : m ≤ g) (hg : g ≤ h) (i : Fin 4) :
    chartRates41 sh m g h (rowSlots41 sh i 0) ≤ chartRates41 sh m g h (rowSlots41 sh i 1) := by
  cases sh <;> fin_cases i <;> first | exact hm | exact hg | exact hm.trans hg | exact le_rfl

theorem faceTopTied41_layout (sh : Shape41) (m g h : R) (i : Fin 4) :
    chartRates41 sh m g h (rowSlots41 sh i 1) = chartRates41 sh m g h (rowSlots41 sh i 2) := by
  cases sh <;> fin_cases i <;> rfl

theorem chartOldUltra41 (sh : Shape41) {m g h : R} (hm : m ≤ g) (hg : g ≤ h) :
    oldUltra41 (chartRates41 sh m g h) := by
  have hh := hm.trans hg
  intro i
  cases sh <;> fin_cases i <;> simp [UltraFace, face41, chartRates41, le_max_iff, hm, hg, hh]

end

section
variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

theorem le_faceMinimum41_iff (L : R) (U : Fin 6 → R) (i : Fin 4) :
    L ≤ faceMinimum41 U i ↔ ∀ j ∈ face41 i, L ≤ U j := by
  fin_cases i <;> simp [faceMinimum41,face41,le_min_iff,or_assoc]

theorem le_faceMaximum41_iff (L : R) (p : Fin 6 → R) (i : Fin 4) :
    L ≤ faceMaximum41 p i ↔ ∃ j ∈ face41 i, L ≤ p j := by
  fin_cases i <;> simp [faceMaximum41,face41,le_max_iff,or_assoc]

/-- Relabel the fast endpoint and triangle-slack coordinates along with
the six old-label rates. The face incidence certificate is the same for
both kinds of inequalities. -/
theorem compatible41_relabel (order : List (Fin 4)) (ho : order ∈ vertexOrders41)
    {U p : Fin 6 → R} {L : Fin 4 → R} (hc : compatible41 U p L)
    (hu : oldUltra41 (U ∘ edgeOrder41 order)) :
    compatible41 (U ∘ edgeOrder41 order) (p ∘ edgeOrder41 order) (L ∘ faceOrder41 order) := by
  refine ⟨hu,fun i => hc.2.1 (edgeOrder41 order i),?_⟩
  intro i
  have hp := faceIncidence41 order ho i
  obtain ⟨ha,hb,hd⟩ := hc.2.2 (faceOrder41 order i)
  refine ⟨ha,(le_faceMinimum41_iff ..).mpr ?_,(le_faceMaximum41_iff ..).mpr ?_⟩
  · intro j hj
    exact (le_faceMinimum41_iff ..).mp hb _ (hp.subset (List.mem_map.mpr ⟨j,hj,rfl⟩))
  · obtain ⟨j,hj,hL⟩ := (le_faceMaximum41_iff ..).mp hd
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp (hp.symm.subset hj)
    exact ⟨k,hk,hL⟩

/-- At fixed symbolic heavy slots allow either heavy ordering. Taking the
weaker decay avoids reliance on the pivot used to break a newly tied face. -/
def outerStable41 (v h L : R) (p : Fin 3 → R) : R :=
  min (outer41 v h L p) (outer41 v h L ![p 0,p 2,p 1])

theorem outerStable41_secant {t : R} (ht : 0 < t) (hu : t < 1)
    (vl hl Ll vr hr Lr : R) (l r : Fin 3 → R) (hord : SameRateOrder l r)
    (hvl : vl ≤ hl) (hvr : vr ≤ hr) :
    lowerSecant t (outerStable41 vl hl Ll l)
      (outerStable41 (blendRate t vl vr) (blendRate t hl hr) (blendRate t Ll Lr)
        (fun i => blendRate t (l i) (r i))) (outerStable41 vr hr Lr r) := by
  let swap : Fin 3 → Fin 3 := ![0,2,1]
  have hswap (p : Fin 3 → R) : (p ∘ swap) = ![p 0,p 2,p 1] := by
    funext i
    fin_cases i <;> rfl
  simp only [outerStable41, ← hswap, Function.comp_def]
  apply lowerSecant_min ht.le hu.le
  · exact outer41_secant ht hu vl hl Ll vr hr Lr l r hord hvl hvr
  · exact outer41_secant ht hu vl hl Ll vr hr Lr (l ∘ swap) (r ∘ swap)
      (fun i j => hord (swap i) (swap j)) hvl hvr

end

end SpinSummability.CutBudget
