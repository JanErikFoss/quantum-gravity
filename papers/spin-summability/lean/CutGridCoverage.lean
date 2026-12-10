import CutBudgets
import CutMemo

/-! A finite bound with an explicit interface for arbitrary compatible
grid points, rather than just an assertion about an aggregate score. -/
namespace SpinSummability.CutBudget

def upperSlack32 (v : Rat) (p : Fin 9 → Rat) : Rat :=
  min v (min (rowMax32 p false) (rowMax32 p true))

def innerRates32 (u v h : Rat) : List Rat := ([0,u,v,h] : List Rat).eraseDups

def choices32 (u v h : Rat) (i : Fin 9) : List Rat :=
  (innerRates32 u v h).filter (fun q => decide (q ≤ (![u,v,h,h] : Fin 4 → Rat) (mixedOwner32 i)))

/-- Check both representatives when necessary. The coverage theorem does
not assume any symmetry of the ledger or correctness of its memoization. -/
def checkEveryGridPoint32 : Bool :=
  (grid32.filter (fun u => decide (9/50 ≤ u))).all fun u =>
  (grid32.filter (fun v => decide (6/25 ≤ v))).all fun v =>
  (grid32.filter (fun h => decide (v ≤ h))).all fun h =>
  (rateVectors 9 (choices32 u v h)).all fun p =>
  ((innerRates32 u v h).filter (fun L => decide (L ≤ upperSlack32 v p))).all fun L =>
    decide (broadBudget32 u v h L p ≤ -59/200)

private structure GridPoint32 where
  u : Rat
  v : Rat
  h : Rat
  L : Rat
  p : Fin 9 → Rat

private def gridPoints32 : List GridPoint32 :=
  (grid32.filter (fun u => decide (9/50 ≤ u))).flatMap fun u =>
  (grid32.filter (fun v => decide (6/25 ≤ v))).flatMap fun v =>
  (grid32.filter (fun h => decide (v ≤ h))).flatMap fun h =>
  (rateVectors 9 (choices32 u v h)).flatMap fun p =>
  ((innerRates32 u v h).filter (fun L => decide (L ≤ upperSlack32 v p))).map fun L =>
    ⟨u,v,h,L,p⟩

private def decodeGrid {n : ℕ} (q : List Rat) (i : Fin n) : Rat := q[i.val]!

private theorem decodeGrid_ofFn {n : ℕ} (f : Fin n → Rat) : decodeGrid (List.ofFn f) = f := by
  funext i
  have hi : i.val < (List.ofFn f).length := by simp
  unfold decodeGrid
  rw [getElem!_pos (List.ofFn f) i.val hi, List.getElem_ofFn]

private def treeKey32 (key : List Rat) : Rat := treeCost crossGraph32 (decodeGrid key)

private def squareKey32 (key : Rat × Rat × List Rat) : Rat :=
  squareDecay32 key.1 key.2.1 (decodeGrid key.2.2)

private def triangleKey32 (key : Rat × Rat × Rat × List Rat) : Rat :=
  triangleDecay key.1 key.2.1 key.2.2.1 (decodeGrid key.2.2.2)

private structure MemoGrid32 where
  trees : CheckedMemo treeKey32
  squares : CheckedMemo squareKey32
  triangles : CheckedMemo triangleKey32

private def MemoGrid32.empty : MemoGrid32 :=
  ⟨CheckedMemo.empty _,CheckedMemo.empty _,CheckedMemo.empty _⟩

private def squareCosts32 (u : Rat) : List (Rat × (Fin 4 → Rat)) → CheckedMemo squareKey32 → Rat × CheckedMemo squareKey32
  | [], c => (0,c)
  | (v,r)::rs, c =>
    let a := c.get (u,v,List.ofFn r)
    let b := squareCosts32 u rs a.2
    (a.1+b.1,b.2)

private theorem squareCosts32_value (u : Rat) (rs : List (Rat × (Fin 4 → Rat))) (c : CheckedMemo squareKey32) :
    (squareCosts32 u rs c).1 = (rs.map fun (v,r) => squareDecay32 u v r).sum := by
  induction rs generalizing c with
  | nil => rfl
  | cons a rs ih =>
    obtain ⟨v,r⟩ := a
    simp only [squareCosts32, CheckedMemo.get_value,ih,squareKey32,decodeGrid_ofFn,List.map_cons,List.sum_cons]

private def scoreMemo32 (a : GridPoint32) (m : MemoGrid32) : Rat × MemoGrid32 :=
  let T := m.trees.get (List.ofFn a.p)
  let S := squareCosts32 a.u (squareRows32 a.v a.h a.p) m.squares
  let D₁ := m.triangles.get (a.h,a.v,a.L,List.ofFn (fastRow32 a.p false))
  let D₂ := D₁.2.get (a.h,a.v,a.L,List.ofFn (fastRow32 a.p true))
  let U : Fin 4 → Rat := ![a.u,a.v,a.h,a.h]
  (16 + 5*(a.u+a.v+2*a.h)+T.1+(List.ofFn a.p).sum/2
      -(List.ofFn fun i => U (mixedOwner32 i)).sum-2*a.h-a.v+3*a.L/2-S.1-(D₁.1+D₂.1),
    ⟨T.2,S.2,D₂.2⟩)

private theorem scoreMemo32_value (a : GridPoint32) (m : MemoGrid32) :
    (scoreMemo32 a m).1 = broadBudget32 a.u a.v a.h a.L a.p := by
  simp only [scoreMemo32, CheckedMemo.get_value, squareCosts32_value, treeKey32,triangleKey32,
    decodeGrid_ofFn,broadBudget32,shellNumerator32,broadSquare32,broadTriangle32]

private def checkMemo32 (a : GridPoint32) (m : MemoGrid32) : Bool × MemoGrid32 :=
  let r := scoreMemo32 a m
  (decide (r.1 ≤ -59/200), r.2)

def checkEveryGridPoint32Fast : Bool := allWithMemo checkMemo32 gridPoints32 MemoGrid32.empty

/-- The memoized checker is proved equal to the direct check on the same
points and the same shell ledger. -/
theorem checkEveryGridPoint32Fast_eq : checkEveryGridPoint32Fast = checkEveryGridPoint32 := by
  unfold checkEveryGridPoint32Fast
  rw [allWithMemo_eq checkMemo32 (fun a => decide (broadBudget32 a.u a.v a.h a.L a.p ≤ -59/200))
    (fun a m => by simp only [checkMemo32,scoreMemo32_value])]
  simp only [gridPoints32,checkEveryGridPoint32,List.all_flatMap,List.all_map]
  rfl

private theorem broadBudget32_on_rationalGrid_of (hcheck : checkEveryGridPoint32 = true)
    {u v h L : Rat} {p : Fin 9 → Rat}
    (hu : u ∈ grid32) (hv : v ∈ grid32) (hh : h ∈ grid32)
    (hL : L ∈ innerRates32 u v h) (hp : ∀ i, p i ∈ innerRates32 u v h)
    (hc : compatible32 u v h L p) : broadBudget32 u v h L p ≤ -59/200 := by
  obtain ⟨hu0,_,hv0,hvh,_,_,hLv,hLr₁,hLr₂,hpmax⟩ := hc
  have hpv : p ∈ rateVectors 9 (choices32 u v h) := by
    rw [mem_rateVectors]
    intro i
    exact List.mem_filter.mpr ⟨hp i, decide_eq_true (hpmax i).2⟩
  have hlmax : L ≤ upperSlack32 v p := le_min hLv (le_min hLr₁ hLr₂)
  have hu' : u ∈ grid32.filter (fun q => decide (9/50 ≤ q)) :=
    List.mem_filter.mpr ⟨hu,decide_eq_true hu0⟩
  have hv' : v ∈ grid32.filter (fun q => decide (6/25 ≤ q)) :=
    List.mem_filter.mpr ⟨hv,decide_eq_true hv0⟩
  have hh' : h ∈ grid32.filter (fun q => decide (v ≤ q)) :=
    List.mem_filter.mpr ⟨hh,decide_eq_true hvh⟩
  have hL' : L ∈ (innerRates32 u v h).filter (fun q => decide (q ≤ upperSlack32 v p)) :=
    List.mem_filter.mpr ⟨hL,decide_eq_true hlmax⟩
  have a := List.all_eq_true.mp hcheck u hu'
  have b := List.all_eq_true.mp a v hv'
  have c := List.all_eq_true.mp b h hh'
  have d := List.all_eq_true.mp c p hpv
  exact of_decide_eq_true (List.all_eq_true.mp d L hL')

theorem everyGridPoint32_checked : checkEveryGridPoint32 = true := by
  rw [← checkEveryGridPoint32Fast_eq]
  decide +native

theorem broadBudget32_on_rationalGrid {u v h L : Rat} {p : Fin 9 → Rat}
    (hu : u ∈ grid32) (hv : v ∈ grid32) (hh : h ∈ grid32)
    (hL : L ∈ innerRates32 u v h) (hp : ∀ i, p i ∈ innerRates32 u v h)
    (hc : compatible32 u v h L p) : broadBudget32 u v h L p ≤ -59/200 :=
  broadBudget32_on_rationalGrid_of everyGridPoint32_checked hu hv hh hL hp hc

end SpinSummability.CutBudget
