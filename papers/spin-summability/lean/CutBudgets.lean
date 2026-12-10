import Mathlib.Tactic

/-! The dyadic decay powers for the mixed daughters in the broad cut
calculations of SPINFOAM_CUT_FULL_WIDTH_32.md and SPINFOAM_CUT_FULL_WIDTH_41.md. -/
namespace SpinSummability
namespace CutBudget

def least {R : Type*} [LinearOrder R] [OfNat R 100] (xs : List R) : R :=
  xs.foldl min 100

section
variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

structure TrianglePowers (R : Type*) where
  compact : R
  slowSingleton : R
  fastSingleton : R
  split : R
  diamondFast : R
  diamondSlow : R
  complete : R

def trianglePowers (h v L : R) (r : Fin 3 → R) : TrianglePowers R :=
  let U : Fin 3 → R := ![v,h,h]
  let f := fun i => (U i+r i-1)/2
  let w := fun i => min (1/2) (1-(U i+r i)/2)
  let g := fun i => (U i-r i)/2
  let fD := (v+L-h)/2
  let wD := min (h/2) (h-(v+L)/2)
  let gD := (v-L)/2
  let angleD := fun (i j : Fin 3) => if i = 0 ∨ j = 0 then gD else wD
  let q := r 0+r 1+r 2
  let annuli := 3+2*v+3*h-(q+L)/2-max 0 (f 0)-max 0 (f 1)-max 0 (f 2)-max 0 fD
  let thirds := (2*U 0+r 0-2 + (2*U 1+r 1-2) + (2*U 2+r 2-2) + 2*v+L-2*h)/4
  let others : List (Fin 3 × Fin 3 × Fin 3) := [(0,1,2),(1,0,2),(2,0,1)]
  let choices := others.flatMap fun (i,j,k) => [(i,j,k),(i,k,j)]
  let fastDiamond := fun (i b c : Fin 3) =>
    let root := 4+U i+h+(r b+r c+L)/2
    [root,
      root-(99/100)*(U i-r i)+(93/100)*(2*g i+g c+angleD i c),
      4+U c+h+(r i+r b+L)/2,
      4+U i+U c+q/2]
  let slowDiamond := fun (i j k : Fin 3) =>
    let root := 4+h+U i+(L+r j+r k)/2
    [root,
      root-(99/100)*(2-U i-r i)+(93/100)*(2*w i+w j+w k),
      4+h+U i+f i+(L+min (r j) (r k))/2]
  ⟨4+2*h+r 0+max (r 1) (r 2), 4+2*h+(r 0+max (r 1) (r 2)+L)/2,
   least (others.map fun (i,j,k) => 4+2*h+r i/2+min (r j) (r k)+fD),
   least (others.map fun (i,j,k) => 4+h+U i+min (r j) (r k)/2+f i+L/2),
   least (choices.flatMap fun (i,j,k) => fastDiamond i j k),
   least (others.flatMap fun (i,j,k) => slowDiamond i j k),
   3+h+(q+L)/2+(annuli+thirds)/4⟩

def triangleDecay (h v L : R) (r : Fin 3 → R) : R :=
  let t := trianglePowers h v L r
  least [t.compact,t.slowSingleton,t.fastSingleton,t.split,t.diamondFast,t.diamondSlow,t.complete]

structure SquarePowers (R : Type*) where
  compact : R
  splitSlow : R
  splitFast : R
  triple : R
  diamondSlow : R
  diamondFast : R
  complete : R

def squarePowers (u v : R) (r : Fin 4 → R) : SquarePowers R :=
  let U : Fin 4 → R := ![u,u,v,v]
  let mate : Fin 4 → Fin 4 := ![1,0,3,2]
  let nodes : List (Fin 4 × Fin 4 × Fin 4 × Fin 4) :=
    [(0,1,2,3),(1,0,2,3),(2,3,0,1),(3,2,0,1)]
  let q := r 0+r 1+r 2+r 3
  let f := fun i => (U i+r i-1)/2
  let w := fun i => min (1/2) (1-(U i+r i)/2)
  let g := fun i => (U i-r i)/2
  let third := (4*(u+v)+q-8)/16
  let complete := 5+(u+v)/2+(3/8)*q-(max 0 (f 0)+max 0 (f 1)+max 0 (f 2)+max 0 (f 3))/4+third
  let splitSlow := fun b j => 2+2*(u+v)+(r b+r (mate j))/2+f j
  let diamondSlow := fun i b c d =>
    let root := 4+2*U i+(q-r i)/2
    let spare := fun j => 3+U j+2*U i+f i+(r b+r (mate j))/2
    [root,root-(99/100)*(2-U i-r i)+(93/100)*(2*w i+g c+g d),spare c,spare d]
  let diamondFast := fun i b c d =>
    let root := 5+U i+(q-r i)/2
    let spare := fun j => root-(99/100)*(U i-r i)+(93/100)*(2*g i+g b+w j)
    [root,5+U i+(q-r b)/2,6+(q-r c)/2,6+(q-r d)/2,spare c,spare d]
  let lowTwo := fun x y z => min (x+y) (min (x+z) (y+z))
  ⟨6+max (r 0) (r 1)+max (r 2) (r 3),
   least (nodes.flatMap fun (_,b,c,d) => [splitSlow b c,splitSlow b d]),
   least (nodes.map fun (i,_,_,_) => 6+(q-r i)/2),
   least (nodes.map fun (i,b,c,d) => 4+2*U c+lowTwo (f b) (f c) (f d)+r i/2),
   least (nodes.flatMap fun (i,b,c,d) => diamondSlow i b c d),
   least (nodes.flatMap fun (i,b,c,d) => diamondFast i b c d),
   complete⟩

/-- At the overlap face use the weaker of the two adjacent decay traces. -/
def squareSwitch32 (slow old short : R) : R :=
  if slow < 1/2 then short
  else if slow = 1/2 then min ((old+short)/2) short
  else (old+short)/2

def squareDecay32 (u v : R) (r : Fin 4 → R) : R :=
  let q := squarePowers u v r
  let U : Fin 4 → R := ![u,u,v,v]
  let beta := fun i => (1+min 1 (2-U i-r i))/2
  let p1 := min (r 0) (r 1)
  let p2 := min (r 2) (r 3)
  let f1 := (u+p1-1)/2
  let f2 := (v+p2-1)/2
  let base := 4+(3/10)*(beta 0+beta 1+beta 2+beta 3)+(max (r 0) (r 1)+max (r 2) (r 3))/2
  let shortBoth := base+f1+f2
  let shortOne := base+min (p1/2+f2) (p2/2+f1)
  least [q.compact,(q.triple+6+min p1 p2/2)/2,q.splitFast,
    squareSwitch32 (min u v) q.splitSlow shortBoth,
    squareSwitch32 (min u v) q.diamondSlow shortOne,q.diamondFast,q.complete]

/-- Sorted edge forest. A merge replaces the label of the entire old
component; component identifiers themselves do not depend on the rates. -/
def forestEdges {n l : ℕ} (edges : List (Fin n × Fin n × Fin l)) :
    List (Fin l) :=
  (edges.foldl (fun (state : (Fin n → Fin n) × List (Fin l)) (i,j,e) =>
    let a := state.1 i
    let b := state.1 j
    if a = b then state else
      ((fun k => if state.1 k = a then b else state.1 k), e :: state.2)) (id, [])).2

def treeCost {n l : ℕ} (edges : List (Fin n × Fin n × Fin l)) (p : Fin l → R) : R :=
  let sorted := edges.mergeSort fun a b => decide (p a.2.2 ≤ p b.2.2)
  ((forestEdges sorted).map p).sum

/-- Endpoints are ordered by the nine mixed old triples. Vertex and
endpoint indices here start at zero. -/
def crossGraph32 : List (Fin 6 × Fin 6 × Fin 9) :=
  [(0,1,2),(0,2,5),(0,3,0),(1,2,7),(1,4,1),(2,5,4),(3,4,3),(3,5,6),(4,5,8)]

def mixedOwner32 : Fin 9 → Fin 4 := ![0,0,1,1,0,2,2,3,3]

def fastRow32 (p : Fin 9 → R) (which : Bool) : Fin 3 → R :=
  if which then ![p 3,p 6,p 8] else ![p 2,p 5,p 7]

def ratesSortedSquare (a b c d : R) : Fin 4 → R := ![min a b, max a b, min c d,max c d]

/-- A single layout is used by both the closed budget and the memoized audit. -/
def squareRows32 (v h : R) (p : Fin 9 → R) : List (R × (Fin 4 → R)) :=
  [(h,ratesSortedSquare (p 1) (p 4) (p 7) (p 8)),
    (h,ratesSortedSquare (p 0) (p 4) (p 5) (p 6)),
    (v,ratesSortedSquare (p 0) (p 1) (p 2) (p 3))]

def broadSquare32 (u v h : R) (p : Fin 9 → R) : R :=
  ((squareRows32 v h p).map fun (s,r) => squareDecay32 u s r).sum

def broadTriangle32 (v h L : R) (p : Fin 9 → R) : R :=
  triangleDecay h v L (fastRow32 p false) + triangleDecay h v L (fastRow32 p true)

def shellNumerator32 (u v h : R) (p : Fin 9 → R) : R :=
  let U : Fin 4 → R := ![u,v,h,h]
  16 + 5*(u+v+2*h) + treeCost crossGraph32 p
    + ((List.ofFn p).sum)/2 - (List.ofFn fun i => U (mixedOwner32 i)).sum - 2*h - v

def broadBudget32 (u v h L : R) (p : Fin 9 → R) : R :=
  shellNumerator32 u v h p + 3*L/2 - broadSquare32 u v h p - broadTriangle32 v h L p

def rowMax32 (p : Fin 9 → R) (which : Bool) : R :=
  let r := fastRow32 p which
  max (r 0) (max (r 1) (r 2))

def compatible32 (u v h L : R) (p : Fin 9 → R) : Prop :=
  9/50 ≤ u ∧ u ≤ 1 ∧ 6/25 ≤ v ∧ v ≤ h ∧ h ≤ 1 ∧
    0 ≤ L ∧ L ≤ v ∧ L ≤ rowMax32 p false ∧ L ≤ rowMax32 p true ∧
    ∀ i, 0 ≤ p i ∧ p i ≤ (![u,v,h,h] : Fin 4 → R) (mixedOwner32 i)

/-- The large-label width and the extra ray power are charged once each.
The former replaces the width `h` by `L`, not the width `v`. -/
theorem slowSlackLedger32 (h v L : R) :
    (-h-v/2) - (h-L) - (v-L)/2 = -2*h-v+3*L/2 := by ring

end

def grid32 : List Rat := [0, 9/50, 6/25, 1/2, 1]

def rateVectors {α : Type*} : (n : ℕ) → (Fin n → List α) → List (Fin n → α)
  | 0, _ => [Fin.elim0]
  | n+1, options =>
    let tail := rateVectors n (fun i => options i.succ)
    (options 0).flatMap fun x => tail.map (Fin.cons x)

/-- Enumerating the admissible choices at each coordinate misses no vector,
including when some of the candidate levels coincide. -/
theorem mem_rateVectors {α : Type*} (n : ℕ) (opts : Fin n → List α) (p : Fin n → α) :
    p ∈ rateVectors n opts ↔ ∀ i, p i ∈ opts i := by
  induction n with
  | zero =>
    have he : p = Fin.elim0 := funext (fun i => i.elim0)
    simp [rateVectors, he]
  | succ n ih =>
    rw [rateVectors, List.mem_flatMap]
    constructor
    · rintro ⟨x,hx,hp⟩
      obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
      intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa using hx
      · simpa using (ih (fun k => opts k.succ) q).mp hq j
    · intro h
      refine ⟨p 0,h 0,List.mem_map.mpr ⟨Fin.tail p, ?_, Fin.cons_self_tail p⟩⟩
      exact (ih (fun k => opts k.succ) (Fin.tail p)).mpr (fun i => h i.succ)

def rowFlip32 : Fin 9 → Fin 9 := ![0,1,3,2,4,6,5,8,7]

def lexLE : List Rat → List Rat → Bool
  | [], _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs =>
    if a < b then true else if a > b then false else lexLE as bs

structure GridSummary where
  worst : Rat := -100
  checked : ℕ := 0
  deriving Inhabited

def GridSummary.include (s : GridSummary) (e : Rat) : GridSummary :=
  ⟨max s.worst e, s.checked+1⟩

def gridAudit32 : GridSummary := Id.run do
  let mut stats : GridSummary := {}
  let mut squares : Std.HashMap (List Rat) Rat := {}
  let mut triangles : Std.HashMap (List Rat) Rat := {}
  let mut trees : Std.HashMap (List Rat) Rat := {}
  for u in grid32.filter (fun x => decide (9/50 ≤ x)) do
    for v in grid32.filter (fun x => decide (6/25 ≤ x)) do
      for h in grid32.filter (fun x => decide (v ≤ x)) do
        let inner := ([0,u,v,h] : List Rat).eraseDups
        let U : Fin 4 → Rat := ![u,v,h,h]
        let choices := fun i => inner.filter (fun x => decide (x ≤ U (mixedOwner32 i)))
        for p in rateVectors 9 choices do
          if lexLE (List.ofFn p) (List.ofFn (p ∘ rowFlip32)) then
            let mut square := 0
            for (s,r) in squareRows32 v h p do
              let key := u :: s :: List.ofFn r
              match squares[key]? with
              | some q => square := square + q
              | none =>
                let q := squareDecay32 u s r
                squares := squares.insert key q
                square := square + q
            let key := List.ofFn p
            let tree ← match trees[key]? with
              | some q => pure q
              | none => do
                let q := treeCost crossGraph32 p
                trees := trees.insert key q
                pure q
            let base := 16 + 5*(u+v+2*h) + tree + key.sum/2
              - (List.ofFn fun i => U (mixedOwner32 i)).sum - 2*h - v - square
            let upper := min v (min (rowMax32 p false) (rowMax32 p true))
            for L in inner.filter (fun x => decide (x ≤ upper)) do
              let mut triangle := 0
              for b in [false,true] do
                let r := fastRow32 p b
                let key := v :: h :: L :: List.ofFn r
                match triangles[key]? with
                | some q => triangle := triangle + q
                | none =>
                  let q := triangleDecay h v L r
                  triangles := triangles.insert key q
                  triangle := triangle + q
              stats := stats.include (base + 3*L/2 - triangle)
  return stats

theorem grid32_exact : gridAudit32.worst = -59/200 ∧ gridAudit32.checked = 233204 := by
  decide +native

/-- The maximizing profile reported by the finite enumeration. -/
theorem witness32 :
    broadBudget32 (R := Rat) (9/50) 1 1 1 ![9/50,9/50,1,1,9/50,1,1,1,1] = -59/200 := by
  decide +native

inductive Shape41 | star | square | diamond
  deriving DecidableEq, BEq, Inhabited

def graph41 : List (Fin 4 × Fin 4 × Fin 6) :=
  [(0,1,0),(0,2,1),(0,3,2),(1,2,3),(1,3,4),(2,3,5)]

def face41 : Fin 4 → List (Fin 6) :=
  ![[3,4,5],[1,2,5],[0,2,4],[0,1,3]]

def profile41 {R : Type*} (m g h : R) : Shape41 → List R
  | .star => [h,h,h,m,g,g]
  | .square => [m,h,h,h,h,g]
  | .diamond => [m,h,h,h,h,h]

section
variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

def core41 (m g h : R) : Shape41 → R
  | .star => min ((15*h+7*g+2*m)/4) (4*h+(3*m+g)/2)
  | .square => min (3*h+3*(m+g)/2) (4*h+2*m)
  | .diamond => 4*h+2*m

def outer41 (v h L : R) (r : Fin 3 → R) : R :=
  if v = h then least ([0,1,2] |>.map fun i : Fin 3 =>
    triangleDecay h h L ![r i,r (i+1),r (i+2)])
  else triangleDecay h v L r

/-- Retain the weakest spare contribution over the six possible distinct
pairs of nodes. This definition does not need an angle ordering. -/
def spare41 (L : Fin 4 → R) : R :=
  min (min ((L 0+L 1)/2) ((L 0+L 2)/2))
    (min (min ((L 0+L 3)/2) ((L 1+L 2)/2)) (min ((L 1+L 3)/2) ((L 2+L 3)/2)))

omit [IsStrictOrderedRing R] in
theorem spare41_le_pair (L : Fin 4 → R) (i j : Fin 4) (hne : i ≠ j) :
    spare41 L ≤ (L i+L j)/2 := by
  fin_cases i <;> fin_cases j <;> simp_all [spare41, add_comm]
  all_goals exact Or.inl (Or.inl (le_of_eq (congrArg (fun z : R => z/2) (add_comm (L 0) (L 1)))))

theorem spare41_le_long_average (L : Fin 4 → R) :
    spare41 L ≤ (L 0+L 1+L 2+L 3)/4 := by
  have h01 := spare41_le_pair L 0 1 (by decide)
  have h23 := spare41_le_pair L 2 3 (by decide)
  linarith

/-- The signed-basis and angular-tree costs are distinct. The subtraction
of `∑ hᵢ + ∑ vᵢ` is the kernel prefactor, and `inner` and `outer`
are separate decay gains. -/
def broadBudget41 (U : List R) (p : Fin 6 → R) (L : Fin 4 → R)
    (v h : Fin 4 → R) (slowCount inner outer : R) : R :=
  11+3*U.sum+slowCount+treeCost graph41 p+(List.ofFn p).sum/2
    -(List.ofFn h).sum-(List.ofFn v).sum+(List.ofFn L).sum/2-inner-outer

end

def signedRows41 (sign : Fin 4 → Fin 3) : Fin 10 → Array Nat := fun i =>
  (List.ofFn fun j : Fin 6 =>
    if i.val < 6 then if i.val = j.val then 1 else 0
    else
      let face : Fin 4 := ⟨i.val-6, by omega⟩
      let row := face41 face
      if row[(sign face).val]? = some j then 4 else if row.contains j then 1 else 0).toArray

def greedyBasis41 (rows : Fin 10 → Array Nat) (order : List (Fin 10)) : List (Fin 10) := Id.run do
  let mut pivots : Array (Array Nat) := Array.replicate 6 (Array.replicate 6 0)
  let mut basis := []
  for i in order do
    let mut a := rows i
    for j in [:6] do
      if a[j]! != 0 then
        if (pivots[j]!)[j]! = 0 then
          let inv := #[0,1,3,2,4][a[j]!]!
          pivots := pivots.set! j (a.map fun x => x*inv%5)
          basis := i :: basis
          break
        else
          let pivot := pivots[j]!
          let b := a[j]!
          a := (List.range 6 |>.map fun k => (a[k]!+25-b*pivot[k]!)%5).toArray
    if basis.length = 6 then break
  return basis

def allSigns41 : List (Fin 4 → Fin 3) := rateVectors 4 (fun _ => [0,1,2])

def stableOrders41 (U : List Rat) : List (List (Fin 6)) :=
  ((List.ofFn (id : Fin 4 → Fin 4)).permutations).filterMap fun perm =>
    let order := graph41.map fun (i,j,_) =>
      let a := min perm[i.val]! perm[j.val]!
      let b := max perm[i.val]! perm[j.val]!
      (graph41.find? fun (x,y,_) => x = a && y = b).map (fun e => e.2.2) |>.getD 0
    if order.map (fun j => U[j.val]!) = U then some order else none

def gridAudit41 : GridSummary := Id.run do
  let levels : List Rat := [9/100,1]
  let shapes : List Shape41 := [.star,.square,.diamond]
  let profiles := (levels.flatMap fun m => levels.flatMap fun g => levels.flatMap fun h =>
    if m ≤ g ∧ g ≤ h then shapes.map fun sh => (profile41 m g h sh,sh) else []).eraseDups
  let mut stats : GridSummary := {}
  let mut cache : Std.HashMap (List Rat) Rat := {}
  for (U,sh) in profiles do
    let rows := fun f : Fin 4 => (face41 f).mergeSort (fun a b => decide (U[a.val]! ≤ U[b.val]!))
    let v := fun f : Fin 4 => U[(rows f)[0]!.val]!
    let h := fun f : Fin 4 => U[(rows f)[1]!.val]!
    let hs := U.foldl max 0
    let g := match sh with | .star => U[4]! | .square => U[5]! | .diamond => hs
    let core := core41 (least U) g hs sh
    let axis := (0::U).eraseDups
    let stable := stableOrders41 U
    for p in rateVectors 6 (fun i => axis.filter (fun x => decide (x ≤ U[i.val]!))) do
      if stable.all (fun s => lexLE (List.ofFn p) (s.map p)) then
        let r := fun (f : Fin 4) (i : Fin 3) => p (rows f)[i.val]!
        let upper := fun f => min (v f) (max (r f 0) (max (r f 1) (r f 2)))
        for L in rateVectors 4 (fun f => axis.filter (fun x => decide (x ≤ upper f))) do
          let w := U ++ List.ofFn L
          let slowCount ← match cache[w]? with
            | some q => pure q
            | none => do
              let order := (List.ofFn (id : Fin 10 → Fin 10)).mergeSort
                (fun a b => decide (w[a.val]! ≤ w[b.val]!))
              let q := allSigns41.foldl (fun z s => max z
                (((greedyBasis41 (signedRows41 s) order).map fun i => w[i.val]!).sum)) 0
              cache := cache.insert w q
              pure q
          let inner := core + spare41 L
          let outer := (List.ofFn fun f => outer41 (v f) (h f) (L f) (r f)).sum
          stats := stats.include (broadBudget41 U p L v h slowCount inner outer)
  return stats

theorem grid41_exact : gridAudit41.worst = -27/200 ∧ gridAudit41.checked = 15670 := by
  decide +native

/-- A single injection into the product of retained lattice windows gives
their product, even when the observations are not independent random
variables. Only the observations in the chosen basis are counted. -/
theorem card_le_observation_windows {α ι : Type*} [Fintype ι] [DecidableEq ι] {s : Finset α}
    (window : ι → Finset ℤ) (observe : α → ι → ℤ)
    (hmem : ∀ a ∈ s, ∀ i, observe a i ∈ window i)
    (hinj : ∀ a ∈ s, ∀ b ∈ s, (∀ i, observe a i = observe b i) → a = b) :
    s.card ≤ ∏ i, (window i).card := by
  let record : s → ((i : ι) → ↥(window i)) :=
    fun a i => ⟨observe a i, hmem a a.property i⟩
  have hf : Function.Injective record := by
    intro a b hab
    apply Subtype.ext
    exact hinj a a.property b b.property (fun i =>
      congrArg (fun rec : ((j : ι) → ↥(window j)) => (rec i : ℤ)) hab)
  simpa only [Fintype.card_coe, Fintype.card_pi] using Fintype.card_le_of_injective record hf

end CutBudget
end SpinSummability
