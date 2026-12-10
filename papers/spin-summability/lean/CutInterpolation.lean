import Chambers
import CutBudgets

/-! Continuous rate interpolation for the full-width cut ledgers. -/
namespace SpinSummability.CutBudget

open FourPoint

section
variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

def upperSecant (t l m r : R) : Prop := m ≤ (1-t)*l+t*r

theorem low_sub_up {t a b c d e f : R}
    (hx : lowerSecant t a b c) (hy : upperSecant t d e f) :
    lowerSecant t (a-d) (b-e) (c-f) := by
  unfold lowerSecant upperSecant at *
  linarith only [hx, hy]

theorem low_mul {t a b c k : R} (hk : 0 ≤ k) (h : lowerSecant t a b c) :
    lowerSecant t (k*a) (k*b) (k*c) := by
  unfold lowerSecant at *
  have h' := mul_le_mul_of_nonneg_left h hk
  linarith only [h']

theorem low_div {t a b c k : R} (hk : 0 ≤ k) (h : lowerSecant t a b c) :
    lowerSecant t (a/k) (b/k) (c/k) := by
  simpa only [div_eq_mul_inv, mul_comm _ k⁻¹] using low_mul (inv_nonneg.mpr hk) h

theorem up_add {t a b c d e f : R}
    (hx : upperSecant t a b c) (hy : upperSecant t d e f) :
    upperSecant t (a+d) (b+e) (c+f) := by
  unfold upperSecant at *
  linarith only [hx,hy]

theorem up_mul {t a b c k : R} (hk : 0 ≤ k) (h : upperSecant t a b c) :
    upperSecant t (k*a) (k*b) (k*c) := by
  unfold upperSecant at *
  have h' := mul_le_mul_of_nonneg_left h hk
  linarith only [h']

theorem up_div {t a b c k : R} (hk : 0 ≤ k) (h : upperSecant t a b c) :
    upperSecant t (a/k) (b/k) (c/k) := by
  simpa only [div_eq_mul_inv, mul_comm _ k⁻¹] using up_mul (inv_nonneg.mpr hk) h

theorem up_max {t a b c d e f : R} (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hx : upperSecant t a b c) (hy : upperSecant t d e f) :
    upperSecant t (max a d) (max b e) (max c f) := by
  unfold upperSecant at *
  apply max_le
  · exact hx.trans (add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) (sub_nonneg.mpr ht'))
      (mul_le_mul_of_nonneg_left (le_max_left _ _) ht))
  · exact hy.trans (add_le_add (mul_le_mul_of_nonneg_left (le_max_right _ _) (sub_nonneg.mpr ht'))
      (mul_le_mul_of_nonneg_left (le_max_right _ _) ht))

/-- An affine maximum when the same input is weakly largest at both
ends of the segment. The endpoints may gain new equalities. -/
theorem max_blend {t l₁ l₂ r₁ r₂ : R} (ht : 0 ≤ t) (ht' : t ≤ 1)
    (h : (l₁ ≤ l₂ ∧ r₁ ≤ r₂) ∨ (l₂ ≤ l₁ ∧ r₂ ≤ r₁)) :
    max ((1-t)*l₁+t*r₁) ((1-t)*l₂+t*r₂) =
      (1-t)*max l₁ l₂+t*max r₁ r₂ := by
  rcases h with ⟨hl,hr⟩ | ⟨hl,hr⟩
  · have hm := add_le_add (mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr ht'))
        (mul_le_mul_of_nonneg_left hr ht)
    rw [max_eq_right hl, max_eq_right hr, max_eq_right hm]
  · have hm := add_le_add (mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr ht'))
        (mul_le_mul_of_nonneg_left hr ht)
    rw [max_eq_left hl, max_eq_left hr, max_eq_left hm]

theorem min_blend {t l₁ l₂ r₁ r₂ : R} (ht : 0 ≤ t) (ht' : t ≤ 1)
    (h : (l₁ ≤ l₂ ∧ r₁ ≤ r₂) ∨ (l₂ ≤ l₁ ∧ r₂ ≤ r₁)) :
    min ((1-t)*l₁+t*r₁) ((1-t)*l₂+t*r₂) =
      (1-t)*min l₁ l₂+t*min r₁ r₂ := by
  rcases h with ⟨hl,hr⟩ | ⟨hl,hr⟩
  · have hm := add_le_add (mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr ht'))
        (mul_le_mul_of_nonneg_left hr ht)
    rw [min_eq_left hl, min_eq_left hr, min_eq_left hm]
  · have hm := add_le_add (mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr ht'))
        (mul_le_mul_of_nonneg_left hr ht)
    rw [min_eq_right hl, min_eq_right hr, min_eq_right hm]

def blendRate (t a b : R) : R := (1-t)*a+t*b

private theorem secant_rate (t a b : R) : lowerSecant t a (blendRate t a b) b := le_rfl

private theorem secant_const (t a : R) : lowerSecant t a a a := by
  unfold lowerSecant
  apply le_of_eq
  ring

theorem squareSwitch32_eq (s old short : R) :
    squareSwitch32 s old short =
      decaySwitch (1/2 < s) (1/2 ≤ s) short ((old+short)/2) := by
  rcases lt_trichotomy s (1/2) with h | rfl | h
  · simp only [squareSwitch32, decaySwitch, h, not_lt_of_ge h.le, not_le_of_gt h, if_true, if_false]
  · simp only [squareSwitch32, decaySwitch, lt_irrefl, le_refl, if_true, if_false, min_comm]
  · simp only [squareSwitch32, decaySwitch, h, not_lt_of_ge h.le, ne_of_gt h, if_true, if_false]

theorem squareSwitch32_secant {t sl sm sr al am ar bl bm br : R} (ht : 0 ≤ t) (hu : t ≤ 1)
    (hl : NoNewSide (1/2) sl sm) (hr : NoNewSide (1/2) sr sm)
    (ha : lowerSecant t al am ar) (hb : lowerSecant t bl bm br) :
    lowerSecant t (squareSwitch32 sl al bl) (squareSwitch32 sm am bm) (squareSwitch32 sr ar br) := by
  simp only [squareSwitch32_eq]
  exact lowerSecant_switch ht hu le_of_lt hl.ge hr.ge hl.above hr.above hb
    (low_div (by positivity) (lowerSecant_add ha hb))

omit [Field R] [IsStrictOrderedRing R] in
theorem noNewSide_min {cut ul um vl vm : R}
    (hu : NoNewSide cut ul um) (hv : NoNewSide cut vl vm) :
    NoNewSide cut (min ul vl) (min um vm) := by
  constructor
  · simp only [min_lt_iff]
    exact Or.imp hu.below hv.below
  · simp only [lt_min_iff]
    exact And.imp hu.above hv.above

open Lean Elab Tactic in
local elab "secant_step" ht:ident hu:ident : tactic => do
  let goal := (← instantiateMVars (← getMainTarget)).consumeMData
  let some direction := goal.getAppFn.consumeMData.constName? | throwError "Expected a secant"
  let args := goal.getAppArgs
  let op := args[args.size-2]!.consumeMData.getAppFn.consumeMData.constName?
  if direction == ``lowerSecant then
    match op with
    | some ``min => evalTactic (← `(tactic| apply lowerSecant_min $ht $hu))
    | some ``HAdd.hAdd => evalTactic (← `(tactic| apply lowerSecant_add))
    | some ``HSub.hSub => evalTactic (← `(tactic| apply low_sub_up))
    | some ``HDiv.hDiv => evalTactic (← `(tactic| apply low_div <;> try norm_num))
    | some ``HMul.hMul => evalTactic (← `(tactic| apply low_mul <;> try norm_num))
    | some ``max => evalTactic (← `(tactic| assumption))
    | some ``squareSwitch32 => evalTactic (← `(tactic| apply squareSwitch32_secant $ht $hu <;> try assumption))
    | _ => throwError "Affine lower secant"
  else if direction == ``upperSecant then
    match op with
    | some ``max => evalTactic (← `(tactic| apply up_max $ht $hu))
    | some ``HAdd.hAdd => evalTactic (← `(tactic| apply up_add))
    | some ``HDiv.hDiv => evalTactic (← `(tactic| apply up_div <;> try norm_num))
    | some ``HMul.hMul => evalTactic (← `(tactic| apply up_mul <;> try norm_num))
    | _ => throwError "Affine upper secant"
  else throwError "Affine upper secant"

local macro "decay_secant" ht:ident hu:ident : tactic => `(tactic|
  (repeat' secant_step $ht $hu
   all_goals first
    | exact secant_rate _ _ _
    | exact secant_const _ _
    | simp only [lowerSecant, upperSecant, blendRate]; apply le_of_eq; ring))

set_option maxHeartbeats 4000000 in
/-- All seven slow-spoke marks are concave along a common rate order.
Only the positive max of the two heavy endpoint rates needs a fixed
branch. Negative positive parts and positive minima need no new knots. -/
theorem triangleDecay_secant {t : R} (ht : 0 ≤ t) (hu : t ≤ 1)
    (hl vl Ll hr vr Lr : R) (l r : Fin 3 → R)
    (horder : (l 1 ≤ l 2 ∧ r 1 ≤ r 2) ∨ (l 2 ≤ l 1 ∧ r 2 ≤ r 1)) :
    lowerSecant t (triangleDecay hl vl Ll l)
      (triangleDecay (blendRate t hl hr) (blendRate t vl vr) (blendRate t Ll Lr)
        (fun i => blendRate t (l i) (r i))) (triangleDecay hr vr Lr r) := by
  have hm : lowerSecant t (max (l 1) (l 2))
      (max (blendRate t (l 1) (r 1)) (blendRate t (l 2) (r 2))) (max (r 1) (r 2)) := by
    unfold lowerSecant blendRate
    rw [max_blend ht hu horder]
  dsimp only [triangleDecay, trianglePowers, least, List.foldl, List.flatMap, List.map,
    List.flatten, List.append, Prod.fst, Prod.snd, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_succ, Matrix.vecHead, Matrix.vecTail, Function.comp_apply]
  try simp (config := { decide := true }) only [Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_succ, Matrix.vecHead, Matrix.vecTail, Function.comp_apply,
    if_true, if_false]
  decay_secant ht hu

/-- The all-slow daughter core is concave in each of its three closed
highest-graph charts, including ties between the displayed slow levels. -/
theorem core41_secant {t : R} (ht : 0 ≤ t) (hu : t ≤ 1)
    (m g h m' g' h' : R) (sh : Shape41) :
    lowerSecant t (core41 m g h sh)
      (core41 (blendRate t m m') (blendRate t g g') (blendRate t h h') sh)
      (core41 m' g' h' sh) := by
  cases sh <;> simp only [core41] <;> decay_secant ht hu

theorem spare41_secant {t : R} (ht : 0 ≤ t) (hu : t ≤ 1) (l r : Fin 4 → R) :
    lowerSecant t (spare41 l) (spare41 (fun i => blendRate t (l i) (r i))) (spare41 r) := by
  unfold spare41
  decay_secant ht hu

def SameRateOrder {n : ℕ} (l r : Fin n → R) : Prop :=
  ∀ i j, (l i ≤ l j ∧ r i ≤ r j) ∨ (l j ≤ l i ∧ r j ≤ r i)

theorem fastRow32_blend (t : R) (l r : Fin 9 → R) (b : Bool) :
    fastRow32 (fun i => blendRate t (l i) (r i)) b =
      fun i => blendRate t (fastRow32 l b i) (fastRow32 r b i) := by
  funext i
  cases b <;> fin_cases i <;> rfl

theorem broadTriangle32_secant {t : R} (ht : 0 ≤ t) (hu : t ≤ 1)
    (vl hl Ll vr hr Lr : R) (l r : Fin 9 → R) (hord : SameRateOrder l r) :
    lowerSecant t (broadTriangle32 vl hl Ll l)
      (broadTriangle32 (blendRate t vl vr) (blendRate t hl hr) (blendRate t Ll Lr)
        (fun i => blendRate t (l i) (r i))) (broadTriangle32 vr hr Lr r) := by
  have h₁ := triangleDecay_secant ht hu hl vl Ll hr vr Lr (fastRow32 l false) (fastRow32 r false)
    (show (fastRow32 l false 1 ≤ fastRow32 l false 2 ∧ fastRow32 r false 1 ≤ fastRow32 r false 2) ∨ _
      from hord 5 7)
  have h₂ := triangleDecay_secant ht hu hl vl Ll hr vr Lr (fastRow32 l true) (fastRow32 r true)
    (show (fastRow32 l true 1 ≤ fastRow32 l true 2 ∧ fastRow32 r true 1 ≤ fastRow32 r true 2) ∨ _
      from hord 6 8)
  simpa only [broadTriangle32, fastRow32_blend] using lowerSecant_add h₁ h₂

private theorem vec_four_last {α : Type*} (a b c d : α) :
    (![a,b,c,d] : Fin 4 → α) 3 = d := rfl

set_option maxHeartbeats 4000000 in
/-- The 3+2 square budgets have concave daughter decay on the common
rate-order chamber. Cutoff conditions retain the weaker trace on its faces. -/
theorem squareDecay32_secant {t : R} (ht : 0 ≤ t) (hu : t ≤ 1)
    (ul vl ur vr : R) (l r : Fin 4 → R)
    (ha : (l 0 ≤ l 1 ∧ r 0 ≤ r 1) ∨ (l 1 ≤ l 0 ∧ r 1 ≤ r 0))
    (hb : (l 2 ≤ l 3 ∧ r 2 ≤ r 3) ∨ (l 3 ≤ l 2 ∧ r 3 ≤ r 2))
    (hul : NoNewSide (1/2) ul (blendRate t ul ur))
    (hur : NoNewSide (1/2) ur (blendRate t ul ur))
    (hvl : NoNewSide (1/2) vl (blendRate t vl vr))
    (hvr : NoNewSide (1/2) vr (blendRate t vl vr)) :
    lowerSecant t (squareDecay32 ul vl l)
      (squareDecay32 (blendRate t ul ur) (blendRate t vl vr) (fun i => blendRate t (l i) (r i)))
      (squareDecay32 ur vr r) := by
  have hmax (i j : Fin 4) (h : (l i ≤ l j ∧ r i ≤ r j) ∨ (l j ≤ l i ∧ r j ≤ r i)) :
      lowerSecant t (max (l i) (l j))
      (max (blendRate t (l i) (r i)) (blendRate t (l j) (r j))) (max (r i) (r j)) := by
    unfold lowerSecant blendRate
    rw [max_blend ht hu h]
  have h01 := hmax 0 1 ha
  have h23 := hmax 2 3 hb
  have hsL := noNewSide_min hul hvl
  have hsR := noNewSide_min hur hvr
  dsimp only [squareDecay32, squarePowers, least, List.foldl, List.flatMap, List.map,
    List.flatten, List.append, Prod.fst, Prod.snd, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, vec_four_last, Matrix.cons_val_succ, Matrix.vecHead, Matrix.vecTail,
    Function.comp_apply]
  try simp (config := { decide := true }) only [Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, vec_four_last, Matrix.cons_val_succ, Matrix.vecHead, Matrix.vecTail,
    Function.comp_apply, if_true, if_false]
  decay_secant ht hu

theorem ratesSortedSquare_blend {t : R} (ht : 0 ≤ t) (hu : t ≤ 1)
    {a b c d a' b' c' d' : R}
    (hab : (a ≤ b ∧ a' ≤ b') ∨ (b ≤ a ∧ b' ≤ a'))
    (hcd : (c ≤ d ∧ c' ≤ d') ∨ (d ≤ c ∧ d' ≤ c')) :
    ratesSortedSquare (blendRate t a a') (blendRate t b b') (blendRate t c c') (blendRate t d d') =
      fun i => blendRate t (ratesSortedSquare a b c d i) (ratesSortedSquare a' b' c' d' i) := by
  funext i
  fin_cases i
  · exact min_blend ht hu hab
  · exact max_blend ht hu hab
  · exact min_blend ht hu hcd
  · exact max_blend ht hu hcd

theorem broadSquare32_secant {t : R} (ht : 0 ≤ t) (hu : t ≤ 1)
    (ul vl hl ur vr hr : R) (l r : Fin 9 → R) (hord : SameRateOrder l r)
    (hul : NoNewSide (1/2) ul (blendRate t ul ur))
    (hur : NoNewSide (1/2) ur (blendRate t ul ur))
    (hvl : NoNewSide (1/2) vl (blendRate t vl vr))
    (hvr : NoNewSide (1/2) vr (blendRate t vl vr))
    (hhl : NoNewSide (1/2) hl (blendRate t hl hr))
    (hhr : NoNewSide (1/2) hr (blendRate t hl hr)) :
    lowerSecant t (broadSquare32 ul vl hl l)
      (broadSquare32 (blendRate t ul ur) (blendRate t vl vr) (blendRate t hl hr)
        (fun i => blendRate t (l i) (r i))) (broadSquare32 ur vr hr r) := by
  have piece (v w : R) (hvl' : NoNewSide (1/2) v (blendRate t v w))
      (hvr' : NoNewSide (1/2) w (blendRate t v w)) (i j k m : Fin 9) :
      lowerSecant t (squareDecay32 ul v (ratesSortedSquare (l i) (l j) (l k) (l m)))
        (squareDecay32 (blendRate t ul ur) (blendRate t v w)
          (ratesSortedSquare (blendRate t (l i) (r i)) (blendRate t (l j) (r j))
            (blendRate t (l k) (r k)) (blendRate t (l m) (r m))))
        (squareDecay32 ur w (ratesSortedSquare (r i) (r j) (r k) (r m))) := by
    rw [ratesSortedSquare_blend ht hu (hord i j) (hord k m)]
    exact squareDecay32_secant ht hu ul v ur w _ _
      (Or.inl ⟨le_trans (min_le_left _ _) (le_max_left _ _),
         le_trans (min_le_left _ _) (le_max_left _ _)⟩)
      (Or.inl ⟨le_trans (min_le_left _ _) (le_max_left _ _),
         le_trans (min_le_left _ _) (le_max_left _ _)⟩) hul hur hvl' hvr'
  simpa only [broadSquare32, squareRows32, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, add_zero] using lowerSecant_add (piece hl hr hhl hhr 1 4 7 8)
      (lowerSecant_add (piece hl hr hhl hhr 0 4 5 6) (piece vl vr hvl hvr 0 1 2 3))

theorem outer41_le_ordered (v h L : R) (p : Fin 3 → R) :
    outer41 v h L p ≤ triangleDecay h v L p := by
  by_cases e : v = h
  · subst v
    rw [outer41, if_pos rfl]
    dsimp only [least, List.map, List.foldl]
    apply le_trans (min_le_left _ _)
    apply le_trans (min_le_left _ _)
    have hrot : (fun i => ![p 0,p 1,p 2] i) = p := by
      funext i
      fin_cases i <;> rfl
    exact (min_le_right _ _).trans (le_of_eq (congrArg (triangleDecay h h L) hrot))
  · simp [outer41,e]

/-- Equal slow rates use the weakest endpoint assignment. An interior
equal-rate profile can only be formed from two equal-rate endpoints, while
a strict profile can gain equality at either end without losing concavity. -/
theorem outer41_secant {t : R} (ht : 0 < t) (hu : t < 1)
    (vl hl Ll vr hr Lr : R) (l r : Fin 3 → R) (hord : SameRateOrder l r)
    (hvl : vl ≤ hl) (hvr : vr ≤ hr) :
    lowerSecant t (outer41 vl hl Ll l)
      (outer41 (blendRate t vl vr) (blendRate t hl hr) (blendRate t Ll Lr)
        (fun i => blendRate t (l i) (r i))) (outer41 vr hr Lr r) := by
  by_cases he : blendRate t vl vr = blendRate t hl hr
  · have el : vl = hl := by
      by_contra hn
      have hpos := mul_pos (sub_pos.mpr hu) (sub_pos.mpr (lt_of_le_of_ne hvl hn))
      have hn₂ := mul_nonneg ht.le (sub_nonneg.mpr hvr)
      unfold blendRate at he
      linarith only [he,hpos,hn₂]
    have er : vr = hr := by
      by_contra hn
      have hpos := mul_pos ht (sub_pos.mpr (lt_of_le_of_ne hvr hn))
      rw [el] at he
      unfold blendRate at he
      linarith only [he,hpos]
    subst vl
    subst vr
    let rotate (p : Fin 3 → R) (i : Fin 3) := ![p i,p (i+1),p (i+2)]
    have hrot (i : Fin 3) : (fun j => blendRate t (rotate l i j) (rotate r i j)) =
        rotate (fun j => blendRate t (l j) (r j)) i := by funext j; fin_cases j <;> rfl
    have hsec (i : Fin 3) := triangleDecay_secant ht.le hu.le hl hl Ll hr hr Lr (rotate l i) (rotate r i)
      (hord (i+1) (i+2))
    simp only [outer41, if_pos rfl, least, List.map, List.foldl]
    refine lowerSecant_min ht.le hu.le (lowerSecant_min ht.le hu.le
      (lowerSecant_min ht.le hu.le ?_ ?_) ?_) ?_
    · unfold lowerSecant
      apply le_of_eq
      ring
    all_goals first
      | simpa only [hrot, rotate] using hsec 0
      | simpa only [hrot, rotate] using hsec 1
      | simpa only [hrot, rotate] using hsec 2
  · simp only [outer41, he, if_false]
    exact lowerSecant_weaken_endpoints ht.le hu.le
      (triangleDecay_secant ht.le hu.le hl vl Ll hr vr Lr l r (hord 1 2))
      (outer41_le_ordered vl hl Ll l) (outer41_le_ordered vr hr Lr r)


end

end SpinSummability.CutBudget
