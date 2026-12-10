import CutBudgets
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Data.ZMod.Basic

/-! Lattice-window bounds used in the two full-width cut calculations. -/
namespace SpinSummability.CutBudget

open scoped Matrix

/-- An integer observation layout selected as nonsingular mod five is
injective on the original integer labels, without a determinant-volume loss. -/
theorem signed_observations_injective {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℤ) (h : (A.map (Int.castRingHom (ZMod 5))).det ≠ 0) :
    Function.Injective (fun v : n → ℤ => A *ᵥ v) := by
  have hz : A.det ≠ 0 := by
    intro ha
    apply h
    change (((Int.castRingHom (ZMod 5)).mapMatrix A)).det = 0
    rw [← RingHom.map_det, ha, map_zero]
  intro x y hxy
  have hn := congrArg (fun z : n → ℤ => A.adjugate *ᵥ z) hxy
  simp only [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec,
    Matrix.one_mulVec] at hn
  funext i
  exact mul_left_cancel₀ hz (congrFun hn i)

/-- The signed slow-slack row count, when a mod-five nonsingular basis is
selected and the corresponding windows are imposed. -/
theorem card_signed_window {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℤ) (hA : (A.map (Int.castRingHom (ZMod 5))).det ≠ 0)
    (s : Finset (n → ℤ)) (win : n → Finset ℤ)
    (hwin : ∀ x ∈ s, ∀ i, (A *ᵥ x) i ∈ win i) : s.card ≤ ∏ i, (win i).card :=
  card_le_observation_windows win (fun x => A *ᵥ x) hwin
    (fun _ _ _ _ h => signed_observations_injective A hA (funext h))

/-- The fast labels are determined by one representative and the signed
differences along a connected collection of chosen edges. -/
def treeObservations {n e : Type*} (root : n) (edge : e → n × n)
    (label : n → ℤ) : Unit ⊕ e → ℤ
  | .inl _ => label root
  | .inr i => label (edge i).1 - label (edge i).2

def ChosenEdge {n e : Type*} (edge : e → n × n) (i j : n) : Prop :=
  ∃ f, edge f = (i,j) ∨ edge f = (j,i)

/-- Only one representative window is charged. Every other window
constrains a difference, even if the graph joins a node against the
orientation used by the observation. -/
theorem tree_observations_injective {n e : Type*} (root : n) (edge : e → n × n)
    (reach : ∀ j, Relation.ReflTransGen (ChosenEdge edge) root j) :
    Function.Injective (treeObservations root edge) := by
  intro x y hxy
  funext j
  induction reach j with
  | refl => exact congrFun hxy (.inl ())
  | @tail i j _ step ih =>
    obtain ⟨f,hf⟩ := step
    have he := congrFun hxy (.inr f)
    rcases hf with hf | hf <;> simp only [treeObservations, hf] at he <;> omega

theorem card_tree_window {n e : Type*} [Fintype e] [DecidableEq e]
    (root : n) (edge : e → n × n)
    (reach : ∀ j, Relation.ReflTransGen (ChosenEdge edge) root j)
    (s : Finset (n → ℤ)) (win : Unit ⊕ e → Finset ℤ)
    (hwin : ∀ x ∈ s, ∀ i, treeObservations root edge x i ∈ win i) :
    s.card ≤ ∏ i, (win i).card :=
  card_le_observation_windows win (treeObservations root edge) hwin
    (fun _ _ _ _ h => tree_observations_injective root edge reach (funext h))

end SpinSummability.CutBudget
