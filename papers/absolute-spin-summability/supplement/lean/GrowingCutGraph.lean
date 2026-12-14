import Mathlib.Tactic

/-! The active tetrahedra and wedges of the 1-to-5 move at a two-cluster cut.
A daughter is indexed by its omitted old vertex. Its five tetrahedra are
the old boundary tetrahedron and the four apex tetrahedra. -/
namespace SpinSummability.GrowingCut

abbrev OldVertex := Fin 5
abbrev Cut := OldVertex → Bool

/-- List each unordered old pair once. -/
def oldEdges : Finset (OldVertex × OldVertex) :=
  Finset.univ.filter fun e => e.1 < e.2

def crossing (cut : Cut) (e : OldVertex × OldVertex) : Prop :=
  cut e.1 ≠ cut e.2

instance (cut : Cut) (e : OldVertex × OldVertex) : Decidable (crossing cut e) :=
  inferInstanceAs (Decidable (cut e.1 ≠ cut e.2))

def crossingEdges (cut : Cut) : Finset (OldVertex × OldVertex) :=
  oldEdges.filter (crossing cut)

/-- The apex tetrahedra indexed by a wedge are indexed by the pair complementary
to the old edge within the daughter. The boundary tetrahedron has no active
wedge and does not appear in these edges. -/
def activeWedges (cut : Cut) (d : OldVertex) : Finset (OldVertex × OldVertex) :=
  oldEdges.filter fun e =>
    e.1 ≠ d ∧ e.2 ≠ d ∧
    ∃ (i : OldVertex) (j : OldVertex),
      i ≠ d ∧ j ≠ d ∧ i ≠ e.1 ∧ i ≠ e.2 ∧ j ≠ e.1 ∧ j ≠ e.2 ∧ i < j ∧
        crossing cut (i,j)

def activeDegree (cut : Cut) (d v : OldVertex) : ℕ :=
  ((activeWedges cut d).filter fun e => e.1 = v ∨ e.2 = v).card

/-- The active part of a daughter is empty or a simple cycle on three or
four nodes. The edge counts and degrees characterize those possibilities
on the four apex tetrahedra. -/
theorem active_daughter_counts (cut : Cut) (d : OldVertex) :
    ((activeWedges cut d).card = 0 ∨ (activeWedges cut d).card = 3 ∨
      (activeWedges cut d).card = 4) ∧
    (∀ v : OldVertex, activeDegree cut d v = 0 ∨ activeDegree cut d v = 2) := by
  revert cut d
  decide +native

/-- Each crossing old edge produces three active daughter wedges. -/
theorem total_active_wedges (cut : Cut) :
    (∑ d : OldVertex, (activeWedges cut d).card) = 3 * (crossingEdges cut).card := by
  revert cut
  decide +native

/-- Fix the cluster of vertex zero to remove the exchange symmetry. -/
def cutRepresentatives : Finset Cut :=
  Finset.univ.filter fun cut => cut 0 = false ∧ ∃ v : OldVertex, cut v = true

theorem cut_representative_card : cutRepresentatives.card = 15 := by
  decide +native

theorem cut41_representative_card :
    (cutRepresentatives.filter fun cut => (crossingEdges cut).card = 4).card = 5 := by
  decide +native

theorem cut32_representative_card :
    (cutRepresentatives.filter fun cut => (crossingEdges cut).card = 6).card = 10 := by
  decide +native

end SpinSummability.GrowingCut
