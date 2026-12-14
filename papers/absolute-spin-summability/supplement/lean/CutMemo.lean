import Mathlib.Tactic
import Std.Data.HashMap.Lemmas

/-! A proof-carrying cache for an expensive exact function. The invariant
is erased by evaluation. Every returned value is still the original value. -/
namespace SpinSummability.CutBudget

section
variable {α β : Type*} [BEq α] [LawfulBEq α] [Hashable α] {f : α → β}

structure CheckedMemo (f : α → β) where
  cache : Std.HashMap α β
  valid : ∀ k a, cache[k]? = some a → a = f k

def CheckedMemo.empty (f : α → β) : CheckedMemo f :=
  ⟨∅, fun k a h => by simp at h⟩

def CheckedMemo.insert (m : CheckedMemo f) (k : α) (v : β) (hv : v = f k) : CheckedMemo f := by
  refine ⟨m.cache.insert k v, ?_⟩
  intro a b h
  rw [Std.HashMap.getElem?_insert] at h
  by_cases he : k = a
  · subst a
    simpa using (show some v = some b from by simpa using h).symm.trans (congrArg some hv)
  · exact m.valid a b (by simpa [beq_iff_eq,he] using h)

def CheckedMemo.get (m : CheckedMemo f) (k : α) : β × CheckedMemo f :=
  match m.cache[k]? with
  | some a => (a,m)
  | none => let a := f k; (a,m.insert k a rfl)

theorem CheckedMemo.get_value (m : CheckedMemo f) (k : α) : (m.get k).1 = f k := by
  unfold CheckedMemo.get
  split
  · next a h => exact m.valid _ _ h
  · rfl

end

def allWithMemo {α σ : Type*} (check : α → σ → Bool × σ) : List α → σ → Bool
  | [], _ => true
  | a::as, m =>
    let result := check a m
    if result.1 then allWithMemo check as result.2 else false

theorem allWithMemo_eq {α σ : Type*} (check : α → σ → Bool × σ) (reference : α → Bool)
    (hc : ∀ a m, (check a m).1 = reference a) (xs : List α) (m : σ) :
    allWithMemo check xs m = xs.all reference := by
  induction xs generalizing m with
  | nil => rfl
  | cons a as ih => cases h : reference a <;> simp [allWithMemo, hc, h, ih]

end SpinSummability.CutBudget
