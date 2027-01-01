module

public import Mathlib.Logic.Function.Basic
public import Mathlib.Order.Fin.Basic
public import Batteries.Control.Lemmas
public import Batteries.Data.BinomialHeap.Basic
public import Batteries.Data.UInt
public import Batteries.Lean.HashSet
public import Batteries.Lean.Meta.DiscrTree
public import Batteries.Lean.Meta.Inaccessible
public import Batteries.Lean.PersistentHashSet
public import Batteries.Linter.Misc
public import Batteries.Linter.Simp
public import Batteries.Tactic.Alias
public import Batteries.Tactic.SeqFocus
public import Mathlib.Data.Int.DivMod
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.GRewrite
public import Mathlib.Tactic.TypeStar

/-!
# The codes of optional codes

Lemma 12.9 (the labels of the readings of the word subdivisions): a reading of a turn
reads an optional code (the turn at a place, or its absence); in labels with at least one more value than the codes
it is coded injectively, the absence by `0` and a code `c` by `c + 1` (`optSuccCode`, `optSuccCode_injective`).
-/

@[expose] public section

set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

/-- **The code of an optional code**: `0` for the absence, `c + 1` for the code `c`. -/
def optSuccCode {d r : ℕ} (h : d + 1 ≤ r) : Option (Fin d) → Fin r
  | none => ⟨0, by omega⟩
  | some c => ⟨c + 1, by omega⟩

/-- The successor code of optional codes is injective. -/
theorem optSuccCode_injective {d r : ℕ} (h : d + 1 ≤ r) : Function.Injective (optSuccCode h) := by
  intro o o' e
  cases o <;> cases o' <;> simp only [optSuccCode, Fin.mk.injEq] at e
  · rfl
  · omega
  · omega
  · exact congrArg some (Fin.ext (by omega))

end SymPlGH.Evaluation.Odd.Record
