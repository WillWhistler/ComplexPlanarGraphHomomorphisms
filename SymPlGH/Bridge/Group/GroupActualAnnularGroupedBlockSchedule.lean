module

public import SymPlGH.Bridge.Group.GroupActualAnnularHostWireSchedule
public import SymPlGH.Core.AdjacentTranspositionQuadraticWord
public import Mathlib.Data.List.NodupEquivFin
public import Mathlib.Data.List.Perm.Basic
public import Mathlib.Data.List.FinRange
public import Mathlib.Data.List.Pairwise
public import Mathlib.Data.List.Sort
public import Mathlib.GroupTheory.Perm.Fin
/-!
# Consecutive annular incidence blocks

An input block of `extra+1` equal host occurrences is collapsed to
one exposed host port. The blocks are processed from right to left.
After each collapse, an actual host rotation brings its representative
to the front, leaving the remaining blocks final and the physical
tail outside every host operation.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement

variable {F : Type} [Field F]

private theorem ofFn_snoc {α : Type} {n : ℕ}
    (values : Fin n → α) (value : α) :
    List.ofFn (Fin.snoc values value) =
      List.ofFn values ++ [value] := by
  rw [List.ofFn_succ']
  simp only [Fin.snoc_castSucc, Fin.snoc_last,
    List.concat_eq_append]

private theorem ofFn_comp_cast {α : Type}
    {a b : ℕ} (h : a = b) (values : Fin b → α) :
    List.ofFn (values ∘ Fin.cast h) = List.ofFn values := by
  cases h
  rfl

end SymPlGH.Bridge
