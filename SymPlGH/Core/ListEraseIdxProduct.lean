module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.List.Nodup
public import Batteries.Control.ForInStep.Lemmas
public import Batteries.Control.Lemmas
public import Batteries.Data.BinomialHeap.Basic
public import Batteries.Data.List.Pairwise
public import Batteries.Data.UInt
public import Batteries.Lean.HashSet
public import Batteries.Lean.Meta.DiscrTree
public import Batteries.Lean.Meta.Inaccessible
public import Batteries.Lean.PersistentHashSet
public import Batteries.Linter.Misc
public import Batteries.Linter.Simp
public import Batteries.Tactic.Alias
public import Mathlib.Algebra.Ring.Semiconj
public import Mathlib.Control.Applicative
public import Mathlib.Data.Int.DivMod
public import Mathlib.Data.List.Enum
public import Mathlib.Data.List.Flatten
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.TypeStar

/-!
# Products after deleting a physical list position

The framed-list machines erase by a natural-number position.  The
mathematical interpolation formulas use a finite product over every
index except one.  This lemma identifies the two products without any
nonzero or distinctness assumption on the list values.
-/

@[expose] public section

namespace SymPlGH

open scoped BigOperators

/-- A list product after erasing one index is the corresponding finite
product over all remaining indices. -/
theorem list_eraseIdx_map_prod_eq_finset
    {α M : Type*} [CommMonoid M]
    (values : List α) (i : Fin values.length) (f : α → M) :
    ((values.eraseIdx i.val).map f).prod =
      ∏ j ∈ (Finset.univ : Finset (Fin values.length)).erase i,
        f (values.get j) := by
  classical
  let indices := List.finRange values.length
  have hindexBound : i.val < indices.length := by
    simp [indices, i.isLt]
  have hget : indices[i.val] = i := by
    simp [indices]
  have hvalues : indices.map values.get = values := by
    simp [indices]
  have hdelete :
      (indices.erase i).map values.get = values.eraseIdx i.val := by
    rw [← hget, (List.nodup_finRange values.length).erase_getElem
      i.val hindexBound]
    rw [hget, ← List.eraseIdx_map, hvalues]
  rw [← hdelete, List.map_map]
  have hfinset : (indices.erase i).toFinset =
      (Finset.univ : Finset (Fin values.length)).erase i := by
    ext j
    simp [indices, (List.nodup_finRange values.length).mem_erase_iff]
  rw [← hfinset]
  simpa only [Function.comp_def] using
    (List.prod_toFinset
      (fun j : Fin values.length => f (values.get j))
      ((List.nodup_finRange values.length).erase i)).symm

end SymPlGH
