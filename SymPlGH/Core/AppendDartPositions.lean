module

public import SymPlGH.Statement.Defs
public import Mathlib.Data.List.NodupEquivFin
public import Batteries.Control.ForInStep.Lemmas
public import Batteries.Control.Lemmas
public import Batteries.Data.BinomialHeap.Basic
public import Batteries.Data.List.Perm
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
public import Mathlib.Data.Set.Insert
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.GRewrite
public import Mathlib.Tactic.TypeStar

/-!
# Positions in an appended ordered-dart list

The subdivided initial letter list consists of transformed source
letters followed by pairing-vertex letters. These elementary index
lemmas avoid hidden casts in the global Koszul inversion proof.
-/

@[expose] public section

namespace SymPlGH.Statement.OddInversions

variable {α : Type}

/-- An index of an appended list is either an index of its first
part or an index of its second part. -/
def appendIndexEquiv (first second : List α) :
    Fin (first ++ second).length ≃
      Fin first.length ⊕ Fin second.length :=
  (finCongr (by simp)).trans
    finSumFinEquiv.symm

/-- A position in the first list keeps its index. -/
@[simp] theorem appendIndexEquiv_symm_inl
    (first second : List α) (position : Fin first.length) :
    ((appendIndexEquiv first second).symm
      (.inl position)).val = position.val := by
  simp [appendIndexEquiv, finSumFinEquiv_apply_left]

/-- A position in the second list is shifted by the length of the first. -/
@[simp] theorem appendIndexEquiv_symm_inr
    (first second : List α) (position : Fin second.length) :
    ((appendIndexEquiv first second).symm
      (.inr position)).val = first.length + position.val := by
  simp [appendIndexEquiv, finSumFinEquiv_apply_right]

/-- The entry of `first ++ second` at the position of `position` in `first` is `first.get
    position`. -/
@[simp] theorem append_get_inl
    (first second : List α) (position : Fin first.length) :
    (first ++ second).get
      ((appendIndexEquiv first second).symm (.inl position)) =
      first.get position := by
  simp [List.get_eq_getElem,
    List.getElem_append_left position.isLt]

/-- The entry of `first ++ second` at the position of `position` in `second` is `second.get
    position`. -/
@[simp] theorem append_get_inr
    (first second : List α) (position : Fin second.length) :
    (first ++ second).get
      ((appendIndexEquiv first second).symm (.inr position)) =
      second.get position := by
  simp [List.get_eq_getElem,
    List.getElem_append_right]

/-- Every position of the first list precedes every position of the second. -/
@[simp] theorem append_index_inl_lt_inr
    (first second : List α)
    (left : Fin first.length) (right : Fin second.length) :
    (appendIndexEquiv first second).symm (.inl left) <
      (appendIndexEquiv first second).symm (.inr right) := by
  apply Fin.lt_def.mpr
  simp
  omega

/-- No position of the second list precedes a position of the first. -/
@[simp] theorem append_index_not_inr_lt_inl
    (first second : List α)
    (right : Fin second.length) (left : Fin first.length) :
    ¬ (appendIndexEquiv first second).symm (.inr right) <
      (appendIndexEquiv first second).symm (.inl left) := by
  change ¬ ((appendIndexEquiv first second).symm (.inr right)).val <
    ((appendIndexEquiv first second).symm (.inl left)).val
  simp only [appendIndexEquiv_symm_inr,
    appendIndexEquiv_symm_inl]
  omega

/-- Positions of the first list keep their order. -/
@[simp] theorem append_index_inl_lt_inl
    (first second : List α)
    (left right : Fin first.length) :
    ((appendIndexEquiv first second).symm (.inl left) <
      (appendIndexEquiv first second).symm (.inl right)) ↔
      left < right := by
  simp only [Fin.lt_def, appendIndexEquiv_symm_inl]

/-- Positions of the second list keep their order. -/
@[simp] theorem append_index_inr_lt_inr
    (first second : List α)
    (left right : Fin second.length) :
    ((appendIndexEquiv first second).symm (.inr left) <
      (appendIndexEquiv first second).symm (.inr right)) ↔
      left < right := by
  simp only [Fin.lt_def, appendIndexEquiv_symm_inr]
  omega

end SymPlGH.Statement.OddInversions
