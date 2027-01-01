module

public import Mathlib.GroupTheory.Perm.List
public import Mathlib.GroupTheory.Perm.Cycle.Basic
public import Mathlib.Data.List.Perm.Basic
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
public import Mathlib.Algebra.FiniteSupport.Basic
public import Mathlib.Algebra.Group.Submonoid.Finite
public import Mathlib.Algebra.GroupWithZero.Indicator
public import Mathlib.Algebra.GroupWithZero.Pointwise.Set.Basic
public import Mathlib.Algebra.Module.Basic
public import Mathlib.Algebra.Module.BigOperators
public import Mathlib.Algebra.Module.End
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Interval.Finset.SuccPred
public import Mathlib.Algebra.Ring.Semiconj
public import Mathlib.Control.Applicative
public import Mathlib.Data.Int.DivMod
public import Mathlib.Data.List.Enum
public import Mathlib.Data.List.Flatten
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.Logic.Equiv.Sigma
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.DSimpPercent
public import Mathlib.Tactic.TypeStar

/-!
# Rotation from disjoint contour rows

Each row gives its cyclic successor permutation. The product of these
permutations restricts to the given successor on every row of a
disjoint partition.
-/

@[expose] public section

namespace SymPlGH.Source.Permutation

variable {A : Type*} [DecidableEq A]

/-- The product of the cyclic permutations of the contour rows. -/
def contourRowsRotation (rows : List (List A)) : Equiv.Perm A :=
  (rows.map List.formPerm).prod

/-- No rows give the identity rotation. -/
@[simp] theorem contourRowsRotation_nil : contourRowsRotation ([] : List (List A)) = 1 := rfl

/-- The rotation of contour rows with a head row is that row's cycle times the rotation of the
    rest. -/
@[simp] theorem contourRowsRotation_cons (row : List A) (rows : List (List A)) :
    contourRowsRotation (row :: rows) = row.formPerm * contourRowsRotation rows := rfl

/-- The rotation of concatenated contour rows is the product of the rotations. -/
theorem contourRowsRotation_append (first last : List (List A)) :
    contourRowsRotation (first ++ last) = contourRowsRotation first * contourRowsRotation last := by
  simp [contourRowsRotation, List.prod_append]

/-- Every point outside the union of the rows is fixed. -/
theorem contourRowsRotation_apply_of_notMem_flatten {rows : List (List A)} {x : A}
    (hx : x ∉ rows.flatten) : contourRowsRotation rows x = x := by
  induction rows with
  | nil => rfl
  | cons row rows ih =>
    rw [List.flatten_cons, List.mem_append, not_or] at hx
    rw [contourRowsRotation_cons, Equiv.Perm.mul_apply, ih hx.2,
      List.formPerm_apply_of_notMem hx.1]

/-- On a row of a disjoint partition, the full rotation is its cyclic successor. -/
theorem contourRowsRotation_apply_of_mem_row {rows : List (List A)} {row : List A} {x : A}
    (nodup : rows.flatten.Nodup) (hrow : row ∈ rows) (hx : x ∈ row) :
    contourRowsRotation rows x = row.formPerm x := by
  induction rows with
  | nil => simp at hrow
  | cons first rest ih =>
    rw [List.flatten_cons] at nodup
    have disjoint := List.disjoint_of_nodup_append nodup
    rcases List.mem_cons.mp hrow with rfl | hm
    · rw [contourRowsRotation_cons, Equiv.Perm.mul_apply,
        contourRowsRotation_apply_of_notMem_flatten (disjoint hx)]
    · rw [contourRowsRotation_cons, Equiv.Perm.mul_apply,
        ih (List.nodup_append.mp nodup).2.1 hm]
      apply List.formPerm_apply_of_notMem
      intro hfirst
      exact disjoint hfirst (List.mem_flatten.mpr
        ⟨row, hm, List.formPerm_apply_mem_of_mem hx⟩)

/-- Iteration within one row agrees with iterating its own successor. -/
theorem contourRowsRotation_pow_apply_of_mem_row {rows : List (List A)} {row : List A} {x : A}
    (nodup : rows.flatten.Nodup) (hrow : row ∈ rows) (hx : x ∈ row) (n : ℕ) :
    (contourRowsRotation rows ^ n) x = (row.formPerm ^ n) x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ, pow_succ, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
      contourRowsRotation_apply_of_mem_row nodup hrow hx]
    exact ih (List.formPerm_apply_mem_of_mem hx)

private theorem contourRowsRotation_bijOn_row {rows : List (List A)} {row : List A}
    (nodup : rows.flatten.Nodup) (hrow : row ∈ rows) :
    Set.BijOn (contourRowsRotation rows) {x | x ∈ row} {x | x ∈ row} := by
  refine ⟨?_, (contourRowsRotation rows).injective.injOn, ?_⟩
  · intro x hx
    change x ∈ row at hx
    change contourRowsRotation rows x ∈ row
    rw [contourRowsRotation_apply_of_mem_row nodup hrow hx]
    exact List.formPerm_apply_mem_of_mem hx
  · intro x hx
    change x ∈ row at hx
    have hmem : row.formPerm.symm x ∈ row := by
      apply List.mem_of_formPerm_apply_mem
      rw [Equiv.apply_symm_apply]
      exact hx
    refine ⟨row.formPerm.symm x, hmem, ?_⟩
    rw [contourRowsRotation_apply_of_mem_row nodup hrow hmem, Equiv.apply_symm_apply]

/-- When the rows cover the carrier, two points are in the same cycle
exactly when some row contains both. Singleton rows are included. -/
theorem contourRowsRotation_sameCycle_iff {rows : List (List A)}
    (nodup : rows.flatten.Nodup) (full : ∀ x : A, x ∈ rows.flatten) {x y : A} :
    (contourRowsRotation rows).SameCycle x y ↔ ∃ row ∈ rows, x ∈ row ∧ y ∈ row := by
  constructor
  · rintro ⟨n, hn⟩
    obtain ⟨row, hrow, hx⟩ := List.mem_flatten.mp (full x)
    refine ⟨row, hrow, hx, ?_⟩
    have hm := ((contourRowsRotation_bijOn_row nodup hrow).perm_zpow n).1 hx
    exact hn ▸ hm
  · rintro ⟨row, hrow, hx, hy⟩
    have hd := (List.nodup_flatten.mp nodup).1 row hrow
    cases row with
    | nil => simp at hx
    | cons first tail =>
      have hhead (z : A) (hz : z ∈ first :: tail) :
          (contourRowsRotation rows).SameCycle first z := by
        obtain ⟨n, hn, rfl⟩ := List.getElem_of_mem hz
        refine ⟨(n : ℤ), ?_⟩
        rw [zpow_natCast, contourRowsRotation_pow_apply_of_mem_row nodup hrow List.mem_cons_self,
          List.formPerm_pow_apply_head _ _ hd]
        simp only [Nat.mod_eq_of_lt hn]
      exact (hhead x hx).symm.trans (hhead y hy)

/-- The row-wise successor equations determine the entire rotation when
the rows cover the carrier. -/
theorem eq_contourRowsRotation_of_apply_eq {rows : List (List A)} (P : Equiv.Perm A)
    (nodup : rows.flatten.Nodup) (full : ∀ x : A, x ∈ rows.flatten)
    (h : ∀ row ∈ rows, ∀ x ∈ row, P x = row.formPerm x) : P = contourRowsRotation rows := by
  ext x
  obtain ⟨row, hrow, hx⟩ := List.mem_flatten.mp (full x)
  exact (h row hrow x hx).trans (contourRowsRotation_apply_of_mem_row nodup hrow hx).symm

/-- Reordering disjoint contour rows gives the same permutation. -/
theorem contourRowsRotation_eq_of_perm {rows rows' : List (List A)}
    (hperm : rows.Perm rows') (nodup : rows.flatten.Nodup) :
    contourRowsRotation rows = contourRowsRotation rows' := by
  have nodup' := hperm.flatten.nodup_iff.mp nodup
  ext x
  by_cases hx : x ∈ rows.flatten
  · obtain ⟨row, hrow, hm⟩ := List.mem_flatten.mp hx
    rw [contourRowsRotation_apply_of_mem_row nodup hrow hm,
      contourRowsRotation_apply_of_mem_row nodup' (hperm.mem_iff.mp hrow) hm]
  · rw [contourRowsRotation_apply_of_notMem_flatten hx,
      contourRowsRotation_apply_of_notMem_flatten (fun h => hx (hperm.flatten.mem_iff.mpr h))]

end SymPlGH.Source.Permutation
