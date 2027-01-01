module

public import Mathlib.Data.List.OfFn
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Logic.Equiv.Fin.Basic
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
# Block numbering of a flattened family of lists

The entries of `(List.ofFn f).flatten` are numbered by pairs `(i, k)` with
`k < (f i).length`; the pair `(i, k)` sits at the offset of block `i` plus `k`.
The same numbering serves any family of block widths.
-/

@[expose] public section

namespace SymPlGH.FlattenBlocks

open scoped BigOperators

/-- The offset of block `i`: the total width of the earlier blocks. -/
def offset {m : ℕ} (len : Fin m → ℕ) (i : Fin m) : ℕ :=
  ∑ j : Fin m, if j < i then len j else 0

/-- The first block has offset zero. -/
theorem offset_zero {m : ℕ} (len : Fin (m + 1) → ℕ) : offset len 0 = 0 := by
  simp [offset]

/-- The offset of block `i + 1` is the length of block `0` plus the offset of block `i` among the
    remaining blocks. -/
theorem offset_succ {m : ℕ} (len : Fin (m + 1) → ℕ) (i : Fin m) :
    offset len i.succ = len 0 + offset (fun j => len j.succ) i := by
  simp only [offset, Fin.sum_univ_succ, Fin.succ_pos, ite_true, Fin.succ_lt_succ_iff]

/-- Earlier blocks end before later blocks start. -/
theorem offset_add_le {m : ℕ} (len : Fin m → ℕ) {i j : Fin m} (h : i < j) :
    offset len i + len i ≤ offset len j := by
  unfold offset
  have split : ∀ k : Fin m, (if k < j then len k else 0) =
      (if k < i then len k else 0) + (if k = i then len k else 0) +
        (if i < k ∧ k < j then len k else 0) := by
    intro k
    rcases lt_trichotomy k i with lt | eq | gt
    · simp [lt, lt.trans h, ne_of_lt lt, not_lt_of_gt lt]
    · subst eq; simp [h]
    · simp [not_lt_of_gt gt, ne_of_gt gt, gt]
  rw [Finset.sum_congr rfl (fun k _ => split k), Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_ite_eq']
  simp

/-- Every block ends within the total length. -/
theorem offset_add_le_total {m : ℕ} (len : Fin m → ℕ) (i : Fin m) :
    offset len i + len i ≤ ∑ j, len j := by
  unfold offset
  have split : ∀ k : Fin m, len k =
      (if k < i then len k else 0) + (if k = i then len k else 0) +
        (if i < k then len k else 0) := by
    intro k
    rcases lt_trichotomy k i with lt | eq | gt
    · simp [lt, ne_of_lt lt, not_lt_of_gt lt]
    · subst eq; simp
    · simp [not_lt_of_gt gt, ne_of_gt gt, gt]
  conv_rhs => rw [Finset.sum_congr rfl (fun k _ => split k)]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq']
  simp

/-- The block numbering into the total width. -/
def blockIndex {m : ℕ} (len : Fin m → ℕ) (x : Σ i : Fin m, Fin (len i)) : Fin (∑ j, len j) :=
  ⟨offset len x.1 + x.2, lt_of_lt_of_le (Nat.add_lt_add_left x.2.isLt _)
    (offset_add_le_total len x.1)⟩

/-- Block indices are injective. -/
theorem blockIndex_injective {m : ℕ} (len : Fin m → ℕ) : Function.Injective (blockIndex len) := by
  rintro ⟨i, k⟩ ⟨j, l⟩ h
  have h' : offset len i + k = offset len j + l := congrArg Fin.val h
  rcases lt_trichotomy i j with lt | rfl | gt
  · have := offset_add_le len lt
    have := k.isLt
    omega
  · have : k = l := Fin.ext (by omega)
    subst this; rfl
  · have := offset_add_le len gt
    have := l.isLt
    omega

/-- **The block numbering is a bijection.** -/
noncomputable def blockEquiv {m : ℕ} (len : Fin m → ℕ) : (Σ i : Fin m, Fin (len i)) ≃ Fin (∑ j, len j) :=
  Equiv.ofBijective (blockIndex len) ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨blockIndex_injective len, by simp⟩)

/-- The flattened index of an entry is its block offset plus its position in the block. -/
@[simp] theorem blockEquiv_val {m : ℕ} (len : Fin m → ℕ) (x : Σ i : Fin m, Fin (len i)) :
    (blockEquiv len x).val = offset len x.1 + x.2.val := rfl

/-- The flattened list of a family of lists has the sum of their lengths. -/
theorem length_flatten_ofFn {α : Type*} {m : ℕ} (f : Fin m → List α) :
    (List.ofFn f).flatten.length = ∑ j, (f j).length := by
  simp [List.length_flatten, List.sum_ofFn]

/-- Reading a flattened family at a block position, as an optional entry. -/
theorem getElem?_flatten_ofFn {α : Type*} {m : ℕ} (f : Fin m → List α) (i : Fin m) (k : ℕ)
    (hk : k < (f i).length) :
    (List.ofFn f).flatten[offset (fun j => (f j).length) i + k]? = (f i)[k]? := by
  induction m with
  | zero => exact i.elim0
  | succ m ih =>
    rw [List.ofFn_succ, List.flatten_cons]
    revert hk
    refine Fin.cases ?_ (fun i => ?_) i
    · intro hk
      rw [offset_zero, zero_add, List.getElem?_append_left hk]
    · intro hk
      rw [offset_succ, List.getElem?_append_right (by omega)]
      simp only [Nat.add_assoc, Nat.add_sub_cancel_left]
      exact ih (fun j => f j.succ) i hk

end SymPlGH.FlattenBlocks
