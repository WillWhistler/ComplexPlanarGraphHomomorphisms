module

public import SymPlGH.Core.Finite.FiniteTensor
public import Mathlib.Data.Fin.Tuple.Basic
public import Batteries.Control.Lemmas
public import Batteries.Data.BinomialHeap.Basic
public import Batteries.Data.UInt
public import Batteries.Lean.HashSet
public import Batteries.Lean.Meta.DiscrTree
public import Batteries.Lean.Meta.Inaccessible
public import Batteries.Lean.PersistentHashSet
public import Batteries.Linter.Misc
public import Batteries.Linter.Simp
public import Mathlib.Data.Set.Insert
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.GRewrite
public import Mathlib.Tactic.TypeStar

/-!
# Grouping the outputs of repeated one-wire copying

The horizontal tensor power of a one-wire copy has output order
`x₀,x₀,x₁,x₁,…`. A single coordinate permutation changes this to the
two cable blocks `x₀,x₁,…,x₀,x₁,…`. The definitions include width zero.
-/

@[expose] public section

namespace SymPlGH.Core

/-- The interleaved output of one copy on every coordinate of a cable. -/
def interleavedCableCopyRow {D : Type*} (width : ℕ)
    (input : Fin width → D) : Fin (width + width) → D :=
  fun output => input ⟨output.val / 2, by
    have := output.isLt
    omega⟩

/-- Appending one more copied strand appends exactly its two equal
output coordinates to the interleaved row. -/
theorem interleavedCableCopyRow_succ
    {D : Type*} (width : ℕ)
    (input : Fin (width + 1) → D) :
    interleavedCableCopyRow (width + 1) input ∘
        Fin.cast (by omega :
          (width + width) + 2 = (width + 1) + (width + 1)) =
      Fin.append
        (interleavedCableCopyRow width (input ∘ Fin.castSucc))
        (fun _ : Fin 2 => input (Fin.last width)) := by
  funext index
  refine Fin.addCases (fun old => ?_) (fun newest => ?_) index
  · rw [Fin.append_left]
    apply congrArg input
    apply Fin.ext
    simp
  · rw [Fin.append_right]
    apply congrArg input
    apply Fin.ext
    change (width + width + newest.val) / 2 = width
    have := newest.isLt
    omega

/-- The interleaved copy condition at one larger width splits into the
old cable condition and the last two equal output coordinates. -/
theorem interleavedCableCopyRow_succ_eq_iff
    {D : Type*} (width : ℕ)
    (row : Fin ((width + 1) + (width + 1)) → D)
    (input : Fin (width + 1) → D) :
    row = interleavedCableCopyRow (width + 1) input ↔
      (row ∘ Fin.cast (by omega :
            (width + width) + 2 = (width + 1) + (width + 1))) ∘
          Fin.castAdd 2 =
        interleavedCableCopyRow width (input ∘ Fin.castSucc) ∧
      (row ∘ Fin.cast (by omega :
            (width + width) + 2 = (width + 1) + (width + 1))) ∘
          Fin.natAdd (width + width) =
        (fun _ : Fin 2 => input (Fin.last width)) := by
  let hcount : (width + width) + 2 =
      (width + 1) + (width + 1) := by omega
  let oldRow : Fin ((width + width) + 2) → D :=
    row ∘ Fin.cast hcount
  have htarget :
      interleavedCableCopyRow (width + 1) input ∘
          Fin.cast hcount =
        Fin.append
          (interleavedCableCopyRow width (input ∘ Fin.castSucc))
          (fun _ : Fin 2 => input (Fin.last width)) :=
    interleavedCableCopyRow_succ width input
  constructor
  · intro h
    subst row
    constructor
    · rw [htarget]
      funext index
      simp
    · rw [htarget]
      funext index
      simp
  · rintro ⟨hfirst, hsecond⟩
    have hdecomp : oldRow = Fin.append
        (oldRow ∘ Fin.castAdd 2)
        (oldRow ∘ Fin.natAdd (width + width)) :=
      Fin.append_castAdd_natAdd.symm
    have hcast : oldRow =
        interleavedCableCopyRow (width + 1) input ∘
          Fin.cast hcount := by
      rw [hdecomp, hfirst, hsecond]
      exact htarget.symm
    funext index
    have h := congrFun hcast (Fin.cast hcount.symm index)
    simpa [oldRow, Function.comp_def] using h

/-- A grouped output index points to the corresponding interleaved
output index. The first block uses even positions and the second uses
odd positions. -/
def groupedToInterleavedIndex (width : ℕ)
    (index : Fin (width + width)) : Fin (width + width) :=
  if h : index.val < width then
    ⟨2 * index.val, by have := index.isLt; omega⟩
  else
    ⟨2 * (index.val - width) + 1,
      by have := index.isLt; omega⟩

/-- Inverse of the grouped-to-interleaved coordinate map. -/
def interleavedToGroupedIndex (width : ℕ)
    (index : Fin (width + width)) : Fin (width + width) :=
  if index.val % 2 = 0 then
    ⟨index.val / 2, by have := index.isLt; omega⟩
  else
    ⟨width + index.val / 2, by have := index.isLt; omega⟩

/-- Passing from grouped to interleaved order and back is the identity. -/
theorem interleavedToGrouped_groupedToInterleaved
    (width : ℕ) (index : Fin (width + width)) :
    interleavedToGroupedIndex width
      (groupedToInterleavedIndex width index) = index := by
  apply Fin.ext
  unfold groupedToInterleavedIndex interleavedToGroupedIndex
  split_ifs <;> simp_all; omega

/-- Passing from interleaved to grouped order and back is the identity. -/
theorem groupedToInterleaved_interleavedToGrouped
    (width : ℕ) (index : Fin (width + width)) :
    groupedToInterleavedIndex width
      (interleavedToGroupedIndex width index) = index := by
  apply Fin.ext
  unfold interleavedToGroupedIndex
  by_cases hparity : index.val % 2 = 0
  · simp only [ite_eq_left hparity]
    unfold groupedToInterleavedIndex
    have hsmall : index.val / 2 < width := by
      have := index.isLt
      omega
    simp only [Fin.val_mk, dite_eq_left hsmall]
    omega
  · simp only [ite_eq_right hparity]
    unfold groupedToInterleavedIndex
    have hlarge : ¬width + index.val / 2 < width := by omega
    simp only [Fin.val_mk, dite_eq_right hlarge]
    omega

/-- Explicit finite permutation that groups the two copies of every
cable coordinate. -/
def cableCopyOutputShuffle (width : ℕ) :
    Equiv.Perm (Fin (width + width)) where
  toFun := groupedToInterleavedIndex width
  invFun := interleavedToGroupedIndex width
  left_inv := interleavedToGrouped_groupedToInterleaved width
  right_inv := groupedToInterleaved_interleavedToGrouped width

/-- The output shuffle turns interleaved copying into literal two-block
copying, without requiring any domain element to exist. -/
theorem interleavedCableCopyRow_comp_shuffle
    {D : Type*} (width : ℕ) (input : Fin width → D) :
    interleavedCableCopyRow width input ∘
        cableCopyOutputShuffle width =
      Fin.append input input := by
  funext index
  refine Fin.addCases (fun first => ?_) (fun second => ?_) index
  · have hsmall : (Fin.castAdd width first).val < width := by
      exact first.isLt
    simp [interleavedCableCopyRow, cableCopyOutputShuffle,
      groupedToInterleavedIndex]
  · have hlarge : ¬(Fin.natAdd width second).val < width := by
      simp
    rw [Fin.append_right]
    simp [interleavedCableCopyRow, cableCopyOutputShuffle,
      groupedToInterleavedIndex]
    have hnot : ¬ second.val + width < width := by omega
    simp only [dite_eq_right hnot, Fin.val_mk]
    apply congrArg input
    apply Fin.ext
    change (2 * second.val + 1) / 2 = second.val
    omega

end SymPlGH.Core
