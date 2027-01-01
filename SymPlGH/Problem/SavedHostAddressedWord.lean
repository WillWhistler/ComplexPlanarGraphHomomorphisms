module

public import SymPlGH.Problem.RecursiveHostArchive
public import SymPlGH.Core.Native.NativeFringeReplayWordProgram

/-!
# Write the saved host word in the original addressed table

A saved decoder retains its old address. A product writes one
concatenation on its two actual children. A saved strip writes one
dual and two concatenations, preserving the child's association.
-/

@[expose] public section

namespace SymPlGH.Record

open SymPlGH.NativeOwner

/-- The new root together with the literal original instruction prefix. -/
structure SavedHostAddressedWord {n : ℕ} (before : WordDag ℕ n) where
  size : ℕ
  dag : WordDag ℕ size
  root : Fin size
  retained : before.addressedWord <+: dag.addressedWord

namespace SavedHostAddressedWord

variable {n : ℕ} {d : WordDag ℕ n}

/-- The unchanged address has no new instructions. -/
def old (d : WordDag ℕ n) (root : Fin n) : SavedHostAddressedWord d :=
  ⟨n,d,root,List.prefix_refl _⟩

/-- A saved host addressed word has at least `n` nodes. -/
theorem grows (w : SavedHostAddressedWord d) : n ≤ w.size := by
  simpa only [WordDag.addressedWord_length] using w.retained.length_le

/-- Retype a known original address in the extended instruction table. -/
def keep (w : SavedHostAddressedWord d) (address : Fin n) : Fin w.size :=
  address.castLE w.grows

/-- The same original strip is used at the two ends of the child. -/
def throughStrip (w : SavedHostAddressedWord d) (strip : Fin n) : SavedHostAddressedWord d where
  size := w.size+3
  dag := w.dag.afterFringeInterchange w.root (w.keep strip)
  root := Fin.last (w.size+2)
  retained := w.retained.trans (by
    simp only [WordDag.afterFringeInterchange,WordDag.addressedWord_push,List.append_assoc]
    exact List.prefix_append _ _)

/-- Append the parent after the two printed products. -/
def join (left : SavedHostAddressedWord d) (right : SavedHostAddressedWord left.dag) :
    SavedHostAddressedWord d where
  size := right.size+1
  dag := right.dag.push (.cat (right.keep left.root) right.root)
  root := Fin.last right.size
  retained := left.retained.trans (right.retained.trans (by
    rw [WordDag.addressedWord_push]
    exact List.prefix_append _ _))

end SavedHostAddressedWord

namespace SavedHostTree

/-- Write the moved interval following its actual product structure.
Original handles keep their addresses even when several leaves
refer to the same old word. -/
def addressedWord : (tree : SavedHostTree) → {n : ℕ} → (d : WordDag ℕ n) →
    Fin n → (ArchivedHostFringe → Fin n) → (ℕ → Fin n) → SavedHostAddressedWord d
  | .leaf none _, _, d, empty, _, _ => .old d empty
  | .leaf (some f) _, _, d, _, fringe, _ => .old d (fringe f)
  | .unary address _ child, _, d, empty, fringe, strip =>
    (addressedWord child d empty fringe strip).throughStrip (strip address)
  | .binary _ _ first last, _, d, empty, fringe, strip =>
    let left := addressedWord first d empty fringe strip
    left.join (addressedWord last left.dag (left.keep empty) (left.keep ∘ fringe) (left.keep ∘ strip))

end SavedHostTree

end SymPlGH.Record
