module

public import SymPlGH.Core.Native.NativeWordCursorDepth
public import SymPlGH.Core.Native.NativeWordCursorCutProgram

/-!
# Count the instructions written by repeated word cuts

The trace charges structural constructors separately from the
copies made by a marked cut. Every copy fits within the bound
set by the structural constructors already written.
-/

@[expose] public section

namespace SymPlGH.NativeOwner

namespace WordDag

variable {A : Type*}

/-- A word program built by appending a constructor or applying an
original marked cursor. Counts are in those two event units. -/
inductive EditTrace (A : Type*) : {n : ℕ} → WordDag A n → ℕ → ℕ → Type _
  | empty : EditTrace A .nil 0 0
  | append {n born cuts : ℕ} {d : WordDag A n} (trace : EditTrace A d born cuts)
      (node : WordNode A (Fin n)) : EditTrace A (d.push node) (born+1) cuts
  | cut {n born cuts : ℕ} {d : WordDag A n} {i : Fin n} (trace : EditTrace A d born cuts)
      (cursor : WordCursor d i) (empty : Fin n) (emptyRead : d.read empty = [])
      (emptyNode : d.node empty = .empty) : EditTrace A (cursor.split empty emptyRead).extended.dag born (cuts+1)

/-- Every constructed address has height at most the number of
ordinary constructors. All cuts together add at most twice the
product of the two event counts. -/
theorem EditTrace.size_and_height {n born cuts : ℕ} {d : WordDag A n}
    (trace : EditTrace A d born cuts) : n ≤ born + 2 * born * cuts ∧ d.HeightBound born := by
  induction trace with
  | empty => exact ⟨Nat.le_refl _,fun i => i.elim0⟩
  | @append n b s d trace node ih =>
    refine ⟨?_,WordDag.HeightBound.push (fun i => Nat.le_trans (ih.2 i) (Nat.le_succ _)) node ?_⟩
    · simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one]
      omega
    · cases node with
      | empty => exact Nat.zero_le _
      | letter a orientation => exact Nat.zero_le _
      | cat x y =>
        exact Nat.succ_le_succ (Nat.max_le.mpr ⟨ih.2 x,ih.2 y⟩)
      | dual x => exact Nat.succ_le_succ (ih.2 x)
  | @cut n b s d i trace c empty emptyRead emptyNode ih =>
    have depth := Nat.le_trans c.depth_le_wordHeight (ih.2 i)
    have size := (c.split empty emptyRead).bound
    refine ⟨?_,(c.split_preserves_height empty emptyRead emptyNode ih.2).2.2.2⟩
    simp only [Nat.mul_add, Nat.mul_one]
    omega

end WordDag

namespace WordCursor

variable {A : Type*} {n : ℕ} {d : WordDag A n}

end WordCursor
end SymPlGH.NativeOwner
