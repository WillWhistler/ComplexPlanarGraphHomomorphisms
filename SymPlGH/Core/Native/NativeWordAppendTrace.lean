module

public import SymPlGH.Core.Native.NativeWordAddressedProgram
public import SymPlGH.Core.Native.NativeWordCutCompilerBound
public import Mathlib.Data.List.Infix

/-!
# Charge the appended constructors of a written word table

The addressed encoding fixes the old instructions, including their
operand numerals and signed leaf labels. A typed table with that
prefix extends the prior edit history by exactly its new rows.
-/

@[expose] public section

namespace SymPlGH.NativeOwner.WordDag

private theorem addressedInstruction_injective {n : ℕ} :
    Function.Injective (fun k : WordNode ℕ (Fin n) => (k.map Fin.val).addressedRow) := by
  intro a b rows
  cases a <;> cases b <;> simp_all [WordNode.map,WordNode.addressedRow,Fin.ext_iff]

/-- The addressed rows determine the typed program of a given width. -/
theorem addressedWord_injective {n : ℕ} :
    Function.Injective (WordDag.addressedWord (n := n)) := by
  intro a
  induction a with
  | nil => intro b _; cases b; rfl
  | push a command prior =>
    intro b same
    cases b with
    | push b next =>
      simp only [addressedWord_push] at same
      obtain ⟨old,last⟩ := List.append_inj same (by simp)
      have sameOld := prior old
      have sameCommand := addressedInstruction_injective (List.singleton_inj.mp last)
      cases sameOld
      cases sameCommand
      rfl

/-- An exact written prefix keeps the old cut history. Every new
instruction can be charged as one ordinary constructor. -/
theorem EditTrace.extend_addressed_prefix {n m births cuts : ℕ} {d : WordDag ℕ n}
    (trace : EditTrace ℕ d births cuts) (next : WordDag ℕ m)
    (retained : d.addressedWord <+: next.addressedWord) :
    Nonempty (EditTrace ℕ next (births+(m-n)) cuts) := by
  induction next with
  | nil =>
    have same : n = 0 := Nat.eq_zero_of_le_zero (by simpa using retained.length_le)
    subst n
    cases d
    exact ⟨trace⟩
  | @push width older instruction prior =>
    by_cases fits : n ≤ width
    · have oldRows : d.addressedWord <+: older.addressedWord := by
        rw [addressedWord_push,List.isPrefix_append_of_length (by simpa using fits)] at retained
        exact retained
      obtain ⟨previous⟩ := prior oldRows
      have charged : births+(width-n)+1 = births+(width+1-n) := by omega
      exact ⟨charged ▸ previous.append instruction⟩
    · have bound : n ≤ width+1 := by simpa using retained.length_le
      have same : n = width+1 := by omega
      subst n
      have sameTable := addressedWord_injective (retained.eq_of_length (by simp))
      subst d
      simpa only [Nat.sub_self,Nat.add_zero] using (show Nonempty (EditTrace ℕ _ births cuts) from ⟨trace⟩)

end SymPlGH.NativeOwner.WordDag
