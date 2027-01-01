module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivDecoCopiesP
public import SymPlGH.Paper.Section14RecordPlusEntryValueProgramsRefP

/-!
# The address of the copy of an island entry as a program (Section 14.10, Lemma 14.47; Lemma 14.37)

The address of the copy of the word at an offset (`copyBase`) is the base plus the lengths of the copies before the
first word at that offset (`copyBase_eq`); so it is a program on the words with their offsets, the base and the offset
(`copyBaseP`, `copyBaseP_run`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity
  SymPlGH.Complexity.Structured
open SymPlGH.Record.Direct.CompileProg (PB RB ifProgram ifProgram_run)
open SymPlGH.Record.Direct.CoreProg (mapWithProgram mapWithProgram_run entProgram entProgram_run inProgram inProgram_run natProgram natProgram_run takeP takeP_run
  lengthProgram lengthProgram_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (addP addP_run)

/-- **The address of the copy of the word at an offset**: the base plus the lengths of the copies before the first
word at that offset. -/
theorem copyBase_eq : ∀ (b : ℕ) (cs : List (ℕ × Word)) (off : ℕ),
    copyBase b cs off = b + ((cs.take ((cs.findIdx? fun cw => decide (cw.1 = off)).getD cs.length)).map
      fun cw => copyLen cw.2.length).sum
  | b, [], off => by simp [copyBase]
  | b, (o', W') :: rest, off => by
      rw [List.findIdx?_cons]
      by_cases h : o' = off
      · simp [copyBase, h]
      · simp only [copyBase, h, ↓reduceIte, decide_false, Bool.false_eq_true, List.length_cons]
        rw [copyBase_eq (b + copyLen W'.length) rest off]
        cases rest.findIdx? (fun cw => decide (cw.1 = off)) <;> simp [Nat.add_assoc]

section Prog

variable {Z : Type} {eZ : BitEncoding Z} (csP : Program Z (List (ℕ × Word)) eZ CsB) (bP offP : Program Z ℕ eZ NB)

/-- **The address of the copy of the word at an offset** (`copyBase`), as a program. -/
def copyBaseP : Program Z ℕ eZ NB :=
  addP bP (naturalListSum.comp (mapWithProgram (takeP ((optionGetD NB 0).comp
      (ifProgram ((optionIsSome NB).comp (findIdxP csP (eqNatV ((projectFirst NB RB).comp (entProgram CwB)) (inProgram offP))))
        (findIdxP csP (eqNatV ((projectFirst NB RB).comp (entProgram CwB)) (inProgram offP)))
        ((optionSome NB).comp (lengthProgram csP)))) csP)
    (copyLenP (lengthProgram ((projectSecond NB RB).comp (entProgram CwB))))))

theorem copyBaseP_run (z : Z) : (copyBaseP csP bP offP).run z = copyBase (bP.run z) (csP.run z) (offP.run z) := by
  rw [copyBase_eq]
  simp only [copyBaseP, addP_run, Program.comp_run, naturalListSum_run, mapWithProgram_run, takeP_run, optionGetD_run,
    ifProgram_run, optionIsSome_run, findIdxP_run, eqNatV_run, projectFirst_run, entProgram_run, inProgram_run, optionSome_run,
    lengthProgram_run, copyLenP_run, projectSecond_run, List.map_take]
  have ho : ∀ (o : Option ℕ) (n : ℕ), (if o.isSome = true then o else some n).getD 0 = o.getD n := by
    intro o n; cases o <;> rfl
  simp only [ho]
  rfl

end Prog

end SymPlGH.Paper.Section14Record
