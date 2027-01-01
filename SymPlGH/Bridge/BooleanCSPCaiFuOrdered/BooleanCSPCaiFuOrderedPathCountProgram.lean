module

public import SymPlGH.Bridge.BooleanCSPCaiFuOrdered.BooleanCSPCaiFuOrderedPhysicalRightLength
public import SymPlGH.Complexity.Structured.FramedListLength

/-!
# Paid chord count for the ordered adjacent path

The printed numeric code has one additional right row for each
distinct-left sector. A standard-TM2 scanner reads the right-row
lengths of the original and printed codes and subtracts them. Thus
the scalar correction is read from actual printed data.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Complexity SymPlGH.Complexity.Structured

abbrev N_booleanCSPCaiFuOrderedPathCountProgram := natBitEncoding
abbrev BooleanCSPCaiFuOrderedPathCountProgram.NN := prodBitEncoding N_booleanCSPCaiFuOrderedPathCountProgram N_booleanCSPCaiFuOrderedPathCountProgram
open BooleanCSPCaiFuOrderedPathCountProgram
abbrev BooleanCSPCaiFuOrderedPathCountProgram.NNN := prodBitEncoding N_booleanCSPCaiFuOrderedPathCountProgram NN
abbrev R_booleanCSPCaiFuOrderedPathCountProgram := numericRowBitEncoding
abbrev BooleanCSPCaiFuOrderedPathCountProgram.LR := listBitEncoding R_booleanCSPCaiFuOrderedPathCountProgram
abbrev BooleanCSPCaiFuOrderedPathCountProgram.Sides := prodBitEncoding LR LR
abbrev BooleanCSPCaiFuOrderedPathCountProgram.Code := numericCodeBitEncoding
noncomputable abbrev BooleanCSPCaiFuOrderedPathCountProgram.Capped := cappedThreadStateEncoding Code
noncomputable abbrev Input_booleanCSPCaiFuOrderedPathCountProgram := prodBitEncoding Capped NNN

/-- Scan the physical framed list of right rows in a numeric code. -/
noncomputable def caiFuNumericRightLengthProgram :
    Program NumericCode ℕ Code N_booleanCSPCaiFuOrderedPathCountProgram :=
  (lengthFramedList R_booleanCSPCaiFuOrderedPathCountProgram).comp
    ((projectSecond LR LR).comp (projectSecond N_booleanCSPCaiFuOrderedPathCountProgram Sides))

/-- The right length program returns the number of right rows. -/
@[simp] theorem caiFuNumericRightLengthProgram_run
    (code : NumericCode) :
    caiFuNumericRightLengthProgram.run code = code.2.2.length := by
  simp [caiFuNumericRightLengthProgram]

/-- One composed machine prints the complete physical code and its
number of emitted binary chords. The right-row difference is
truncated subtraction, so the program is total on malformed input. -/
noncomputable def caiFuOrderedPathCappedWithCountProgram
    (binaryLabel : ℕ) :
    Program ((ℕ × NumericCode) × (ℕ × (ℕ × ℕ)))
      (NumericCode × ℕ) Input_booleanCSPCaiFuOrderedPathCountProgram (prodBitEncoding Code N_booleanCSPCaiFuOrderedPathCountProgram) := by
  let original : Program _ NumericCode Input_booleanCSPCaiFuOrderedPathCountProgram Code :=
    (projectSecond unaryNatBitEncoding Code).comp
      (projectFirst Capped NNN)
  let printed := caiFuOrderedPathCappedProgram binaryLabel
  let emitted : Program _ ℕ Input_booleanCSPCaiFuOrderedPathCountProgram N_booleanCSPCaiFuOrderedPathCountProgram :=
    subtract.comp
      (((caiFuNumericRightLengthProgram).comp printed).fanout
        ((caiFuNumericRightLengthProgram).comp original))
  exact printed.fanout emitted

/-- The capped path program with count also returns the number of right rows. -/
@[simp] theorem caiFuOrderedPathCappedWithCountProgram_run
    (binaryLabel cap : ℕ) (code : NumericCode)
    (selected start steps : ℕ) :
    (caiFuOrderedPathCappedWithCountProgram binaryLabel).run
      ((cap, code), (selected, (start, steps))) =
      let printed := (caiFuOrderedPathCappedProgram binaryLabel).run
        ((cap, code), (selected, (start, steps)))
      (printed, printed.2.2.length - code.2.2.length) := by
  have hcode :
      ((projectSecond unaryNatBitEncoding Code).comp
        (projectFirst Capped NNN)).run
          ((cap, code), (selected, (start, steps))) = code := rfl
  simp only [caiFuOrderedPathCappedWithCountProgram,
    Program.fanout_run, Program.comp_run,
    caiFuNumericRightLengthProgram_run, subtract_run]
  rw [hcode]

/-- On a certified source, the paid count is exactly the number of
physical chords, including cancellation sectors on one left row. -/
theorem caiFuOrderedPathCappedWithCountProgram_physical
    {F : Type} [Field F]
    (right : List (Statement.Signature F 2))
    (original : CaiFuEQcRawSource right)
    (selected : Fin original.val.right.length)
    (start steps : ℕ)
    (hbound : start + steps <
      (original.val.right.get selected).ports.length)
    (scalar : F) (binaryLabel : Fin right.length)
    (htable : right.get binaryLabel =
      caiFuScaledDoubleOneSignature scalar)
    (cap : ℕ)
    (hcap : CaiFuOrderedNumericPrefixFits binaryLabel.val cap
      original.val.toNumeric
      (caiFuOriginalAdjacentNumericEntries original.val
        (caiFuOriginalAdjacentRightPath original.val selected start
          steps hbound))) :
    (caiFuOrderedPathCappedWithCountProgram binaryLabel.val).run
      ((cap, original.val.toNumeric),
        (selected.val, (start, steps))) =
      let pairs := caiFuOriginalAdjacentRightPath original.val
        selected start steps hbound
      let final := caiFuOrderedPhysicalPath right original scalar
        binaryLabel htable pairs
      (final.1.val.toNumeric,
        caiFuOriginalAdjacentChordCount original pairs) := by
  rw [caiFuOrderedPathCappedWithCountProgram_run,
    caiFuOrderedPathCappedProgram_physical right original selected
      start steps hbound scalar binaryLabel htable cap hcap]
  dsimp only
  have hlength := caiFuOrderedPhysicalPath_rightLength right
    original scalar binaryLabel htable
    (caiFuOriginalAdjacentRightPath original.val selected start
      steps hbound)
  simp only [RawCode.toNumeric, List.length_map]
  rw [hlength]
  congr 1
  omega

end SymPlGH.Bridge
