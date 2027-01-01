module

public import SymPlGH.Bridge.BooleanCSPCaiFuOrdered.BooleanCSPCaiFuOrderedPortEntriesProgram

/-!
# One paid machine for a complete ordered adjacent path

The caller supplies the original numeric code, an indexed right
occurrence, a start port, a step count, and a unary intermediate-size
cap. The machine derives its own framed sector list from the original
right row, then runs one capped standard-TM2 threaded fold. No
proof-side incidence inverse or mutable port list is in its input.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Complexity SymPlGH.Complexity.Structured

abbrev N_booleanCSPCaiFuOrderedPathCappedProgram := natBitEncoding
abbrev BooleanCSPCaiFuOrderedPathCappedProgram.NN := prodBitEncoding N_booleanCSPCaiFuOrderedPathCappedProgram N_booleanCSPCaiFuOrderedPathCappedProgram
open BooleanCSPCaiFuOrderedPathCappedProgram
abbrev BooleanCSPCaiFuOrderedPathCappedProgram.NNN := prodBitEncoding N_booleanCSPCaiFuOrderedPathCappedProgram NN
abbrev BooleanCSPCaiFuOrderedPathCappedProgram.Code := numericCodeBitEncoding
noncomputable abbrev BooleanCSPCaiFuOrderedPathCappedProgram.Capped := cappedThreadStateEncoding Code
noncomputable abbrev Input_booleanCSPCaiFuOrderedPathCappedProgram := prodBitEncoding Capped NNN

/-- Complete source-paid ordered path printer, including the
same-left-row no-op branch. The cap is unary in the public input. -/
noncomputable def caiFuOrderedPathCappedProgram
    (binaryLabel : ℕ) :
    Program ((ℕ × NumericCode) × (ℕ × (ℕ × ℕ)))
      NumericCode Input_booleanCSPCaiFuOrderedPathCappedProgram Code := by
  let capped : Program _ (ℕ × NumericCode) Input_booleanCSPCaiFuOrderedPathCappedProgram Capped :=
    projectFirst Capped NNN
  let controls : Program _ (ℕ × (ℕ × ℕ)) Input_booleanCSPCaiFuOrderedPathCappedProgram NNN :=
    projectSecond Capped NNN
  let code : Program _ NumericCode Input_booleanCSPCaiFuOrderedPathCappedProgram Code :=
    (projectSecond unaryNatBitEncoding Code).comp capped
  let entries : Program _ (List (ℕ × (ℕ × ℕ))) Input_booleanCSPCaiFuOrderedPathCappedProgram
      (listBitEncoding NNN) :=
    caiFuOrderedPortEntriesProgram.comp (code.fanout controls)
  exact (caiFuOrderedNumericCappedFold binaryLabel).comp
    (capped.fanout entries)

/-- The capped path program folds the chord steps along the path within the cap. -/
@[simp] theorem caiFuOrderedPathCappedProgram_run
    (binaryLabel cap : ℕ) (code : NumericCode)
    (selected start steps : ℕ) :
    (caiFuOrderedPathCappedProgram binaryLabel).run
      ((cap, code), (selected, (start, steps))) =
      (caiFuOrderedNumericCappedFold binaryLabel).run
        ((cap, code),
          caiFuOrderedPortEntriesProgram.run
            (code, (selected, (start, steps)))) := by
  have hcode :
      ((projectSecond unaryNatBitEncoding Code).comp
        (projectFirst Capped NNN)).run
          ((cap, code), (selected, (start, steps))) = code := rfl
  simp only [caiFuOrderedPathCappedProgram, Program.comp_run,
    Program.fanout_run, projectFirst_run, projectSecond_run]
  rw [hcode]

/-- On a certified original source and in-range selected interval,
the one composed standard-TM2 machine prints the exact final planar
physical code, under the explicit unary prefix-size certificate. -/
theorem caiFuOrderedPathCappedProgram_physical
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
    (caiFuOrderedPathCappedProgram binaryLabel.val).run
      ((cap, original.val.toNumeric),
        (selected.val, (start, steps))) =
      (caiFuOrderedPhysicalPath right original scalar binaryLabel
        htable
        (caiFuOriginalAdjacentRightPath original.val selected start
          steps hbound)).1.val.toNumeric := by
  rw [caiFuOrderedPathCappedProgram_run,
    caiFuOrderedPortEntriesProgram_exact original.val selected
      start steps hbound]
  exact caiFuOrderedNumericCappedFold_physical
    right original scalar binaryLabel htable
    (caiFuOriginalAdjacentRightPath original.val selected start
      steps hbound) cap hcap

end SymPlGH.Bridge
