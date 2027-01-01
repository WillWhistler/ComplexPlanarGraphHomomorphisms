module

public import SymPlGH.Bridge.BooleanCSP.BooleanCSPAffineSupportRowCorrect
public import SymPlGH.Algorithm.Pfaffian.NumericIncidenceParityAddRowsCorrect
public import SymPlGH.Complexity.Structured.OptionSome

/-!
# Source-paid elimination of fixed affine supports

The public numeric CSP word supplies a unary variable count and all
constraint scopes. A standard-TM2 program prints one empty pivot slot
per declared variable, pulls back the fixed local parity rows, and
runs the triangular Boolean elimination. The output is an
optional full-width basis, not an exponential list of solutions.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Problem.CSP
open SymPlGH.Algorithm.Pfaffian
open SymPlGH.Complexity.Structured

variable (P : Presentation 2) (language : WeightedLanguage P.K 2)
    {ι : P.K}
    (tables : FixedLanguageAffineSupportPhaseTables P language ι)

abbrev B_booleanCSPAffineSupportEliminationProgram := boolBitEncoding
abbrev LB_booleanCSPAffineSupportEliminationProgram := listBitEncoding B_booleanCSPAffineSupportEliminationProgram
abbrev R_booleanCSPAffineSupportEliminationProgram := prodBitEncoding LB_booleanCSPAffineSupportEliminationProgram B_booleanCSPAffineSupportEliminationProgram
abbrev O_booleanCSPAffineSupportEliminationProgram := optionBitEncoding R_booleanCSPAffineSupportEliminationProgram
abbrev BS_booleanCSPAffineSupportEliminationProgram := listBitEncoding O_booleanCSPAffineSupportEliminationProgram
abbrev OB_booleanCSPAffineSupportEliminationProgram := optionBitEncoding BS_booleanCSPAffineSupportEliminationProgram
private abbrev LR := listBitEncoding R_booleanCSPAffineSupportEliminationProgram

/-- Print exactly one unpivoted slot for every declared source
variable, with its count paid for by the public unary dimension. -/
noncomputable def fixedAffineSupportInitialBasisProgram :
    Program RawInstance BoolParityBasis
      RawInstance.complexityBitEncoding BS_booleanCSPAffineSupportEliminationProgram :=
  ((mapFramedList
    (constant unitBitEncoding O_booleanCSPAffineSupportEliminationProgram none)).comp unaryMarkers).comp
      RawInstance.variableCountUnaryProgram

/-- The initial basis has one empty slot per variable. -/
@[simp] theorem fixedAffineSupportInitialBasisProgram_run
    (code : RawInstance) :
    fixedAffineSupportInitialBasisProgram.run code =
      List.replicate code.variableCount none := by
  change (List.replicate code.variableCount ()).map
      (fun _ => (none : Option BoolParityRow)) =
    List.replicate code.variableCount none
  simp

/-- The source-paid triangular elimination program for a fixed
affine-support language. -/
noncomputable def fixedAffineSupportEliminationProgram :
    Program RawInstance (Option BoolParityBasis)
      RawInstance.complexityBitEncoding OB_booleanCSPAffineSupportEliminationProgram := by
  let initial := (optionSome BS_booleanCSPAffineSupportEliminationProgram).comp
    fixedAffineSupportInitialBasisProgram
  let rows := fixedAffineSupportAllRowsProgram P language tables
  exact boolAddRowsOptionProgram.comp (initial.fanout rows)

/-- The elimination program folds the row-addition step over all support rows. -/
@[simp] theorem fixedAffineSupportEliminationProgram_run
    (code : RawInstance) :
    (fixedAffineSupportEliminationProgram P language tables).run code =
      ((fixedAffineSupportAllRowsProgram P language tables).run code).foldl
        (fun state row => boolAddRowsOptionStep (state, row))
        (some (List.replicate code.variableCount none)) := by
  simp [fixedAffineSupportEliminationProgram]

/-- On a checked source, the costed machine agrees exactly with the
semantically certified parity-row eliminator. -/
theorem fixedAffineSupportEliminationProgram_checked
    (code : RawInstance)
    (_hwell : code.WellFormed language.toIndexedArityFamily) :
    (fixedAffineSupportEliminationProgram P language tables).run code =
      boolBasisAddRows (List.replicate code.variableCount none)
        ((fixedAffineSupportAllRowsProgram P language tables).run code) := by
  rw [fixedAffineSupportEliminationProgram_run]
  exact boolAddRowsOptionFold_eq_basisAddRows
    (List.replicate code.variableCount none)
    ((fixedAffineSupportAllRowsProgram P language tables).run code)
    (by
      induction code.variableCount with
      | zero => trivial
      | succ width ih =>
          change boolBasisWellShaped
            (none :: List.replicate width none)
          exact ih)
    (by
      intro row hrow
      simpa using fixedAffineSupportAllRowsProgram_width
        P language tables code row hrow)

end SymPlGH.Bridge
