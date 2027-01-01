module

public import SymPlGH.Bridge.BooleanCSP.BooleanCSPProductTypeParityRowsCorrect
public import SymPlGH.Algorithm.Pfaffian.NumericIncidenceParityAddRowsCorrect
public import SymPlGH.Algorithm.Pfaffian.NumericIncidenceParityBackSubstituteMachine
public import SymPlGH.Complexity.Structured.FramedListMap
public import SymPlGH.Complexity.Structured.Constant
public import SymPlGH.Complexity.Structured.Conditional

/-!
# Costed parity-feasibility solver for product-type Boolean CSPs

The source-paid parity rows feed the generic Boolean triangular-basis
machine. The result is one satisfying variable-bit row, or `none`
when the equality/disequality constraints are inconsistent. This
module solves the binary parity constraints only; weighted component evaluation requires an
additional component packet and field arithmetic.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Problem.CSP
open SymPlGH.Algorithm.Pfaffian
open SymPlGH.Complexity.Structured

variable (P : Presentation 2) (language : WeightedLanguage P.K 2)
    (data : FixedLanguageProductTypeData P language)

abbrev B_booleanCSPProductTypeParitySolverProgram := boolBitEncoding
abbrev LB_booleanCSPProductTypeParitySolverProgram := listBitEncoding B_booleanCSPProductTypeParitySolverProgram
abbrev R_booleanCSPProductTypeParitySolverProgram := prodBitEncoding LB_booleanCSPProductTypeParitySolverProgram B_booleanCSPProductTypeParitySolverProgram
abbrev O_booleanCSPProductTypeParitySolverProgram := optionBitEncoding R_booleanCSPProductTypeParitySolverProgram
abbrev BS_booleanCSPProductTypeParitySolverProgram := listBitEncoding O_booleanCSPProductTypeParitySolverProgram
abbrev OB_booleanCSPProductTypeParitySolverProgram := optionBitEncoding BS_booleanCSPProductTypeParitySolverProgram
abbrev BooleanCSPProductTypeParitySolverProgram.OV := optionBitEncoding LB_booleanCSPProductTypeParitySolverProgram
open BooleanCSPProductTypeParitySolverProgram

/-- Standard-TM2 optional back substitution on an optional Boolean
triangular basis. -/
noncomputable def productTypeOptionalBackSubstituteProgram :
    Program (Option BoolParityBasis) (Option (List Bool)) OB_booleanCSPProductTypeParitySolverProgram OV := by
  let present := optionIsSomeProgram BS_booleanCSPProductTypeParitySolverProgram
  let basis := optionGetD BS_booleanCSPProductTypeParitySolverProgram []
  let solved := (optionSomeProgram LB_booleanCSPProductTypeParitySolverProgram).comp
    (boolBackSubstituteProgram.comp basis)
  let absent := constant OB_booleanCSPProductTypeParitySolverProgram OV none
  exact (selectByBool OV).comp
    (present.fanout (solved.fanout absent))

@[simp] theorem productTypeOptionalBackSubstituteProgram_run
    (basis : Option BoolParityBasis) :
    productTypeOptionalBackSubstituteProgram.run basis =
      basis.map boolBasisBackSubstitute := by
  cases basis <;> rfl

/-- Build an empty triangular basis with one physical pivot slot for
each declared source variable. -/
noncomputable def productTypeInitialBasisProgram :
    Program RawInstance (Option BoolParityBasis)
      RawInstance.complexityBitEncoding OB_booleanCSPProductTypeParitySolverProgram :=
  (optionSomeProgram BS_booleanCSPProductTypeParitySolverProgram).comp
    ((mapFramedList (constant unitBitEncoding O_booleanCSPProductTypeParitySolverProgram none)).comp
      (unaryMarkers.comp RawInstance.variableCountUnaryProgram))

@[simp] theorem productTypeInitialBasisProgram_run
    (code : RawInstance) :
    productTypeInitialBasisProgram.run code =
      some (List.replicate code.variableCount none) := by
  simp [productTypeInitialBasisProgram, unaryMarkers]

/-- A source-paid Boolean parity solver using the printed full-width
equations. Every component of the program has standard two-tape
polynomial bit cost. -/
noncomputable def fixedProductTypeParitySolverProgram :
    Program RawInstance (Option (List Bool))
      RawInstance.complexityBitEncoding OV :=
  productTypeOptionalBackSubstituteProgram.comp
    (boolAddRowsOptionProgram.comp
      (productTypeInitialBasisProgram.fanout
        (fixedProductTypeParityRowsProgram P language data)))

private theorem productTypeEmptyBasis_wellShaped (width : ℕ) :
    boolBasisWellShaped (List.replicate width none) := by
  induction width with
  | zero => trivial
  | succ width ih =>
      change boolBasisWellShaped (none :: List.replicate width none)
      exact ih

/-- The physical machine executes the generic exact Boolean row
solver on the source-paid parity equations. -/
theorem fixedProductTypeParitySolverProgram_run
    (code : RawInstance) :
    (fixedProductTypeParitySolverProgram P language data).run code =
      boolSolveRows code.variableCount
        ((fixedProductTypeParityRowsProgram P language data).run code) := by
  simp only [fixedProductTypeParitySolverProgram, Program.comp_run,
    Program.fanout_run, productTypeOptionalBackSubstituteProgram_run,
    boolAddRowsOptionProgram_run,
    productTypeInitialBasisProgram_run]
  rw [boolAddRowsOptionFold_eq_basisAddRows]
  · rfl
  · exact productTypeEmptyBasis_wellShaped code.variableCount
  · intro row hrow
    simpa using fixedProductTypeParityRowsProgram_width
      P language data code row hrow

end SymPlGH.Bridge
