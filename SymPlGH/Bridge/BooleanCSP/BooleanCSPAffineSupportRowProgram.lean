module

public import SymPlGH.Bridge.BooleanCSP.BooleanCSPAffineSupportTables
public import SymPlGH.Problem.CSPMalTsevPaletteAdapterProgram
public import SymPlGH.Problem.CSPWholeFreeVariableScalar
public import SymPlGH.Complexity.Structured.FramedListSelect
public import SymPlGH.Complexity.Structured.UnaryRange

/-!
# Source-paid affine support equations

A local parity row is pulled back along a physical constraint scope.
For each declared source variable, its global coefficient is the XOR
of all local coefficients at ports carrying that variable ID. The
source's unary variable count pays for each global coefficient, while
its constraint and scope frames pay for the remaining loops. Repeated
scope variables are aggregated by XOR; zero-arity rows are retained.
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

abbrev N_booleanCSPAffineSupportRowProgram := natBitEncoding
abbrev U_booleanCSPAffineSupportRowProgram := unaryNatBitEncoding
abbrev B_booleanCSPAffineSupportRowProgram := boolBitEncoding
abbrev LN_booleanCSPAffineSupportRowProgram := listBitEncoding N_booleanCSPAffineSupportRowProgram
abbrev LB_booleanCSPAffineSupportRowProgram := listBitEncoding B_booleanCSPAffineSupportRowProgram
abbrev R_booleanCSPAffineSupportRowProgram := prodBitEncoding LB_booleanCSPAffineSupportRowProgram B_booleanCSPAffineSupportRowProgram
abbrev LR_booleanCSPAffineSupportRowProgram := listBitEncoding R_booleanCSPAffineSupportRowProgram
abbrev C_booleanCSPAffineSupportRowProgram := RawConstraint.bitEncoding

/-- Fixed support rows selected by one numeric palette label. Invalid
labels select an empty row list; the exact semantic theorem is restricted
to checked codes. -/
noncomputable def fixedAffineSupportRowsLookupProgram :
    Program ℕ (List BoolParityRow) N_booleanCSPAffineSupportRowProgram LR_booleanCSPAffineSupportRowProgram :=
  (selectFramedListGetD LR_booleanCSPAffineSupportRowProgram []).comp
    ((Program.identity N_booleanCSPAffineSupportRowProgram).fanout
      (constant N_booleanCSPAffineSupportRowProgram (listBitEncoding LR_booleanCSPAffineSupportRowProgram)
        (tables.supportRowTable P language)))

/-- The support rows lookup program reads the support row table at a label. -/
@[simp] theorem fixedAffineSupportRowsLookupProgram_run
    (label : ℕ) :
    (fixedAffineSupportRowsLookupProgram P language tables).run label =
      (tables.supportRowTable P language).getD label [] := rfl

/-- The support rows lookup program returns the support rows of each signature label. -/
theorem fixedAffineSupportRowsLookupProgram_valid
    (label : Fin language.signatureCount) :
    (fixedAffineSupportRowsLookupProgram P language tables).run
        label.val = tables.supportRows label := by
  simp [FixedLanguageAffineSupportPhaseTables.supportRowTable]

/-- Coefficient of one declared variable in the pulled-back local
parity equation. The physical scope is scanned once. -/
noncomputable def fixedAffineSupportProjectedCoefficientProgram :
    Program ((List ℕ × List Bool) × ℕ) Bool
      (prodBitEncoding (prodBitEncoding LN_booleanCSPAffineSupportRowProgram LB_booleanCSPAffineSupportRowProgram) N_booleanCSPAffineSupportRowProgram) B_booleanCSPAffineSupportRowProgram := by
  let data := projectFirst (prodBitEncoding LN_booleanCSPAffineSupportRowProgram LB_booleanCSPAffineSupportRowProgram) N_booleanCSPAffineSupportRowProgram
  let scope := (projectFirst LN_booleanCSPAffineSupportRowProgram LB_booleanCSPAffineSupportRowProgram).comp data
  let coeff := (projectSecond LN_booleanCSPAffineSupportRowProgram LB_booleanCSPAffineSupportRowProgram).comp data
  let vertex := projectSecond (prodBitEncoding LN_booleanCSPAffineSupportRowProgram LB_booleanCSPAffineSupportRowProgram) N_booleanCSPAffineSupportRowProgram
  let matchRows := (retainedWordRow equal).comp
    (vertex.fanout scope)
  exact boolDotProgram.comp (coeff.fanout matchRows)

/-- The projected coefficient program computes the coefficient of a vertex in a scoped row. -/
@[simp] theorem fixedAffineSupportProjectedCoefficientProgram_run
    (scope : List ℕ) (coeff : List Bool) (vertex : ℕ) :
    fixedAffineSupportProjectedCoefficientProgram.run
      ((scope, coeff), vertex) =
      boolDot coeff
        (scope.map fun source => decide (vertex = source)) := rfl

/-- One local support equation becomes a full-width Boolean parity
row, in declared source-variable order. -/
noncomputable def fixedAffineSupportProjectedRowProgram :
    Program ((List ℕ × List ℕ) × BoolParityRow) BoolParityRow
      (prodBitEncoding (prodBitEncoding LN_booleanCSPAffineSupportRowProgram LN_booleanCSPAffineSupportRowProgram) R_booleanCSPAffineSupportRowProgram) R_booleanCSPAffineSupportRowProgram := by
  let data := projectFirst (prodBitEncoding LN_booleanCSPAffineSupportRowProgram LN_booleanCSPAffineSupportRowProgram) R_booleanCSPAffineSupportRowProgram
  let scope := (projectFirst LN_booleanCSPAffineSupportRowProgram LN_booleanCSPAffineSupportRowProgram).comp data
  let variableRange := (projectSecond LN_booleanCSPAffineSupportRowProgram LN_booleanCSPAffineSupportRowProgram).comp data
  let row := projectSecond (prodBitEncoding LN_booleanCSPAffineSupportRowProgram LN_booleanCSPAffineSupportRowProgram) R_booleanCSPAffineSupportRowProgram
  let coeff := (projectFirst LB_booleanCSPAffineSupportRowProgram B_booleanCSPAffineSupportRowProgram).comp row
  let rhs := (projectSecond LB_booleanCSPAffineSupportRowProgram B_booleanCSPAffineSupportRowProgram).comp row
  let projected := (retainedWordRow
    fixedAffineSupportProjectedCoefficientProgram).comp
      ((scope.fanout coeff).fanout variableRange)
  exact projected.fanout rhs

/-- The projected row program rewrites a support row of a constraint in the global variables. -/
@[simp] theorem fixedAffineSupportProjectedRowProgram_run
    (scope variableRange : List ℕ) (row : BoolParityRow) :
    fixedAffineSupportProjectedRowProgram.run
      ((scope, variableRange), row) =
      (variableRange.map fun vertex =>
        boolDot row.1
          (scope.map fun source => decide (vertex = source)),
        row.2) := rfl

/-- Print every pulled-back support equation for one physically
labelled constraint. -/
noncomputable def fixedAffineSupportConstraintRowsProgram :
    Program (ℕ × RawConstraint) (List BoolParityRow)
      (prodBitEncoding U_booleanCSPAffineSupportRowProgram C_booleanCSPAffineSupportRowProgram) LR_booleanCSPAffineSupportRowProgram := by
  let width := projectFirst U_booleanCSPAffineSupportRowProgram C_booleanCSPAffineSupportRowProgram
  let item := projectSecond U_booleanCSPAffineSupportRowProgram C_booleanCSPAffineSupportRowProgram
  let scope := RawConstraint.scopeProgram.comp item
  let label := RawConstraint.labelProgram.comp item
  let variableRange := unaryRange.comp width
  let localRows :=
    (fixedAffineSupportRowsLookupProgram P language tables).comp label
  exact (retainedWordRow
    fixedAffineSupportProjectedRowProgram).comp
      ((scope.fanout variableRange).fanout localRows)

/-- The constraint rows program lifts the support rows of a constraint label to global rows of the
    given width. -/
@[simp] theorem fixedAffineSupportConstraintRowsProgram_run
    (width : ℕ) (item : RawConstraint) :
    (fixedAffineSupportConstraintRowsProgram P language tables).run
        (width, item) =
      ((tables.supportRowTable P language).getD item.label []).map
        fun row =>
          ((List.range width).map fun vertex =>
            boolDot row.1
              (item.scope.map fun source => decide (vertex = source)),
            row.2) := by
  simp [fixedAffineSupportConstraintRowsProgram,
    fixedAffineSupportProjectedRowProgram_run]

/-- Print the complete global Boolean parity system directly from a
physical numeric CSP instance, using only fixed palette constants. -/
noncomputable def fixedAffineSupportAllRowsProgram :
    Program RawInstance (List BoolParityRow)
      RawInstance.complexityBitEncoding LR_booleanCSPAffineSupportRowProgram :=
  (flattenFramedList R_booleanCSPAffineSupportRowProgram).comp
    ((retainedWordRow
      (fixedAffineSupportConstraintRowsProgram P language tables)).comp
        (RawInstance.variableCountUnaryProgram.fanout
          RawInstance.constraintsFrameProgram))

/-- The support rows of an instance are the projected support rows of its constraints,
    concatenated. -/
@[simp] theorem fixedAffineSupportAllRowsProgram_run
    (code : RawInstance) :
    (fixedAffineSupportAllRowsProgram P language tables).run code =
      code.constraints.flatMap fun item =>
        ((tables.supportRowTable P language).getD item.label []).map
          fun row =>
            ((List.range code.variableCount).map fun vertex =>
              boolDot row.1
                (item.scope.map fun source =>
                  decide (vertex = source)),
              row.2) := by
  simp [fixedAffineSupportAllRowsProgram, List.flatMap_def]

/-- Every printed equation has exactly one coefficient for each
declared source variable, on checked and unchecked source words. -/
theorem fixedAffineSupportAllRowsProgram_width
    (code : RawInstance) (row : BoolParityRow)
    (hrow : row ∈
      (fixedAffineSupportAllRowsProgram P language tables).run code) :
    row.1.length = code.variableCount := by
  rw [fixedAffineSupportAllRowsProgram_run] at hrow
  obtain ⟨item, _, hitem⟩ := List.mem_flatMap.mp hrow
  obtain ⟨localRow, _, rfl⟩ := List.mem_map.mp hitem
  simp

end SymPlGH.Bridge
