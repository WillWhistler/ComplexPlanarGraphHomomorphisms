module

public import SymPlGH.Problem.CSPWholeFreeVariableScalar
public import SymPlGH.Complexity.Structured.FramedListAttachRetained
public import SymPlGH.Complexity.Structured.FramedListFilter
public import SymPlGH.Complexity.Structured.UnaryRange
public import SymPlGH.Complexity.Structured.UnaryBoundedConversion
public import SymPlGH.Bridge.BooleanCSPFixed.BooleanCSPFixedCopyPrinted
public import SymPlGH.Bridge.Boolean.BooleanFiniteCopyPrintedSpiderFold
/-!
# Copy-row occurrence counts from the complete numeric CSP source

The dimension-witnessed CSP word supplies both its variable markers
and every literal scope entry. The program duplicates the physical
scope row across those markers, filters each copy by its variable
index, and counts the surviving frames in unary. Repeated variable
names at different constraint ports are counted separately.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Problem.CSP
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

abbrev N_booleanCSPFixedCopyNumericDegreeProgram := natBitEncoding
abbrev U_booleanCSPFixedCopyNumericDegreeProgram := unaryNatBitEncoding
abbrev BooleanCSPFixedCopyNumericDegreeProgram.NL := listBitEncoding N_booleanCSPFixedCopyNumericDegreeProgram
open BooleanCSPFixedCopyNumericDegreeProgram
abbrev BooleanCSPFixedCopyNumericDegreeProgram.UNL := listBitEncoding U_booleanCSPFixedCopyNumericDegreeProgram
abbrev BooleanCSPFixedCopyNumericDegreeProgram.Pair := prodBitEncoding N_booleanCSPFixedCopyNumericDegreeProgram N_booleanCSPFixedCopyNumericDegreeProgram

/-- Count occurrences of one binary variable index in the physically
supplied ordered scope row. The result is encoded in unary. -/
noncomputable def numericOccurrenceDegreeProgram :
    Program (ℕ × List ℕ) ℕ
      (prodBitEncoding N_booleanCSPFixedCopyNumericDegreeProgram NL) U_booleanCSPFixedCopyNumericDegreeProgram :=
  (framedListLengthUnary Pair).comp
    ((filterFramedList equal).comp
      ((attachRetainedToFramedList N_booleanCSPFixedCopyNumericDegreeProgram N_booleanCSPFixedCopyNumericDegreeProgram).comp
        (swapProduct N_booleanCSPFixedCopyNumericDegreeProgram NL)))

/-- The occurrence degree program counts the occurrences of an index. -/
@[simp] theorem numericOccurrenceDegreeProgram_run
    (index : ℕ) (entries : List ℕ) :
    numericOccurrenceDegreeProgram.run (index, entries) =
      (entries.filter fun entry => entry = index).length := by
  simp only [numericOccurrenceDegreeProgram, Program.comp_run,
    framedListLengthUnary_run, filterFramedList_run,
    attachRetainedToFramedList_run, swapProduct_run]
  induction entries with
  | nil => rfl
  | cons entry rest ih =>
      simp only [List.map_cons, List.filter_cons, equal_run]
      by_cases h : entry = index <;> simp [h, ih]

/-- Physically enumerate every variable index and pair it with the
complete occurrence row read from the numeric CSP source. -/
noncomputable def rawInstanceVariableScopeRowsProgram :
    Program RawInstance (List (ℕ × List ℕ))
      RawInstance.complexityBitEncoding
      (listBitEncoding (prodBitEncoding N_booleanCSPFixedCopyNumericDegreeProgram NL)) :=
  (attachRetainedToFramedList N_booleanCSPFixedCopyNumericDegreeProgram NL).comp
    (((unaryRange.comp RawInstance.variableCountUnaryProgram).fanout
      RawInstance.scopeOccurrenceRowProgram))

/-- The scope rows program pairs each variable index with the full scope occurrence row of the
    instance. -/
@[simp] theorem rawInstanceVariableScopeRowsProgram_run
    (code : RawInstance) :
    rawInstanceVariableScopeRowsProgram.run code =
      (List.range code.variableCount).map fun index =>
        (index, code.scopeOccurrenceRow) := by
  simp [rawInstanceVariableScopeRowsProgram]

/-- Source-paid unary copy degrees in original variable-index order,
including zero for each isolated variable. -/
noncomputable def rawInstanceCopyDegreesProgram :
    Program RawInstance (List ℕ)
      RawInstance.complexityBitEncoding UNL :=
  (mapFramedList numericOccurrenceDegreeProgram).comp
    rawInstanceVariableScopeRowsProgram

/-- The copy degrees program lists the degree of each variable. -/
@[simp] theorem rawInstanceCopyDegreesProgram_run
    (code : RawInstance) :
    rawInstanceCopyDegreesProgram.run code =
      (List.range code.variableCount).map fun index =>
        (code.scopeOccurrenceRow.filter
          fun entry => entry = index).length := by
  simp only [rawInstanceCopyDegreesProgram, Program.comp_run,
    mapFramedList_run,
    rawInstanceVariableScopeRowsProgram_run, List.map_map,
    Function.comp_def, numericOccurrenceDegreeProgram_run]

open SymPlGH.Statement

variable {K : Type} [Field K]
    (palette : Palette K 2)
    (resource : BooleanFiniteCopyResource palette)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature K 2 arity))

/-- Compile one actual fixed-palette copy-spider word per source
variable, using only the complete numeric CSP source bytes. -/
noncomputable def rawInstanceCopySpidersProgram :
    Program RawInstance (List (PositiveAnyWidthGadget K 2))
      RawInstance.complexityBitEncoding
      (listBitEncoding
        (positiveAnyWidthGadgetBitEncoding signatureEncoding)) :=
  (mapFramedList
    (unaryPrintedSpiderProgram palette resource
      signatureEncoding)).comp rawInstanceCopyDegreesProgram

/-- The copy spiders program lists the copy spider of each variable. -/
@[simp] theorem rawInstanceCopySpidersProgram_run
    (code : RawInstance) :
    (rawInstanceCopySpidersProgram palette resource
      signatureEncoding).run code =
      (List.range code.variableCount).map fun index =>
        printedSpiderState palette resource
          ((code.scopeOccurrenceRow.filter
            fun entry => entry = index).length) := by
  simp only [rawInstanceCopySpidersProgram, Program.comp_run,
    mapFramedList_run, rawInstanceCopyDegreesProgram_run,
    List.map_map, Function.comp_def,
    unaryPrintedSpiderProgram_run]

end SymPlGH.Bridge
