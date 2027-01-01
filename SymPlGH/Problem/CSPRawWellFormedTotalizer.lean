module

public import SymPlGH.Problem.Nonplanar.NonplanarCSPPurificationStructured
public import SymPlGH.Problem.CSPMalTsevPaletteAdapterProgram
public import SymPlGH.Problem.Nonplanar.NonplanarCSPCandidateGrid
public import SymPlGH.Complexity.Structured.Natural
public import SymPlGH.Complexity.Structured.FramedListSelect
public import SymPlGH.Complexity.Structured.FramedListAllBool
public import SymPlGH.Complexity.Structured.RetainedWordRow
public import SymPlGH.Complexity.Structured.Conditional
public import SymPlGH.Complexity.Structured.ProofErasedSubtype

/-!
# Fixed-language well-formedness check for public CSP codes

The checker compares each stored label, arity and variable index
against the fixed language and the declared variable count. A
totalizer keeps a well-formed public code and sends malformed codes
to an empty checked instance.
-/

@[expose] public section

namespace SymPlGH.Problem

open SymPlGH
open SymPlGH.Statement
open SymPlGH.Complexity.Structured
open SymPlGH.Problem.CSP

abbrev N_cSPRawWellFormedTotalizer := natBitEncoding
abbrev B_cSPRawWellFormedTotalizer := boolBitEncoding
abbrev CSPRawWellFormedTotalizer.R := RawConstraint.bitEncoding
open CSPRawWellFormedTotalizer
private abbrev C := RawInstance.complexityBitEncoding

/-- Costed validation of one occurrence against a fixed language
and a variable bound supplied at run time. -/
noncomputable def rawCSPConstraintWellFormedProgram
    {d : ℕ} {K : Type*}
    (L : WeightedLanguage K d) :
    Program (ℕ × RawConstraint) Bool (prodBitEncoding N_cSPRawWellFormedTotalizer R) B_cSPRawWellFormedTotalizer := by
  let In := prodBitEncoding N_cSPRawWellFormedTotalizer R
  let family := L.toIndexedArityFamily
  let count : Program _ ℕ In N_cSPRawWellFormedTotalizer := projectFirst N_cSPRawWellFormedTotalizer R
  let item : Program _ RawConstraint In R := projectSecond N_cSPRawWellFormedTotalizer R
  let label : Program _ ℕ In N_cSPRawWellFormedTotalizer :=
    RawConstraint.labelProgram.comp item
  let scope : Program _ (List ℕ) In (listBitEncoding N_cSPRawWellFormedTotalizer) :=
    RawConstraint.scopeProgram.comp item
  let labelValid : Program _ Bool In B_cSPRawWellFormedTotalizer :=
    lessThan.comp
      (label.fanout (constant In N_cSPRawWellFormedTotalizer family.signatureCount))
  let arityTable : List ℕ :=
    List.ofFn fun index : Fin family.signatureCount =>
      family.arity index
  let expected : Program _ ℕ In N_cSPRawWellFormedTotalizer :=
    (selectFramedListGetD N_cSPRawWellFormedTotalizer 0).comp
      (label.fanout (constant In (listBitEncoding N_cSPRawWellFormedTotalizer)
        arityTable))
  let scopeLength : Program _ ℕ In N_cSPRawWellFormedTotalizer :=
    (lengthFramedList N_cSPRawWellFormedTotalizer).comp scope
  let arityValid : Program _ Bool In B_cSPRawWellFormedTotalizer :=
    equal.comp (scopeLength.fanout expected)
  let variableTests : Program _ (List Bool) In
      (listBitEncoding B_cSPRawWellFormedTotalizer) :=
    (retainedWordRow
      (lessThan.comp (swapProduct N_cSPRawWellFormedTotalizer N_cSPRawWellFormedTotalizer))).comp
      (count.fanout scope)
  let variablesValid : Program _ Bool In B_cSPRawWellFormedTotalizer :=
    allBoolFramedListProgram.comp variableTests
  exact andBoolProgram.comp
    ((andBoolProgram.comp (labelValid.fanout arityValid)).fanout
      variablesValid)

/-- The constraint check tests the label and the scope. -/
@[simp] theorem rawCSPConstraintWellFormedProgram_run
    {d : ℕ} {K : Type*}
    (L : WeightedLanguage K d)
    (count : ℕ) (item : RawConstraint) :
    (rawCSPConstraintWellFormedProgram L).run (count, item) =
      (decide (item.label < L.toIndexedArityFamily.signatureCount) &&
      decide (item.scope.length =
        (List.ofFn fun index : Fin
          L.toIndexedArityFamily.signatureCount =>
            L.toIndexedArityFamily.arity index)[item.label]?.getD 0) &&
      (item.scope.map fun value => decide (value < count)).foldl
        (fun accumulated tested => accumulated && tested) true) := by
  rfl

/-- A fixed checked fallback for malformed public CSP codes. -/
private def emptyCheckedRawCSP
    {d : ℕ} {K : Type*}
    (L : WeightedLanguage K d) : CheckedRawCSP L :=
  ⟨{ variableCount := 0, constraints := [] },
    ⟨by intro item h; cases h⟩⟩

end SymPlGH.Problem
