module

public import SymPlGH.Bridge.BooleanCSP.BooleanCSPProductTypeRawValue
public import SymPlGH.Problem.CSPWholeFreeVariableScalar
public import SymPlGH.Problem.CSPMalTsevPaletteAdapterProgram
public import SymPlGH.Complexity.Structured.FramedListSelect
public import SymPlGH.Complexity.Structured.RetainedWordRow
public import SymPlGH.Complexity.Structured.FramedListMap
public import SymPlGH.Complexity.Structured.FramedListFlatten
public import SymPlGH.Complexity.Structured.ProductRouting

/-!
# Physical parity-edge printer for product-type CSPs

Each fixed language label has a constant finite list of ordered local
port-pair parity factors. This standard-TM2 program selects that list
from the physical label and substitutes the variable IDs stored in the
physical constraint scope. It does not infer an embedding or a
parity-component frame.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Problem.CSP
open SymPlGH.Complexity.Structured

variable (P : Presentation 2) (language : WeightedLanguage P.K 2)
    (data : FixedLanguageProductTypeData P language)

abbrev N_booleanCSPProductTypeEdgePrinter := natBitEncoding
abbrev B_booleanCSPProductTypeEdgePrinter := boolBitEncoding
abbrev BooleanCSPProductTypeEdgePrinter.EdgeBits := prodBitEncoding N_booleanCSPProductTypeEdgePrinter (prodBitEncoding N_booleanCSPProductTypeEdgePrinter B_booleanCSPProductTypeEdgePrinter)
open BooleanCSPProductTypeEdgePrinter
abbrev BooleanCSPProductTypeEdgePrinter.EdgeListBits := listBitEncoding EdgeBits
abbrev BooleanCSPProductTypeEdgePrinter.EdgeRowsBits := listBitEncoding EdgeListBits
abbrev ScopeBits := listBitEncoding N_booleanCSPProductTypeEdgePrinter

/-- Numeric local port-pair rows, one constant list per fixed label.
The Boolean field is true for disequality. -/
noncomputable def FixedLanguageProductTypeData.numericRelationRows :
    List (List (ℕ × (ℕ × Bool))) :=
  List.ofFn fun label : Fin language.signatureCount =>
    (data.relations label).map fun relation =>
      (relation.left.val, (relation.right.val, relation.unequal))

/-- Select one fixed list of local parity relations from a numeric
constraint label. Malformed labels select an empty list. -/
noncomputable def fixedProductTypeRelationLookupProgram :
    Program ℕ (List (ℕ × (ℕ × Bool)))
      N_booleanCSPProductTypeEdgePrinter EdgeListBits :=
  (selectFramedListGetD EdgeListBits []).comp
    ((Program.identity N_booleanCSPProductTypeEdgePrinter).fanout
      (constant N_booleanCSPProductTypeEdgePrinter EdgeRowsBits
        (data.numericRelationRows P language)))

/-- The relation lookup program reads the relation rows of a label. -/
@[simp] theorem fixedProductTypeRelationLookupProgram_run
    (label : ℕ) :
    (fixedProductTypeRelationLookupProgram P language data).run label =
      (data.numericRelationRows P language).getD label [] := rfl

/-- A valid fixed label selects precisely its local parity-factor
port indices. -/
theorem fixedProductTypeRelationLookupProgram_valid
    (label : Fin language.signatureCount) :
    (fixedProductTypeRelationLookupProgram P language data).run label.val =
      (data.relations label).map fun relation =>
        (relation.left.val, (relation.right.val, relation.unequal)) := by
  simp [FixedLanguageProductTypeData.numericRelationRows]

/-- Substitute the two physical variable IDs at a selected pair of
port positions. Out-of-range indices use the total default zero. -/
noncomputable def fixedProductTypeEdgeFromScopeProgram :
    Program (List ℕ × (ℕ × (ℕ × Bool)))
      (ℕ × (ℕ × Bool))
      (prodBitEncoding ScopeBits EdgeBits) EdgeBits := by
  let source := prodBitEncoding ScopeBits EdgeBits
  let scope := projectFirst ScopeBits EdgeBits
  let relation := projectSecond ScopeBits EdgeBits
  let leftPort := (projectFirst N_booleanCSPProductTypeEdgePrinter (prodBitEncoding N_booleanCSPProductTypeEdgePrinter B_booleanCSPProductTypeEdgePrinter)).comp relation
  let tail := (projectSecond N_booleanCSPProductTypeEdgePrinter (prodBitEncoding N_booleanCSPProductTypeEdgePrinter B_booleanCSPProductTypeEdgePrinter)).comp relation
  let rightPort := (projectFirst N_booleanCSPProductTypeEdgePrinter B_booleanCSPProductTypeEdgePrinter).comp tail
  let unequal := (projectSecond N_booleanCSPProductTypeEdgePrinter B_booleanCSPProductTypeEdgePrinter).comp tail
  let leftVariable :=
    (selectFramedListGetD N_booleanCSPProductTypeEdgePrinter 0).comp (leftPort.fanout scope)
  let rightVariable :=
    (selectFramedListGetD N_booleanCSPProductTypeEdgePrinter 0).comp (rightPort.fanout scope)
  exact leftVariable.fanout (rightVariable.fanout unequal)

/-- The edge program turns a relation row into an edge between scope variables. -/
@[simp] theorem fixedProductTypeEdgeFromScopeProgram_run
    (scope : List ℕ) (left right : ℕ) (unequal : Bool) :
    (fixedProductTypeEdgeFromScopeProgram).run
      (scope, (left, (right, unequal))) =
        (scope.getD left 0, (scope.getD right 0, unequal)) := rfl

/-- Print every parity edge of one physically encoded constraint
occurrence. -/
noncomputable def fixedProductTypeConstraintEdgesProgram :
    Program RawConstraint (List (ℕ × (ℕ × Bool)))
      RawConstraint.bitEncoding EdgeListBits :=
  (retainedWordRow fixedProductTypeEdgeFromScopeProgram).comp
    (RawConstraint.scopeProgram.fanout
      ((fixedProductTypeRelationLookupProgram P language data).comp
        RawConstraint.labelProgram))

/-- The constraint edges program lists the edges of a product-type constraint. -/
@[simp] theorem fixedProductTypeConstraintEdgesProgram_run
    (item : RawConstraint) :
    (fixedProductTypeConstraintEdgesProgram P language data).run item =
      ((fixedProductTypeRelationLookupProgram P language data).run
        item.label).map fun relation =>
          (item.scope.getD relation.1 0,
            (item.scope.getD relation.2.1 0, relation.2.2)) := by
  simp [fixedProductTypeConstraintEdgesProgram]

/-- Print the complete ordered multilist of parity edges from a
physical numeric CSP. Duplicate edges are retained. -/
noncomputable def fixedProductTypeAllEdgesProgram :
    Program RawInstance (List (ℕ × (ℕ × Bool)))
      RawInstance.complexityBitEncoding EdgeListBits :=
  (flattenFramedList EdgeBits).comp
    ((mapFramedList
      (fixedProductTypeConstraintEdgesProgram P language data)).comp
        RawInstance.constraintsFrameProgram)

/-- The all-edges program lists the edges of all constraints. -/
@[simp] theorem fixedProductTypeAllEdgesProgram_run
    (code : RawInstance) :
    (fixedProductTypeAllEdgesProgram P language data).run code =
      code.constraints.flatMap fun item =>
        ((fixedProductTypeRelationLookupProgram P language data).run
          item.label).map fun relation =>
            (item.scope.getD relation.1 0,
              (item.scope.getD relation.2.1 0, relation.2.2)) := by
  change (code.constraints.map
    (fixedProductTypeConstraintEdgesProgram P language data).run).flatten = _
  simp only [List.flatMap_def]
  congr 1

end SymPlGH.Bridge
