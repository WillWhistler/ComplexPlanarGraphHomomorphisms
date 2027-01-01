module

public import SymPlGH.Bridge.BooleanCSP.BooleanCSPProductTypeEdgeSatisfaction
public import SymPlGH.Algorithm.Pfaffian.NumericIncidenceParityRowsMachine
public import SymPlGH.Complexity.Structured.UnaryRange

/-!
# Source-paid Boolean equations for product-type parity edges

The physical edge printer gives `(left variable, right variable,
unequal)`. Each edge becomes one Boolean linear equation: the two
endpoint columns have coefficient one modulo two, and the target is
the disequality bit. A self-edge has zero coefficient row, retaining
the possibility of an inconsistent self-disequality.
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

abbrev N_booleanCSPProductTypeParityRowsProgram := natBitEncoding
abbrev B_booleanCSPProductTypeParityRowsProgram := boolBitEncoding
abbrev BooleanCSPProductTypeParityRowsProgram.LB := listBitEncoding B_booleanCSPProductTypeParityRowsProgram
open BooleanCSPProductTypeParityRowsProgram
abbrev BooleanCSPProductTypeParityRowsProgram.EdgeBits := prodBitEncoding N_booleanCSPProductTypeParityRowsProgram (prodBitEncoding N_booleanCSPProductTypeParityRowsProgram B_booleanCSPProductTypeParityRowsProgram)
private abbrev EdgeListBits := listBitEncoding EdgeBits
abbrev ColumnsBits := listBitEncoding N_booleanCSPProductTypeParityRowsProgram
abbrev BooleanCSPProductTypeParityRowsProgram.RowBits := prodBitEncoding LB B_booleanCSPProductTypeParityRowsProgram
abbrev BooleanCSPProductTypeParityRowsProgram.RowsBits := listBitEncoding RowBits

noncomputable def productTypeBoolXorProgram :
    Program (Bool × Bool) Bool (prodBitEncoding B_booleanCSPProductTypeParityRowsProgram B_booleanCSPProductTypeParityRowsProgram) B_booleanCSPProductTypeParityRowsProgram :=
  ofFiniteDomain _ _ (fun bits => bits.1 ^^ bits.2)

/-- The coefficient of one source variable in an endpoint parity
equation. Equal endpoints cancel modulo two. -/
noncomputable def productTypeParityCoefficientProgram :
    Program ((ℕ × ℕ) × ℕ) Bool
      (prodBitEncoding (prodBitEncoding N_booleanCSPProductTypeParityRowsProgram N_booleanCSPProductTypeParityRowsProgram) N_booleanCSPProductTypeParityRowsProgram) B_booleanCSPProductTypeParityRowsProgram := by
  let source := prodBitEncoding (prodBitEncoding N_booleanCSPProductTypeParityRowsProgram N_booleanCSPProductTypeParityRowsProgram) N_booleanCSPProductTypeParityRowsProgram
  let endpoints := projectFirst (prodBitEncoding N_booleanCSPProductTypeParityRowsProgram N_booleanCSPProductTypeParityRowsProgram) N_booleanCSPProductTypeParityRowsProgram
  let column := projectSecond (prodBitEncoding N_booleanCSPProductTypeParityRowsProgram N_booleanCSPProductTypeParityRowsProgram) N_booleanCSPProductTypeParityRowsProgram
  let left := (projectFirst N_booleanCSPProductTypeParityRowsProgram N_booleanCSPProductTypeParityRowsProgram).comp endpoints
  let right := (projectSecond N_booleanCSPProductTypeParityRowsProgram N_booleanCSPProductTypeParityRowsProgram).comp endpoints
  exact productTypeBoolXorProgram.comp
    ((equal.comp (column.fanout left)).fanout
      (equal.comp (column.fanout right)))

/-- The parity coefficient of a column is one exactly at one of the two endpoints. -/
@[simp] theorem productTypeParityCoefficientProgram_run
    (left right column : ℕ) :
    productTypeParityCoefficientProgram.run
      ((left, right), column) =
        (decide (column = left) ^^ decide (column = right)) := by
  simp [productTypeParityCoefficientProgram,
    productTypeBoolXorProgram]

/-- Print one complete Boolean equation row over a physically
supplied variable-column list. -/
noncomputable def productTypeParityRowProgram :
    Program (List ℕ × (ℕ × (ℕ × Bool))) BoolParityRow
      (prodBitEncoding ColumnsBits EdgeBits) RowBits := by
  let source := prodBitEncoding ColumnsBits EdgeBits
  let columns := projectFirst ColumnsBits EdgeBits
  let edge := projectSecond ColumnsBits EdgeBits
  let left := (projectFirst N_booleanCSPProductTypeParityRowsProgram (prodBitEncoding N_booleanCSPProductTypeParityRowsProgram B_booleanCSPProductTypeParityRowsProgram)).comp edge
  let tail := (projectSecond N_booleanCSPProductTypeParityRowsProgram (prodBitEncoding N_booleanCSPProductTypeParityRowsProgram B_booleanCSPProductTypeParityRowsProgram)).comp edge
  let right := (projectFirst N_booleanCSPProductTypeParityRowsProgram B_booleanCSPProductTypeParityRowsProgram).comp tail
  let target := (projectSecond N_booleanCSPProductTypeParityRowsProgram B_booleanCSPProductTypeParityRowsProgram).comp tail
  let endpoints := left.fanout right
  let coeffs := (retainedWordRow productTypeParityCoefficientProgram).comp
    (endpoints.fanout columns)
  exact coeffs.fanout target

/-- The parity row program writes the parity row for an equality or disequality. -/
@[simp] theorem productTypeParityRowProgram_run
    (columns : List ℕ) (left right : ℕ) (unequal : Bool) :
    productTypeParityRowProgram.run
      (columns, (left, (right, unequal))) =
        (columns.map fun column =>
          (decide (column = left) ^^ decide (column = right)),
         unequal) := by
  simp [productTypeParityRowProgram,
    productTypeParityCoefficientProgram_run]

/-- Every physical parity edge becomes a width-`variableCount`
Boolean row in source edge order. -/
noncomputable def fixedProductTypeParityRowsProgram :
    Program RawInstance (List BoolParityRow)
      RawInstance.complexityBitEncoding RowsBits :=
  (retainedWordRow productTypeParityRowProgram).comp
    ((unaryRange.comp RawInstance.variableCountUnaryProgram).fanout
      (fixedProductTypeAllEdgesProgram P language data))

/-- The parity rows program lists the parity rows of an instance. -/
@[simp] theorem fixedProductTypeParityRowsProgram_run
    (code : RawInstance) :
    (fixedProductTypeParityRowsProgram P language data).run code =
      ((fixedProductTypeAllEdgesProgram P language data).run code).map
        fun edge =>
          ((List.range code.variableCount).map fun column =>
            (decide (column = edge.1) ^^
              decide (column = edge.2.1)), edge.2.2) := by
  simp [fixedProductTypeParityRowsProgram,
    productTypeParityRowProgram_run]

/-- Every parity row printed for a product-type CSP has one coefficient per variable. -/
theorem fixedProductTypeParityRowsProgram_width
    (code : RawInstance)
    (row : BoolParityRow)
    (hrow : row ∈ (fixedProductTypeParityRowsProgram
      P language data).run code) :
    row.1.length = code.variableCount := by
  rw [fixedProductTypeParityRowsProgram_run] at hrow
  obtain ⟨edge, _, rfl⟩ := List.mem_map.mp hrow
  simp

end SymPlGH.Bridge
