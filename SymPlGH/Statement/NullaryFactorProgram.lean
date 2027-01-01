module

public import SymPlGH.Statement.NullaryFactor
public import SymPlGH.Statement.DisjointUnionMachine
public import SymPlGH.Statement.FieldListProductProgram
public import SymPlGH.Complexity.Structured.FramedListLength
public import SymPlGH.Complexity.Structured.FramedListMap
public import SymPlGH.Complexity.Structured.FramedListSelect
public import SymPlGH.Complexity.Structured.Natural
public import SymPlGH.Complexity.Structured.Conditional
public import SymPlGH.Complexity.Structured.Constant
public import SymPlGH.Complexity.Structured.ProductRouting
public import SymPlGH.Complexity.EncodingTransport

/-!
# Source-paid nullary scalar of a raw bipartite code

The machine reads every physical row, tests whether its port list is empty,
looks up the fixed nullary coefficient of its palette label, and multiplies
the resulting factors in the presented field. Non-nullary rows contribute
one; an out-of-range nullary label contributes zero, as in the statement.
-/

@[expose] public section

namespace SymPlGH.Statement

open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

variable {d : ℕ} (P : Presentation d)

/-- Fixed coefficient table, with a zero entry for each positive-arity
signature. -/
def nullaryCoefficients (side : List (Signature P.K d)) : List P.K :=
  side.map fun signature =>
    if h : signature.arity = 0 then
      signature.table (fun port => Fin.elim0 (Fin.cast h port))
    else 0

/-- The stored nullary coefficient is the nullary row value. -/
theorem nullaryCoefficients_getD
    (side : List (Signature P.K d)) (label : ℕ) :
    (nullaryCoefficients P side)[label]?.getD 0 =
      nullaryRowValue side (⟨label, []⟩ : Row 0) := by
  by_cases h : label < side.length
  · simp [nullaryCoefficients, nullaryRowValue, h]
  · simp [nullaryCoefficients, nullaryRowValue, h]

/-- A single row's scalar contribution; its port list is physically
inspected before the fixed label table is read. -/
def numericNullaryRowFactor
    (side : List (Signature P.K d)) (row : NumericRow) : P.K :=
  if row.2.isEmpty then
    (nullaryCoefficients P side)[row.1]?.getD 0
  else 1

/-- A row contributes its nullary value when it has no ports and one otherwise. -/
theorem numericNullaryRowFactor_toNumeric
    {e : ℕ} (side : List (Signature P.K d)) (row : Row e) :
    numericNullaryRowFactor P side row.toNumeric =
      if row.ports = [] then nullaryRowValue side row else 1 := by
  rcases row with ⟨label, ports⟩
  simp [numericNullaryRowFactor, Row.toNumeric,
    nullaryCoefficients_getD, nullaryRowValue,
    List.isEmpty_iff]

/-- The product of row factors is the product over nullary rows. -/
theorem nullaryRows_prod_eq_rowFactors
    {e : ℕ} (side : List (Signature P.K d))
    (rows : List (Row e)) :
    (rows.map fun row =>
      if row.ports = [] then nullaryRowValue side row else 1).prod =
      ((nullaryRows rows).map (nullaryRowValue side)).prod := by
  induction rows with
  | nil => simp [nullaryRows]
  | cons row rows ih =>
      by_cases h : row.ports = []
      · simp [nullaryRows, h, ih]
      · simp [nullaryRows, h, ih]

/-- The fixed nullary coefficient lookup, including the zero default for
an out-of-range label. -/
noncomputable def nullaryCoefficientProgram
    (side : List (Signature P.K d)) :
    Program ℕ P.K natBitEncoding P.bitEncoding :=
  (selectFramedListGetD P.bitEncoding 0).comp
    ((Program.identity natBitEncoding).fanout
      (constant natBitEncoding
        (listBitEncoding P.bitEncoding)
        (nullaryCoefficients P side)))

/-- Running `nullaryCoefficientProgram` on `label` returns `(nullaryCoefficients P
    side)[label]?.getD 0`. -/
@[simp] theorem nullaryCoefficientProgram_run
    (side : List (Signature P.K d)) (label : ℕ) :
    (nullaryCoefficientProgram P side).run label =
      (nullaryCoefficients P side)[label]?.getD 0 := rfl

/-- Source-paid scanner for one numeric vertex row. -/
noncomputable def numericNullaryRowFactorProgram
    (side : List (Signature P.K d)) :
    Program NumericRow P.K numericRowBitEncoding P.bitEncoding := by
  let label := projectFirst natBitEncoding
    (listBitEncoding natBitEncoding)
  let ports := projectSecond natBitEncoding
    (listBitEncoding natBitEncoding)
  let count := (lengthFramedList natBitEncoding).comp ports
  let isEmpty := equal.comp
    (count.fanout
      (constant numericRowBitEncoding natBitEncoding 0))
  let coefficient := (nullaryCoefficientProgram P side).comp label
  let one := constant numericRowBitEncoding P.bitEncoding 1
  exact (selectByBool P.bitEncoding).comp
    (isEmpty.fanout (coefficient.fanout one))

/-- Running `numericNullaryRowFactorProgram` on `row` returns `numericNullaryRowFactor P side row`. -/
@[simp] theorem numericNullaryRowFactorProgram_run
    (side : List (Signature P.K d)) (row : NumericRow) :
    (numericNullaryRowFactorProgram P side).run row =
      numericNullaryRowFactor P side row := by
  rcases row with ⟨label, ports⟩
  simp [numericNullaryRowFactorProgram, numericNullaryRowFactor,
    nullaryCoefficientProgram, List.isEmpty_iff]

/-- The two physical row lists are scanned independently and their field
products are multiplied once. -/
noncomputable def numericCodeNullaryFactorProgram :
    Program NumericCode P.K numericCodeBitEncoding P.bitEncoding := by
  let sideProduct (shore : Bool) :
      Program NumericCode P.K numericCodeBitEncoding P.bitEncoding :=
    P.fieldListProduct.comp
      ((mapFramedList
        (numericNullaryRowFactorProgram P
          (if shore then P.palette.right else P.palette.left))).comp
        (numericSideProgram shore))
  exact P.multiplicationProgram.comp
    ((sideProduct false).fanout (sideProduct true))

/-- The nullary factor program multiplies the row factors of both sides. -/
@[simp] theorem numericCodeNullaryFactorProgram_run
    (code : NumericCode) :
    (numericCodeNullaryFactorProgram P).run code =
      ((code.2.1.map (numericNullaryRowFactor P P.palette.left)).prod *
        (code.2.2.map (numericNullaryRowFactor P P.palette.right)).prod) := by
  have hleft :
      code.2.1.map (numericNullaryRowFactorProgram P P.palette.left).run =
      code.2.1.map (numericNullaryRowFactor P P.palette.left) := by
    apply List.map_congr_left
    intro row _
    exact numericNullaryRowFactorProgram_run P P.palette.left row
  have hright :
      code.2.2.map (numericNullaryRowFactorProgram P P.palette.right).run =
      code.2.2.map (numericNullaryRowFactor P P.palette.right) := by
    apply List.map_congr_left
    intro row _
    exact numericNullaryRowFactorProgram_run P P.palette.right row
  simp [numericCodeNullaryFactorProgram, numericSideProgram, hleft, hright]

/-- The nullary factor program computes the nullary factor of the code. -/
theorem numericCodeNullaryFactorProgram_run_toNumeric
    (code : RawCode) :
    (numericCodeNullaryFactorProgram P).run code.toNumeric =
      code.nullaryFactor P.palette := by
  rw [numericCodeNullaryFactorProgram_run]
  simp only [RawCode.toNumeric, List.map_map, Function.comp_def]
  have hleft :
      (code.left.map fun row =>
        numericNullaryRowFactor P P.palette.left row.toNumeric) =
      (code.left.map fun row =>
        if row.ports = [] then nullaryRowValue P.palette.left row
        else 1) := by
    apply List.map_congr_left
    intro row _
    exact numericNullaryRowFactor_toNumeric P P.palette.left row
  have hright :
      (code.right.map fun row =>
        numericNullaryRowFactor P P.palette.right row.toNumeric) =
      (code.right.map fun row =>
        if row.ports = [] then nullaryRowValue P.palette.right row
        else 1) := by
    apply List.map_congr_left
    intro row _
    exact numericNullaryRowFactor_toNumeric P P.palette.right row
  rw [hleft, hright]
  exact congrArg₂ (· * ·)
    (nullaryRows_prod_eq_rowFactors P P.palette.left code.left)
    (nullaryRows_prod_eq_rowFactors P P.palette.right code.right)

/-- Exact polynomial-time nullary-factor computation from the public raw
code's binary representation. Erasing bounded edge proofs changes no bits. -/
noncomputable def rawCodeNullaryFactorProgram :
    Program RawCode P.K rawCodeBitEncoding P.bitEncoding := by
  let numeric := numericCodeNullaryFactorProgram P
  have houtput (code : RawCode) :
      P.bitEncoding.encode (numeric.run code.toNumeric) =
        P.bitEncoding.encode (code.nullaryFactor P.palette) := by
    rw [numericCodeNullaryFactorProgram_run_toNumeric]
  exact {
    run := fun code => code.nullaryFactor P.palette
    outputSize := PolynomialOutputSize.transport_encoding
      RawCode.toNumeric (fun code => code.nullaryFactor P.palette)
      rawCode_toNumeric_encode houtput numeric.outputSize
    polytime := PolytimeComputable.transport_encoding
      RawCode.toNumeric (fun code => code.nullaryFactor P.palette)
      rawCode_toNumeric_encode houtput numeric.polytime }

/-- The program computes the nullary factor of a raw code. -/
@[simp] theorem rawCodeNullaryFactorProgram_run
    (code : RawCode) :
    (rawCodeNullaryFactorProgram P).run code =
      code.nullaryFactor P.palette := rfl

end SymPlGH.Statement
