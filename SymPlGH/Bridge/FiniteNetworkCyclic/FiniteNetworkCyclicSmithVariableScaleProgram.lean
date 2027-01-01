module

public import SymPlGH.Bridge.FiniteNetworkCyclic.FiniteNetworkCyclicSmithSelectedScaleProgram
public import SymPlGH.Complexity.Structured.RetainedWordRow
public import SymPlGH.Complexity.Structured.IndexedRetainedWordRow
public import SymPlGH.Complexity.Structured.Conditional
public import SymPlGH.Complexity.Structured.Natural

/-!
# Source-paid scalar and row index for cyclic unit scaling

The modulus stays fixed, while the scalar and selected row index are
read from binary source fields. The system dimension remains unary.
The row frames drive all variable-length output.
-/

@[expose] public section

namespace SymPlGH.Bridge.FiniteNetworkCyclicSmith

open SymPlGH.Complexity SymPlGH.Complexity.Structured

abbrev FiniteNetworkCyclicSmithVariableScaleProgram.N := natBitEncoding
open FiniteNetworkCyclicSmithVariableScaleProgram
abbrev FiniteNetworkCyclicSmithVariableScaleProgram.Term := prodBitEncoding N N
abbrev FiniteNetworkCyclicSmithVariableScaleProgram.Terms := listBitEncoding Term
abbrev FiniteNetworkCyclicSmithVariableScaleProgram.Row := prodBitEncoding Terms N
abbrev FiniteNetworkCyclicSmithVariableScaleProgram.Rows := listBitEncoding Row
abbrev ScalarTerm := prodBitEncoding N Term
abbrev FiniteNetworkCyclicSmithVariableScaleProgram.ScalarRow := prodBitEncoding N Row
abbrev FiniteNetworkCyclicSmithVariableScaleProgram.Control := prodBitEncoding N N
abbrev FiniteNetworkCyclicSmithVariableScaleProgram.Cell := prodBitEncoding Control (prodBitEncoding N Row)
noncomputable abbrev FiniteNetworkCyclicSmithVariableScaleProgram.Input :=
  prodBitEncoding Control sizedSystemEncoding

/-- Remainder of a source multiplication by the fixed modulus. -/
noncomputable def cyclicVariableProductResidueProgram
    (modulus : ℕ) :
    Program (ℕ × ℕ) ℕ (prodBitEncoding N N) N := by
  let product : Program _ ℕ (prodBitEncoding N N) N :=
    multiplication
  exact (projectSecond N N).comp
    (naturalDivMod.comp
      (product.fanout
        (constant (prodBitEncoding N N) N modulus)))

/-- The product residue program multiplies modulo the modulus. -/
@[simp] theorem cyclicVariableProductResidueProgram_run
    (modulus scalar value : ℕ) :
    (cyclicVariableProductResidueProgram modulus).run
        (scalar, value) = scalar * value % modulus := by
  simp [cyclicVariableProductResidueProgram]

/-- Scale a sparse term using the source scalar. -/
noncomputable def cyclicVariableScaleTermProgram
    (modulus : ℕ) :
    Program (ℕ × (ℕ × ℕ)) (ℕ × ℕ)
      ScalarTerm Term := by
  let scalar : Program _ ℕ ScalarTerm N :=
    projectFirst N Term
  let term : Program _ (ℕ × ℕ) ScalarTerm Term :=
    projectSecond N Term
  let index : Program _ ℕ ScalarTerm N :=
    (projectFirst N N).comp term
  let coefficient : Program _ ℕ ScalarTerm N :=
    (projectSecond N N).comp term
  exact index.fanout
    ((cyclicVariableProductResidueProgram modulus).comp
      (scalar.fanout coefficient))

/-- The variable term scaling program scales the coefficient of a term. -/
@[simp] theorem cyclicVariableScaleTermProgram_run
    (modulus scalar : ℕ) (term : ℕ × ℕ) :
    (cyclicVariableScaleTermProgram modulus).run
        (scalar, term) =
      (term.1, scalar * term.2 % modulus) := by
  simp [cyclicVariableScaleTermProgram]

/-- Scale a framed numeric row using the source scalar. -/
noncomputable def cyclicVariableScaleRowProgram
    (modulus : ℕ) :
    Program (ℕ × NumericRow) NumericRow
      ScalarRow Row := by
  let scalar : Program _ ℕ ScalarRow N :=
    projectFirst N Row
  let row : Program _ NumericRow ScalarRow Row :=
    projectSecond N Row
  let terms : Program _ (List (ℕ × ℕ)) ScalarRow Terms :=
    (projectFirst Terms N).comp row
  let target : Program _ ℕ ScalarRow N :=
    (projectSecond Terms N).comp row
  let scaledTerms : Program _ (List (ℕ × ℕ)) ScalarRow Terms :=
    (retainedWordRow
      (cyclicVariableScaleTermProgram modulus)).comp
        (scalar.fanout terms)
  let scaledTarget : Program _ ℕ ScalarRow N :=
    (cyclicVariableProductResidueProgram modulus).comp
      (scalar.fanout target)
  exact scaledTerms.fanout scaledTarget

/-- The variable row scaling program scales a row. -/
@[simp] theorem cyclicVariableScaleRowProgram_run
    (modulus scalar : ℕ) (row : NumericRow) :
    (cyclicVariableScaleRowProgram modulus).run
        (scalar, row) = scaleRow modulus scalar row := by
  simp [cyclicVariableScaleRowProgram, scaleRow]

/-- Choose the source index in one physically generated row frame. -/
noncomputable def cyclicVariableSelectedScaleCellProgram
    (modulus : ℕ) :
    Program ((ℕ × ℕ) × (ℕ × NumericRow))
      NumericRow Cell Row := by
  let control : Program _ (ℕ × ℕ) Cell Control :=
    projectFirst Control (prodBitEncoding N Row)
  let indexed : Program _ (ℕ × NumericRow) Cell
      (prodBitEncoding N Row) :=
    projectSecond Control (prodBitEncoding N Row)
  let scalar : Program _ ℕ Cell N :=
    (projectFirst N N).comp control
  let selected : Program _ ℕ Cell N :=
    (projectSecond N N).comp control
  let index : Program _ ℕ Cell N :=
    (projectFirst N Row).comp indexed
  let row : Program _ NumericRow Cell Row :=
    (projectSecond N Row).comp indexed
  let chosen : Program _ Bool Cell boolBitEncoding :=
    equal.comp (index.fanout selected)
  let scaled : Program _ NumericRow Cell Row :=
    (cyclicVariableScaleRowProgram modulus).comp
      (scalar.fanout row)
  exact (selectByBool Row).comp
    (chosen.fanout (scaled.fanout row))

/-- The variable selected scaling cell program scales only the selected row. -/
@[simp] theorem cyclicVariableSelectedScaleCellProgram_run
    (modulus scalar selected index : ℕ)
    (row : NumericRow) :
    (cyclicVariableSelectedScaleCellProgram modulus).run
        ((scalar, selected), (index, row)) =
      if index = selected then scaleRow modulus scalar row
      else row := by
  simp [cyclicVariableSelectedScaleCellProgram]

/-- Whole-system scaling with a source scalar and selected row index. -/
noncomputable def cyclicVariableSelectedScaleSystemProgram
    (modulus : ℕ) :
    Program ((ℕ × ℕ) × SystemWord) SystemWord
      Input sizedSystemEncoding := by
  let control : Program _ (ℕ × ℕ) Input Control :=
    projectFirst Control sizedSystemEncoding
  let system : Program _ SystemWord Input
      sizedSystemEncoding :=
    projectSecond Control sizedSystemEncoding
  let count : Program _ ℕ Input unaryNatBitEncoding :=
    (projectFirst unaryNatBitEncoding Rows).comp system
  let rows : Program _ (List NumericRow) Input Rows :=
    (projectSecond unaryNatBitEncoding Rows).comp system
  let mapped : Program _ (List NumericRow) Input Rows :=
    (indexedRetainedWordRow
      (cyclicVariableSelectedScaleCellProgram modulus)).comp
        (control.fanout rows)
  exact count.fanout mapped

/-- The variable selected scaling program acts on a system. -/
@[simp] theorem cyclicVariableSelectedScaleSystemProgram_run
    (modulus scalar selected : ℕ)
    (system : SystemWord) :
    (cyclicVariableSelectedScaleSystemProgram modulus).run
        ((scalar, selected), system) =
      (cyclicSelectedScaleSystemProgram
        modulus scalar selected).run system := by
  simp [cyclicVariableSelectedScaleSystemProgram]

end SymPlGH.Bridge.FiniteNetworkCyclicSmith
