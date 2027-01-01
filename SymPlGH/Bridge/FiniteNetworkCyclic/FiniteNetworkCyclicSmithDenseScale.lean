module

public import SymPlGH.Bridge.FiniteNetworkCyclic.FiniteNetworkCyclicSmithDenseSelectedAdd
public import SymPlGH.Bridge.FiniteNetworkCyclic.FiniteNetworkCyclicSmithVariableScaleProgram

/-!
# Source-paid unit scaling of a dense cyclic row

The scalar and selected row index are encoded in the source. Every
coefficient frame pays for one multiplication modulo the fixed modulus.
The scaling theorem requires the scalar to be a unit in `ZMod`.
-/

@[expose] public section

namespace SymPlGH.Bridge.FiniteNetworkCyclicSmith

open SymPlGH.Complexity SymPlGH.Complexity.Structured
open scoped BigOperators

abbrev FiniteNetworkCyclicSmithDenseScale.N := natBitEncoding
open FiniteNetworkCyclicSmithDenseScale
abbrev FiniteNetworkCyclicSmithDenseScale.NL := listBitEncoding N
abbrev FiniteNetworkCyclicSmithDenseScale.Row := prodBitEncoding NL N
abbrev FiniteNetworkCyclicSmithDenseScale.Rows := listBitEncoding Row
abbrev FiniteNetworkCyclicSmithDenseScale.Control := prodBitEncoding N N
abbrev FiniteNetworkCyclicSmithDenseScale.Cell := prodBitEncoding Control
  (prodBitEncoding N Row)
noncomputable abbrev FiniteNetworkCyclicSmithDenseScale.DenseEncoding :=
  prodBitEncoding unaryNatBitEncoding Rows
noncomputable abbrev FiniteNetworkCyclicSmithDenseScale.Input :=
  prodBitEncoding Control DenseEncoding

/-- Multiply each coefficient and the right-hand side by the same
source scalar, modulo the fixed modulus. -/
def denseScaleRow (modulus scalar : ℕ)
    (row : List ℕ × ℕ) : List ℕ × ℕ :=
  (row.1.map fun coefficient => scalar * coefficient % modulus,
    scalar * row.2 % modulus)

/-- Standard TM2 for one source-controlled, physically framed row. -/
noncomputable def denseScaleRowProgram (modulus : ℕ) :
    Program (ℕ × (List ℕ × ℕ)) (List ℕ × ℕ)
      (prodBitEncoding N Row) Row := by
  let In := prodBitEncoding N Row
  let scalar : Program _ ℕ In N := projectFirst N Row
  let row : Program _ (List ℕ × ℕ) In Row :=
    projectSecond N Row
  let coefficients : Program _ (List ℕ) In NL :=
    (projectFirst NL N).comp row
  let rhs : Program _ ℕ In N :=
    (projectSecond NL N).comp row
  let scaledCoefficients : Program _ (List ℕ) In NL :=
    (retainedWordRow
      (cyclicVariableProductResidueProgram modulus)).comp
      (scalar.fanout coefficients)
  let scaledRhs : Program _ ℕ In N :=
    (cyclicVariableProductResidueProgram modulus).comp
      (scalar.fanout rhs)
  exact scaledCoefficients.fanout scaledRhs

/-- The row scaling program scales a dense row. -/
@[simp] theorem denseScaleRowProgram_run
    (modulus scalar : ℕ) (row : List ℕ × ℕ) :
    (denseScaleRowProgram modulus).run (scalar, row) =
      denseScaleRow modulus scalar row := by
  simp [denseScaleRowProgram, denseScaleRow]

/-- Source-controlled selected scaling leaves other rows literal. -/
def denseSelectedScaleSystem (modulus scalar selected : ℕ)
    (system : DenseSystemWord) : DenseSystemWord :=
  (system.1,
    system.2.mapIdx fun index row =>
      if index = selected then denseScaleRow modulus scalar row
      else row)

/-- Select one row while preserving every other printed frame. -/
noncomputable def denseSelectedScaleCellProgram (modulus : ℕ) :
    Program ((ℕ × ℕ) × (ℕ × (List ℕ × ℕ)))
      (List ℕ × ℕ) Cell Row := by
  let control : Program _ (ℕ × ℕ) Cell Control :=
    projectFirst Control (prodBitEncoding N Row)
  let indexed : Program _ (ℕ × (List ℕ × ℕ)) Cell
      (prodBitEncoding N Row) :=
    projectSecond Control (prodBitEncoding N Row)
  let scalar : Program _ ℕ Cell N :=
    (projectFirst N N).comp control
  let selected : Program _ ℕ Cell N :=
    (projectSecond N N).comp control
  let index : Program _ ℕ Cell N :=
    (projectFirst N Row).comp indexed
  let row : Program _ (List ℕ × ℕ) Cell Row :=
    (projectSecond N Row).comp indexed
  let same : Program _ Bool Cell boolBitEncoding :=
    equal.comp (index.fanout selected)
  let scaled : Program _ (List ℕ × ℕ) Cell Row :=
    (denseScaleRowProgram modulus).comp (scalar.fanout row)
  exact (selectByBool Row).comp
    (same.fanout (scaled.fanout row))

/-- The selected scaling cell program scales only the selected row. -/
@[simp] theorem denseSelectedScaleCellProgram_run
    (modulus scalar selected index : ℕ)
    (row : List ℕ × ℕ) :
    (denseSelectedScaleCellProgram modulus).run
        ((scalar, selected), (index, row)) =
      if index = selected then denseScaleRow modulus scalar row
      else row := by
  simp [denseSelectedScaleCellProgram]

/-- Standard TM2 on a unary-dimension dense system. -/
noncomputable def denseSelectedScaleSystemProgram (modulus : ℕ) :
    Program ((ℕ × ℕ) × DenseSystemWord)
      DenseSystemWord Input DenseEncoding := by
  let control : Program _ (ℕ × ℕ) Input Control :=
    projectFirst Control DenseEncoding
  let system : Program _ DenseSystemWord Input DenseEncoding :=
    projectSecond Control DenseEncoding
  let count : Program _ ℕ Input unaryNatBitEncoding :=
    (projectFirst unaryNatBitEncoding Rows).comp system
  let rows : Program _ (List (List ℕ × ℕ)) Input Rows :=
    (projectSecond unaryNatBitEncoding Rows).comp system
  let mapped : Program _ (List (List ℕ × ℕ)) Input Rows :=
    (indexedRetainedWordRow
      (denseSelectedScaleCellProgram modulus)).comp
        (control.fanout rows)
  exact count.fanout mapped

/-- The selected scaling program scales the selected row of a system. -/
@[simp] theorem denseSelectedScaleSystemProgram_run
    (modulus scalar selected : ℕ)
    (system : DenseSystemWord) :
    (denseSelectedScaleSystemProgram modulus).run
        ((scalar, selected), system) =
      denseSelectedScaleSystem modulus scalar selected system := by
  simp [denseSelectedScaleSystemProgram, denseSelectedScaleSystem]

end SymPlGH.Bridge.FiniteNetworkCyclicSmith
