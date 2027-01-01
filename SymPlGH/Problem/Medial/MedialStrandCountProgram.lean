module

public import SymPlGH.Problem.Medial.MedialStrandPortTableProgram
public import SymPlGH.Problem.ComputedRotationComponentProgram
public import SymPlGH.Bridge.Numeric.NumericMapComponentCountProgram
public import SymPlGH.Complexity.Structured.FramedListMap

/-!
# Public medial strand counts

The numbered port table writer feeds the finite-map component machine.
The resulting standard TM2 program gives one strand count for every
public GH graph component, including isolated components with zero darts.
-/

@[expose] public section

namespace SymPlGH.Medial

open PlanarCounting.Statement
open SymPlGH.GHStatement
open PlanarHom.Complexity
open SymPlGH.Complexity.Structured
open SymPlGH.Source
open SymPlGH.Algorithm.Pfaffian

abbrev N_medialStrandCountProgram := SymPlGH.natBitEncoding
abbrev MedialStrandCountProgram.L := SymPlGH.listBitEncoding N_medialStrandCountProgram
open MedialStrandCountProgram
abbrev MedialStrandCountProgram.Tables := SymPlGH.prodBitEncoding L L

/-- Standard TM2 strand count from the two source-map successor rows. -/
noncomputable def numericStrandCountProgram :
    Program (List ℕ × List ℕ) ℕ Tables N_medialStrandCountProgram :=
  SymPlGH.Bridge.numericMapComponentCountProgram.comp
    numericStrandPortTablesProgram

/-- Running `numericStrandCountProgram` on `tables` returns
    `SymPlGH.Bridge.numericMapComponentCountProgram.run (numericStrandPortTables tables)`. -/
@[simp] theorem numericStrandCountProgram_run
    (tables : List ℕ × List ℕ) :
    numericStrandCountProgram.run tables =
      SymPlGH.Bridge.numericMapComponentCountProgram.run
        (numericStrandPortTables tables) := by
  simp [numericStrandCountProgram]

/-- The public graph compiler writes one source map per component,
then counts the medial strands of each such map. -/
noncomputable def componentStrandCountsProgram :
    Program PlaneGraphInput (List ℕ)
      publicInputBits.toFinEncoding L :=
  (mapFramedList numericStrandCountProgram).comp
    componentRotationTablesProgram

/-- Running `componentStrandCountsProgram` on `input` returns `(componentMixedCodes input).map fun
    code => numericStrandCountProgram.run (arithmeticTables code)`. -/
@[simp] theorem componentStrandCountsProgram_run
    (input : PlaneGraphInput) :
    componentStrandCountsProgram.run input =
      (componentMixedCodes input).map fun code =>
        numericStrandCountProgram.run (arithmeticTables code) := by
  simp [componentStrandCountsProgram]

end SymPlGH.Medial
