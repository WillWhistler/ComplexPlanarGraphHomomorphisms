module

public import SymPlGH.Problem.Components
public import SymPlGH.Problem.ComputedRotationTableProgram
public import SymPlGH.Complexity.Structured.FramedListMap

/-!
# Public GH component rotation tables

The public plane-graph writer and the connected-component machine feed
the computed LR table program. Isolated vertices give empty tables;
each edgeful output has a plane-map proof from the component promise.
-/

@[expose] public section

namespace SymPlGH.Medial

open PlanarCounting.Statement
open SymPlGH.GHStatement
open PlanarHom.Complexity
open SymPlGH.Complexity.Structured

abbrev ComputedRotationComponentProgram.localNatRow :=
  SymPlGH.listBitEncoding SymPlGH.natBitEncoding
open ComputedRotationComponentProgram

abbrev localMapTables :=
  SymPlGH.prodBitEncoding localNatRow localNatRow

/-- Standard polynomial-time TM2 program for the ordered numeric map
tables of all public GH graph components. -/
noncomputable def componentRotationTablesProgram :
    Program PlaneGraphInput (List (List ℕ × List ℕ))
      publicInputBits.toFinEncoding
      (SymPlGH.listBitEncoding localMapTables) :=
  (mapFramedList arithmeticTablesProgram).comp componentMixedCodesProgram

/-- Running `componentRotationTablesProgram` on `input` returns `(componentMixedCodes input).map
    arithmeticTables`. -/
@[simp] theorem componentRotationTablesProgram_run
    (input : PlaneGraphInput) :
    componentRotationTablesProgram.run input =
      (componentMixedCodes input).map arithmeticTables := by
  simp [componentRotationTablesProgram]

end SymPlGH.Medial
