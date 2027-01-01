module

public import SymPlGH.Problem.Medial.MedialIsingDenseProgram
public import SymPlGH.Problem.ComputedRotationComponentProgram
public import SymPlGH.Complexity.Structured.FramedListMap

/-!
# Public GH component-to-Ising graph printer

The public component compiler supplies the computed LR successor
tables. For each component, the numeric Ising printer emits a densely
numbered unrestricted graph code. Edgeful components also carry a
proof-side plane map for the bicycle/Ising identity.
-/

@[expose] public section

namespace SymPlGH.Medial

open PlanarCounting.Statement
open SymPlGH.GHStatement
open PlanarHom.Complexity
open SymPlGH.Source
open SymPlGH.Algorithm.Pfaffian
open SymPlGH.Complexity.Structured

/-- Standard TM2 printer of one derived Ising graph code per public
GH graph component. -/
noncomputable def componentNumericIsingGraphsProgram :
    Program PlaneGraphInput (List PlanarCounting.Statement.GraphCode)
      publicInputBits.toFinEncoding
      (SymPlGH.listBitEncoding isingGraphNumericEncoding) :=
  (mapFramedList numericIsingGraphCodeProgram).comp
    componentRotationTablesProgram

/-- Running `componentNumericIsingGraphsProgram` on `input` returns `(componentMixedCodes
    input).map fun code => numericIsingGraphCode (arithmeticTables code)`. -/
@[simp] theorem componentNumericIsingGraphsProgram_run
    (input : PlaneGraphInput) :
    componentNumericIsingGraphsProgram.run input =
      (componentMixedCodes input).map fun code =>
        numericIsingGraphCode (arithmeticTables code) := by
  simp [componentNumericIsingGraphsProgram]

end SymPlGH.Medial
