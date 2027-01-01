module

public import SymPlGH.Problem.GraphMatrix.GraphMatrixPlanarHomQueryProgram
public import SymPlGH.Problem.Planar.PlanarHomInputWriter
public import SymPlGH.Problem.Planar.PlanarHomMixedComparison
public import SymPlGH.Complexity.TM2.OutputSize

/-!
# Public planar GH inputs as local checked graph codes

The public plane-graph word is converted through the one-label
mixed-code writer and the exact local graph-query program. The encoded
conversion keeps every vertex and edge occurrence, including loops.
-/

@[expose] public section

namespace SymPlGH.GHStatement

open PlanarCounting.Statement
open PlanarHom.Complexity
open SymPlGH.Problem.GraphMatrix
open SymPlGH.Complexity

/-- A public plane graph input as a one-matrix source code. -/
noncomputable def PlaneGraphInput.toOneMatrixSource
    (input : PlaneGraphInput) : OneMatrixSourceCode :=
  ⟨input.toPlanarHomMixedInput.val,
    input.toPlanarHomMixedInput.property.1⟩

/-- The conversion to a one-matrix source is polynomial-time computable. -/
theorem PlaneGraphInput.toOneMatrixSource_polytime :
    Nonempty (Turing.TM2ComputableInPolyTime
      encodePlaneGraphInput oneMatrixSourceBitEncoding.encode
      PlaneGraphInput.toOneMatrixSource) := by
  obtain ⟨machine⟩ :=
    PlaneGraphInput.toPlanarHomMixedInput_polytime
  refine ⟨{
    tm := machine.tm
    inputAlphabet := machine.inputAlphabet
    outputAlphabet := machine.outputAlphabet
    time := machine.time
    outputsFun := ?_
  }⟩
  intro input
  simpa [PlaneGraphInput.toOneMatrixSource,
    oneMatrixSourceBitEncoding,
    PlaneGraphInput.toPlanarHomMixedInput,
    PlanarHom.Complexity.BitEncoding.toFinEncoding,
    PlanarHom.Complexity.BitEncoding.restrict] using
      machine.outputsFun input

/-- The local checked graph code of a public plane graph input, computed by the one-matrix graph
    query program. -/
noncomputable def PlaneGraphInput.toLocalGraphCode
    (input : PlaneGraphInput) : Code :=
  oneMatrixGraphQueryProgram.run
    (PlaneGraphInput.toOneMatrixSource input)

/-- Converting a plane graph input to a local graph code is polynomial-time computable. -/
theorem PlaneGraphInput.toLocalGraphCode_polytime :
    Nonempty (Turing.TM2ComputableInPolyTime
      encodePlaneGraphInput bitEncoding.encode
      PlaneGraphInput.toLocalGraphCode) := by
  change Nonempty (Turing.TM2ComputableInPolyTime
    encodePlaneGraphInput bitEncoding.encode
    (fun input => oneMatrixGraphQueryProgram.run
      (PlaneGraphInput.toOneMatrixSource input)))
  exact TM2OutputSize.comp_polytime_witnesses
    PlaneGraphInput.toOneMatrixSource_polytime
    oneMatrixGraphQueryProgram.polytime

/-- A plane graph input and its local graph code have the same value. -/
theorem PlaneGraphInput.toLocalGraphCode_value
    {q : ℕ} (P : Presentation q)
    (input : PlaneGraphInput) :
    SymPlGH.Problem.GraphMatrix.value
      P.interaction.table
        (PlaneGraphInput.toLocalGraphCode input) =
        value P input := by
  rw [PlaneGraphInput.toLocalGraphCode,
    oneMatrixGraphQueryProgram_value,
    value_eq_planarHomMixed]
  rfl

end SymPlGH.GHStatement
