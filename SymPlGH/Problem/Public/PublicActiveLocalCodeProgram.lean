module

public import SymPlGH.Problem.Public.PublicLocalGraphPlanarity
public import SymPlGH.Problem.Public.PublicBitPromise
public import SymPlGH.Problem.GraphMatrix.GraphMatrixActiveCompactCodeProgram
public import SymPlGH.Problem.GraphMatrix.GraphMatrixActiveIsolateCountProgram
public import SymPlGH.Problem.GraphMatrix.GraphMatrixActivePrintedPlanarity
public import SymPlGH.Bridge.Challenge.ChallengeAlphabetDecodeMachine

/-!
# Source-paid active-vertex compaction for public GH inputs

The public plane-graph word is first compiled to the checked local
one-matrix code. The local active-vertex printer deletes
isolates while preserving every edge occurrence. Its isolate count
program supplies the exact colour-count correction.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.GHStatement

open PlanarCounting.Statement
open PlanarHom.Complexity
open SymPlGH.Bridge
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open SymPlGH.Problem.GraphMatrix

/-- A standard TM2 program writes the local checked code of a public
plane graph, with the public input's bitized encoding as source. -/
def publicLocalGraphCodeProgram :
    Program PlaneGraphInput Code
      publicInputBits.toFinEncoding bitEncoding := by
  have hword := TM2OutputSize.comp_polytime_witnesses
    ⟨AlphabetDecodeMachine.unbitizeInputWitness
      encodePlaneGraphInput encodePlaneGraphInput_injective⟩
    PlaneGraphInput.toLocalGraphCode_polytime
  have hbits : PolytimeComputable
      publicInputBits.toFinEncoding bitEncoding
      PlaneGraphInput.toLocalGraphCode := by
    change Nonempty (Turing.TM2ComputableInPolyTime
      publicInputBits.toFinEncoding.encode
      bitEncoding.encode
      PlaneGraphInput.toLocalGraphCode)
    simpa [publicInputBits,
      BitEncoding.ofLocal, BitEncoding.toFinEncoding,
      Function.comp_def, id_eq] using hword
  exact Program.ofPolytime _ _ PlaneGraphInput.toLocalGraphCode hbits

/-- Running `publicLocalGraphCodeProgram` on `input` returns `PlaneGraphInput.toLocalGraphCode
    input`. -/
@[simp] theorem publicLocalGraphCodeProgram_run
    (input : PlaneGraphInput) :
    publicLocalGraphCodeProgram.run input =
      PlaneGraphInput.toLocalGraphCode input := rfl

/-- The active local graph is printed in polynomial time from the
public bitized plane-graph word. -/
def publicActiveLocalCodeProgram :
    Program PlaneGraphInput Code
      publicInputBits.toFinEncoding bitEncoding :=
  printedActiveCodeProgram.comp publicLocalGraphCodeProgram

/-- The active local code program prints the active code of the local graph code of the input. -/
@[simp] theorem publicActiveLocalCodeProgram_run
    (input : PlaneGraphInput) :
    publicActiveLocalCodeProgram.run input =
      printedActiveCode (PlaneGraphInput.toLocalGraphCode input) := by
  simp [publicActiveLocalCodeProgram]

/-- The number of deleted isolates is printed in polynomial time
from the same public input word. -/
def publicActiveIsolateCountProgram :
    Program PlaneGraphInput ℕ
      publicInputBits.toFinEncoding SymPlGH.natBitEncoding :=
  printedIsolateCountProgram.comp publicLocalGraphCodeProgram

/-- The isolate count program counts the isolated vertices of the local graph code of the input. -/
@[simp] theorem publicActiveIsolateCountProgram_run
    (input : PlaneGraphInput) :
    publicActiveIsolateCountProgram.run input =
      printedIsolateCountProgram.run
        (PlaneGraphInput.toLocalGraphCode input) := by
  simp [publicActiveIsolateCountProgram]

end SymPlGH.GHStatement
