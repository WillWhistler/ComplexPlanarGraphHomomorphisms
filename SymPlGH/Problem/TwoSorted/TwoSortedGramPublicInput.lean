module

public import SymPlGH.Problem.TwoSorted.TwoSortedGramGadgetFiniteQuery
public import SymPlGH.Problem.PaperBOGraphCode
public import SymPlGH.Problem.Public.PublicLocalGraphPlanarity
public import SymPlGH.Problem.Public.PublicBitPromise
public import SymPlGH.Complexity.Structured.ProofErasedSubtype
public import SymPlGH.Bridge.Challenge.ChallengeAlphabetDecodeMachine

/-!
# Public planar GH source for the paired-Gram query

The public graph-to-local-code machine preserves the planar promise.
The paired matrix is symmetric, so it is an ordinary public GH
interaction over the supplied exact field. The source-to-checked-code
conversion is paid for by a standard bit machine.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open PlanarCounting.Statement
open SymPlGH
open SymPlGH.Bridge
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open SymPlGH.Problem.GraphMatrix
open PlanarHom.Complexity

abbrev TwoSortedGramPublicInput.SourceBits :=
  SymPlGH.BitEncoding.restrict bitEncoding
    (fun source : Code => source.toPlanarHomMultiGraph.Planar)
open TwoSortedGramPublicInput

/-- A public plane graph is still planar after the one-matrix local
query conversion; its local graph is the source-edge subdivision. -/
alias publicToLocalGramCode_planar := SymPlGH.GHStatement.PlaneGraphInput.toLocalGraphCode_planar

/-- The public graph writer with a proof-erased planar checked-code output. -/
def publicToLocalGramCodeProgram :
    Program PlaneGraphInput GramPlaneCode
      SymPlGH.GHStatement.publicInputBits.toFinEncoding SourceBits := by
  have hword := TM2OutputSize.comp_polytime_witnesses
    ⟨AlphabetDecodeMachine.unbitizeInputWitness
      encodePlaneGraphInput encodePlaneGraphInput_injective⟩
    SymPlGH.GHStatement.PlaneGraphInput.toLocalGraphCode_polytime
  have hbits : PolytimeComputable
      SymPlGH.GHStatement.publicInputBits.toFinEncoding bitEncoding
      SymPlGH.GHStatement.PlaneGraphInput.toLocalGraphCode := by
    change Nonempty (Turing.TM2ComputableInPolyTime
      SymPlGH.GHStatement.publicInputBits.toFinEncoding.encode
      bitEncoding.encode
      SymPlGH.GHStatement.PlaneGraphInput.toLocalGraphCode)
    simpa [SymPlGH.GHStatement.publicInputBits,
      BitEncoding.ofLocal, BitEncoding.toFinEncoding,
      Function.comp_def, id_eq] using hword
  let raw := Program.ofPolytime
    SymPlGH.GHStatement.publicInputBits.toFinEncoding bitEncoding
    SymPlGH.GHStatement.PlaneGraphInput.toLocalGraphCode hbits
  exact raw.certifyOutput
    (predicate := fun source : Code => source.toPlanarHomMultiGraph.Planar)
    (by intro input; exact publicToLocalGramCode_planar input)

/-- The program converts a public plane input to its local graph code. -/
@[simp] theorem publicToLocalGramCodeProgram_run
    (input : PlaneGraphInput) :
    (publicToLocalGramCodeProgram.run input).val =
      SymPlGH.GHStatement.PlaneGraphInput.toLocalGraphCode input := rfl

end SymPlGH.TwoSorted
