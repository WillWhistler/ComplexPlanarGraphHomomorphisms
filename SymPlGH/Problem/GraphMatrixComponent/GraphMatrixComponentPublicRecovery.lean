module

public import SymPlGH.Problem.GraphMatrixComponent.GraphMatrixComponentPublicQueries
public import SymPlGH.Bridge.Challenge.ChallengeValueMachine
public import SymPlGH.Bridge.EncodedRecoveryProgram
public import SymPlGH.Bridge.PublicPairUnpacker.Run

/-!
# Public answer recovery for connected graph components

The source graph word is comma-free. A public pair scanner therefore
parses that word and the bracketed exact-value answer list. The fixed
field coordinate adapter feeds the checked component-product machine,
whose answer is serialized in the statement's exact output format.
-/

@[expose] public section

namespace SymPlGH.Problem.GraphMatrix

open SymPlGH.Statement
open SymPlGH.Bridge
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open SymPlGH.Reduction.Exact

/-- Remove the public alphabet bitization from a checked graph code.
The semantic graph is unchanged. -/
noncomputable def rawGraphSourceToRaw :
    Program Code Code
      (bitizedEncoding encodeRawGraph encodeRawGraph_injective)
      bitEncoding := by
  have hpublic : Nonempty (Turing.TM2ComputableInPolyTime
      encodeRawGraph bitEncoding.encode (id : Code → Code)) := by
    refine ⟨{ decodeBitsPolytimeWitness with outputsFun := ?_ }⟩
    intro code
    simpa [encodeRawGraph] using
      decodeBitsPolytimeWitness.outputsFun (bitEncoding.encode code)
  have hraw := TM2OutputSize.comp_polytime_witnesses
    ⟨AlphabetDecodeMachine.unbitizeInputWitness
      encodeRawGraph encodeRawGraph_injective⟩ hpublic
  exact Program.ofPolytime _ _ id hraw

@[simp] theorem rawGraphSourceToRaw_run (code : Code) :
    rawGraphSourceToRaw.run code = code := rfl

end SymPlGH.Problem.GraphMatrix
