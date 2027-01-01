module

public import SymPlGH.Problem.GraphMatrixComponent.GraphMatrixComponentFiniteQuery
public import SymPlGH.Problem.GraphMatrix.GraphMatrixRootedPinningPublic
public import SymPlGH.Bridge.Challenge.ChallengeGenericListAdapters
public import SymPlGH.Complexity.Structured.FramedListMap

/-!
# Public connected-component graph query writer

The source graph uses a comma-free six-symbol encoding of its checked
Boolean code. Every connected component query uses the
comma-free connected-positive encoding. The semantic component writer
already preserves all edge occurrences and isolated vertices; this
module transports its standard TM2 to the literal public words.
-/

@[expose] public section

namespace SymPlGH.Problem.GraphMatrix

open SymPlGH.Statement
open SymPlGH.Bridge
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open SymPlGH.Reduction.Exact

/-- Comma-free graph source word, with exactly the checked raw bits. -/
def encodeRawGraph (code : Code) : List Alphabet :=
  encodeBits (bitEncoding.encode code)

/-- The raw graph encoding is injective. -/
theorem encodeRawGraph_injective : Function.Injective encodeRawGraph := by
  intro first second h
  have hbits := encodeBits_injective h
  have hdecode := congrArg bitEncoding.decode hbits
  simpa [encodeRawGraph] using hdecode

/-- Bitize a checked connected-positive code into its public zero-one
word without changing its semantic graph. -/
noncomputable def connectedToPublicBitized :
    Program ConnectedPositiveCode ConnectedPositiveCode
      connectedPositiveBitEncoding
      (bitizedEncoding encodeConnectedGraph
        encodeConnectedGraph_injective) := by
  let bits : Program ConnectedPositiveCode (List Bool)
      connectedPositiveBitEncoding bitstringEncoding :=
    Program.ofPolytime _ _ connectedPositiveBitEncoding.encode
      (PolytimeComputable.transport_encoding
        (inputMap := connectedPositiveBitEncoding.encode)
        (function := connectedPositiveBitEncoding.encode)
        (raw := identity_polytime bitstringEncoding)
        (by intro _; rfl) (by intro _; rfl))
  have hretag : Nonempty (Turing.TM2ComputableInPolyTime
      bitstringEncoding.encode statementBitsBitEncoding.encode
      (id : List Bool → List Bool)) := by
    have hraw : Nonempty (Turing.TM2ComputableInPolyTime
        bitstringEncoding.encode encodeBits
        (id : List Bool → List Bool)) := by
      refine ⟨{ encodeBitsPolytimeWitness with outputsFun := ?_ }⟩
      intro word
      simpa using encodeBitsPolytimeWitness.outputsFun word
    have hbitize := AlphabetMachine.bitizeOutputWitness
      encodeBits encodeBits_injective
    simpa [statementBitsBitEncoding, Function.comp_def] using
      (TM2OutputSize.comp_polytime_witnesses hraw ⟨hbitize⟩)
  let retag : Program (List Bool) (List Bool)
      bitstringEncoding statementBitsBitEncoding :=
    Program.ofPolytime _ _ id hretag
  have hpoly : PolytimeComputable connectedPositiveBitEncoding
      (bitizedEncoding encodeConnectedGraph
        encodeConnectedGraph_injective)
      (id : ConnectedPositiveCode → ConnectedPositiveCode) := by
    apply PolytimeComputable.transport_encoding
      (inputMap := id) (function := id)
      (raw := (retag.comp bits).polytime)
    · intro _; rfl
    · intro _; rfl
  exact Program.ofPolytime _ _ id hpoly

/-- The bitized public program returns its input code unchanged. -/
@[simp] theorem connectedToPublicBitized_run
    (code : ConnectedPositiveCode) :
    connectedToPublicBitized.run code = code := rfl

end SymPlGH.Problem.GraphMatrix
