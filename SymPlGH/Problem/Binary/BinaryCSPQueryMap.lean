module

public import SymPlGH.Problem.Binary.BinaryCSPEncodingSize
public import SymPlGH.Problem.Binary.BinaryCSPWordMachineEndpoint
public import SymPlGH.Complexity.TM2.OutputSize
public import SymPlGH.Statement.BinaryPlanarCSPEncodingProperties
public import SymPlGH.Bridge.Challenge.ChallengeGenericListAdapters
public import SymPlGH.Complexity.Structured.FramedListMap
public import SymPlGH.Complexity.Structured.OfPolytime

/-!
# Costed query-list map from planar GH to one-binary CSP

The public GH word has one balanced outer bracket pair. That grammar lets
the physical list scanner parse a batch of GH queries into
Boolean frames. The completed finite query writer then maps across the
batch, and the output scanner restores the official CSP list word.
-/

@[expose] public section

namespace SymPlGH.GHStatement

open PlanarCounting.Statement
open SymPlGH
open SymPlGH.Bridge
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

/-- The encoding of a plane graph input is wrapped. -/
theorem wrapped_encodePlaneGraphInput
    (input : PlaneGraphInput) :
    WrappedBracketWord (encodePlaneGraphInput input) := by
  let g := input.val
  have hheader : BracketWord (encodeUnaryNat g.vertices) := by
    simpa [encodeUnaryNat] using
      BracketWord.bits (List.replicate g.vertices true)
  have hedge (edge : ℕ × ℕ) :
      BracketWord (encodePair encodeNat encodeNat edge) :=
    bracketWord_encodePair encodeNat encodeNat edge
      (bracketWord_encodeNat _) (bracketWord_encodeNat _)
  have hlist :
      BracketWord
        (encodeList (encodePair encodeNat encodeNat) g.edges) := by
    apply bracketWord_encodeList
    intro edge _
    exact hedge edge
  change WrappedBracketWord
    (encodePair encodeUnaryNat
      (encodeList (encodePair encodeNat encodeNat))
      (g.vertices, g.edges))
  exact wrapped_encodePair encodeUnaryNat
    (encodeList (encodePair encodeNat encodeNat))
    (g.vertices, g.edges) hheader hlist

/-- The bit encoding of `PlaneGraphInput`. -/
noncomputable def ghBits : BitEncoding PlaneGraphInput :=
  bitizedEncoding encodePlaneGraphInput
    encodePlaneGraphInput_injective

/-- The bit encoding of `BinaryPlanarCSP.Statement.PlaneInput (binaryPresentation P)`. -/
noncomputable def cspBits
    {q : ℕ} (P : Presentation q) :
    BitEncoding
      (BinaryPlanarCSP.Statement.PlaneInput (binaryPresentation P)) :=
  bitizedEncoding
    (BinaryPlanarCSP.Statement.encodePlaneInput
      (binaryPresentation P))
    (BinaryPlanarCSP.Statement.encodePlaneInput_injective
      (binaryPresentation P))

/-- The public single-query writer, bitized at both ends for use inside
the generic framed-list map. -/
noncomputable def ghToBinaryCSPProgram
    {q : ℕ} (P : Presentation q) :
    Program PlaneGraphInput
      (BinaryPlanarCSP.Statement.PlaneInput
        (binaryPresentation P))
      ghBits (cspBits P) := by
  have hraw := TM2OutputSize.comp_polytime_witnesses
    ⟨AlphabetDecodeMachine.unbitizeInputWitness
      encodePlaneGraphInput encodePlaneGraphInput_injective⟩
    ⟨GHBinaryCSPWordMachine.writerPolytimeWitness P⟩
  have hbit := TM2OutputSize.comp_polytime_witnesses hraw
    ⟨AlphabetMachine.bitizeOutputWitness
      (BinaryPlanarCSP.Statement.encodePlaneInput
        (binaryPresentation P))
      (BinaryPlanarCSP.Statement.encodePlaneInput_injective
        (binaryPresentation P))⟩
  exact Program.ofPolytime ghBits (cspBits P)
    (PlaneGraphInput.toBinaryCSPInput P)
    (by
      change Nonempty (Turing.TM2ComputableInPolyTime
        ghBits.encode (cspBits P).encode
        (PlaneGraphInput.toBinaryCSPInput P))
      simpa [ghBits, cspBits, Function.comp_def, id] using hbit)

end SymPlGH.GHStatement
