module

public import SymPlGH.Problem.Binary.BinaryCSPQueryMap
public import SymPlGH.Bridge.EncodedRecoveryProgram
public import SymPlGH.Bridge.Challenge.ChallengeAdaptiveOptionTagMachine
public import SymPlGH.Complexity.Structured.OptionMap

/-!
# Costed adaptive GH query translation

An adaptive next-round machine prints either `none` or a bracketed batch
of GH queries. The public constructor symbol is converted to a Boolean
option tag; its present batch is parsed, mapped by the concrete query
writer, and serialized to the official binary-CSP option word.
-/

@[expose] public section

namespace SymPlGH.GHStatement

open PlanarCounting.Statement
open SymPlGH
open SymPlGH.Bridge
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

private noncomputable def ghListBits :
    BitEncoding (List PlaneGraphInput) :=
  bitizedEncoding (encodeList encodePlaneGraphInput)
    encodePlaneGraphInputList_injective

/-- Parse the public GH option word to a structured optional batch. -/
theorem publicGHOption_to_framed_polytime :
    Nonempty (Turing.TM2ComputableInPolyTime
      (encodeOption (encodeList encodePlaneGraphInput))
      (optionBitEncoding (listBitEncoding ghBits)).encode
      (id : Option (List PlaneGraphInput) →
        Option (List PlaneGraphInput))) := by
  have htag := TM2OutputSize.comp_polytime_witnesses
    ⟨AlphabetMachine.bitizeOutputWitness
      (encodeOption (encodeList encodePlaneGraphInput))
      (encodeOption_injective
        (encodeList encodePlaneGraphInput)
        encodePlaneGraphInputList_injective)⟩
    ⟨AdaptiveOptionTagMachine.contractPublicOptionWitness
      (encodeList encodePlaneGraphInput)
      encodePlaneGraphInputList_injective⟩
  let parser := mapOptionProgram
    (bitizedStatementListToFramedProgram
      encodePlaneGraphInput encodePlaneGraphInput_injective
      encodePlaneGraphInputList_injective
      wrapped_encodePlaneGraphInput)
    ([] : List PlaneGraphInput)
  have h := TM2OutputSize.comp_polytime_witnesses htag parser.polytime
  have hrun : parser.run =
      (id : Option (List PlaneGraphInput) →
        Option (List PlaneGraphInput)) := by
    funext decision
    cases decision <;> rfl
  rw [hrun] at h
  simpa [ghListBits, ghBits, Function.comp_def, id] using h

end SymPlGH.GHStatement
