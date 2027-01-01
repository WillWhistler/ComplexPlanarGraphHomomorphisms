module

public import SymPlGH.Problem.SelectorEvenAdaptiveTransport
public import SymPlGH.Bridge.Challenge.ChallengeAdaptiveOptionTagMachine
public import SymPlGH.Bridge.Challenge.ChallengeGenericListAdapters
public import SymPlGH.Bridge.Challenge.ChallengeAlphabetDecodeMachine
public import SymPlGH.Complexity.Structured.OptionMap

/-!
# Public query serializer for structured planar GH reductions

A structured adaptive reduction prints a Boolean-framed optional batch of
plane graphs. The physical list serializer and option-tag machine write the
exact public `Γ′` option word used by the GH challenge.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.GHStatement

open PlanarCounting.Statement
open SymPlGH
open SymPlGH.Bridge
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

private def ghQueryListSerializer :
    Program (List PlaneGraphInput) (List Alphabet)
      (listBitEncoding publicInputBits.toFinEncoding)
      alphabetWordBitEncoding := by
  let hscan := ListDeserializer.framedToBitizedAnyWitness
    publicInputBits.toFinEncoding encodePlaneGraphInput (fun _ => rfl)
  have hmachine : Nonempty (Turing.TM2ComputableInPolyTime
      (listBitEncoding publicInputBits.toFinEncoding).encode
      alphabetWordBitEncoding.encode
      (encodeList encodePlaneGraphInput)) :=
    ⟨{
      tm := hscan.tm
      inputAlphabet := hscan.inputAlphabet
      outputAlphabet := hscan.outputAlphabet
      time := hscan.time
      outputsFun := by
        intro queries
        exact hscan.outputsFun queries
    }⟩
  exact Program.ofPolytime _ _ _ hmachine

private theorem ghQueryListSerializer_run
    (queries : List PlaneGraphInput) :
    ghQueryListSerializer.run queries =
      encodeList encodePlaneGraphInput queries := rfl

/-- Standard-TM2 conversion from the structured optional GH query batch
to the exact public option word. -/
theorem structuredGHOption_to_public_polytime :
    Nonempty (Turing.TM2ComputableInPolyTime
      (optionBitEncoding
        (listBitEncoding publicInputBits.toFinEncoding)).encode
      (encodeOption (encodeList encodePlaneGraphInput))
      (id : Option (List PlaneGraphInput) →
        Option (List PlaneGraphInput))) := by
  let serializer := mapOptionProgram ghQueryListSerializer
    ([] : List PlaneGraphInput)
  have htag := TM2OutputSize.comp_polytime_witnesses
    serializer.polytime
    ⟨AdaptiveOptionTagMachine.bitizePublicOptionWitness⟩
  have hpublic := TM2OutputSize.comp_polytime_witnesses htag
    ⟨AlphabetDecodeMachine.unbitizeAnyWitness
      (encodeOption id : Option (List Alphabet) → List Alphabet)⟩
  have hrun : serializer.run =
      fun decision => decision.map (encodeList encodePlaneGraphInput) := by
    funext decision
    rw [mapOptionProgram_run]
    exact congrArg (fun f => decision.map f)
      (funext ghQueryListSerializer_run)
  obtain ⟨machine⟩ := hpublic
  refine ⟨{
    tm := machine.tm
    inputAlphabet := machine.inputAlphabet
    outputAlphabet := machine.outputAlphabet
    time := machine.time
    outputsFun := ?_
  }⟩
  intro decision
  cases decision with
  | none => simpa [hrun, Function.comp_def, encodeOption] using
      machine.outputsFun none
  | some queries =>
      simpa [hrun, Function.comp_def, encodeOption] using
        machine.outputsFun (some queries)

end SymPlGH.GHStatement
