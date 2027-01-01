module

public import SymPlGH.Bridge.Challenge.ChallengeAdaptiveOptionTagMachine
public import SymPlGH.Bridge.Challenge.ChallengeGenericListAdapters
public import SymPlGH.Bridge.Challenge.ChallengeAdaptiveInputProgram
public import SymPlGH.Bridge.Challenge.ChallengeReduction
public import SymPlGH.Reduction.AdaptiveFiniteQuery
public import SymPlGH.Complexity.Structured.OptionMap

/-!
# Public optional query-batch serializer

The structured adaptive machine emits an optional framed list of planar
queries. A physical list scanner writes the public bracketed list, a costed
option map preserves the constructor, and a constant-time tag machine changes
the option bit into its three-bit public symbol code. The standard alphabet
decoder then emits the exact public statement word.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open SymPlGH.Reduction.Exact

variable {d : ℕ} (P : Presentation d)

private noncomputable def adaptiveQueryListSerializer :
    Program (List (PlaneInput P)) (List Alphabet)
      (listBitEncoding (planeInputBitEncoding P))
      alphabetWordBitEncoding := by
  let hscan := ListDeserializer.framedToBitizedAnyWitness
    (planeInputBitEncoding P) (encodePlaneInput P) (fun _ => rfl)
  have hmachine : Nonempty (Turing.TM2ComputableInPolyTime
      (listBitEncoding (planeInputBitEncoding P)).encode
      alphabetWordBitEncoding.encode
      (encodeList (encodePlaneInput P))) :=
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

private theorem adaptiveQueryListSerializer_run
    (queries : List (PlaneInput P)) :
    (adaptiveQueryListSerializer P).run queries =
      encodeList (encodePlaneInput P) queries := rfl

/-- Serialize a structured optional query batch to the canonical public
option word, with a standard-TM2 polynomial-time machine. -/
theorem adaptiveQueryOption_to_public_polytime :
    Nonempty (Turing.TM2ComputableInPolyTime
      (optionBitEncoding (listBitEncoding (planeInputBitEncoding P))).encode
      (encodeOption (encodeList (encodePlaneInput P)))
      (id : Option (List (PlaneInput P)) →
        Option (List (PlaneInput P)))) := by
  let serializer := mapOptionProgram
    (adaptiveQueryListSerializer P) ([] : List (PlaneInput P))
  have htag := TM2OutputSize.comp_polytime_witnesses
    serializer.polytime
    ⟨AdaptiveOptionTagMachine.bitizePublicOptionWitness⟩
  have hpublic := TM2OutputSize.comp_polytime_witnesses htag
    ⟨AlphabetDecodeMachine.unbitizeAnyWitness
      (encodeOption id : Option (List Alphabet) → List Alphabet)⟩
  have hrun : serializer.run =
      fun decision => decision.map (encodeList (encodePlaneInput P)) := by
    funext decision
    change (mapOptionProgram
      (adaptiveQueryListSerializer P) []).run decision = _
    rw [mapOptionProgram_run]
    exact congrArg (fun f => decision.map f)
      (funext (adaptiveQueryListSerializer_run P))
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

/-- The next-batch program of a structured adaptive reduction has exactly
the public input and output encodings of `AdaptiveOracleReduction`. -/
theorem StructuredAdaptiveFiniteQuery.publicNext_polytime
    {source : List Bool → ℕ} {oracle : PlaneInput P → P.K}
    (reduction : StructuredAdaptiveFiniteQuery
      bitstringEncoding (planeInputBitEncoding P)
      natBitEncoding (valueBitEncoding P)
      source oracle) :
    Nonempty (Turing.TM2ComputableInPolyTime
      (encodeAdaptiveInput P)
      (encodeOption (encodeList (encodePlaneInput P)))
      reduction.next) := by
  have hinput := adaptivePublicInput_to_framed_polytime P
  have hcore := TM2OutputSize.comp_polytime_witnesses
    hinput reduction.nextProgram.polytime
  have hpublic := TM2OutputSize.comp_polytime_witnesses hcore
    (adaptiveQueryOption_to_public_polytime P)
  have hrun : reduction.nextProgram.run = reduction.next :=
    funext reduction.nextProgram_run
  simpa [Function.comp_def, id, hrun] using hpublic

end SymPlGH.Bridge
