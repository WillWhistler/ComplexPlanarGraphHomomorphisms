module

public import SymPlGH.Bridge.Challenge.ChallengeReduction
public import SymPlGH.Bridge.Challenge.ChallengeGenericListAdapters
public import SymPlGH.Bridge.Challenge.ChallengeNaturalMachine
public import SymPlGH.Bridge.EncodedRecoveryProgram
public import SymPlGH.Bridge.PublicPairUnpacker.Run
public import SymPlGH.Complexity.Structured.OfPolytime
public import SymPlGH.Reduction.StructuredFiniteQuery

/-!
# Public challenge adapter for structured counting reductions

The structured currency uses Boolean frames; the challenge statement uses
its public six-symbol alphabet. This file pays for both conversions and
derives the challenge query-transcript bound from the constructed TM2.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open SymPlGH.Reduction.Exact

variable {d : ℕ} (P : Presentation d)
variable {source : List Bool → ℕ}

private noncomputable def publicSourceToRaw :
    Program (List Bool) (List Bool)
      statementBitsBitEncoding bitstringEncoding := by
  have hmachine : Nonempty
      (Turing.TM2ComputableInPolyTime
        statementBitsBitEncoding.encode bitstringEncoding.encode
        (id : List Bool → List Bool)) := by
    have h := TM2OutputSize.comp_polytime_witnesses
      ⟨AlphabetDecodeMachine.unbitizeInputWitness
        encodeBits encodeBits_injective⟩
      ⟨decodeBitsPolytimeWitness⟩
    have hencoding : bitstringEncoding.encode =
        (id : List Bool → List Bool) :=
      funext bitstringEncoding_encode
    rw [hencoding]
    simpa [statementBitsBitEncoding,
      Function.comp_def] using h
  exact Program.ofPolytime statementBitsBitEncoding
    bitstringEncoding id hmachine

/-- A structured counting reduction has an exact public query-list TM2. -/
theorem StructuredFiniteQuery.publicQueries_polytime
    (reduction : StructuredFiniteQuery
      bitstringEncoding (planeInputBitEncoding P)
      natBitEncoding (valueBitEncoding P)
      source (planarHolantTarget P)) :
    Nonempty (Turing.TM2ComputableInPolyTime
      encodeBits (encodeList (encodePlaneInput P)) reduction.queries) := by
  have hraw : Nonempty (Turing.TM2ComputableInPolyTime
      encodeBits (listBitEncoding (planeInputBitEncoding P)).encode
      reduction.queryProgram.run) := by
    have h := TM2OutputSize.comp_polytime_witnesses
      ⟨decodeBitsPolytimeWitness⟩ reduction.queryProgram.polytime
    simpa [bitstringEncoding_encode, Function.comp_def] using h
  have hpublic := TM2OutputSize.comp_polytime_witnesses hraw
    (framed_list_to_statement_polynomial_time
      (planeInputBitEncoding P) (encodePlaneInput P)
      (fun _ => rfl))
  have hrun : reduction.queryProgram.run = reduction.queries :=
    funext reduction.queryProgram_run
  rw [← hrun]
  simpa [Function.comp_def, id] using hpublic

/-- The source and exact answer list are parsed from the challenge's
public recovery pair before invoking the structured recovery machine. -/
theorem StructuredFiniteQuery.publicRecovery_polytime
    (reduction : StructuredFiniteQuery
      bitstringEncoding (planeInputBitEncoding P)
      natBitEncoding (valueBitEncoding P)
      source (planarHolantTarget P)) :
    Nonempty (Turing.TM2ComputableInPolyTime
      (encodeRecoveryInput P) encodeNat
      (fun xy => reduction.recover xy.1 xy.2)) := by
  let S := statementBitsBitEncoding
  let V := valueBitEncoding P
  let A := listBitEncoding V
  let wholeAnswers := answerListBitEncoding P
  let parser : Program (List P.K) (List P.K)
      wholeAnswers A :=
    bitizedStatementListToFramedProgram
      (encodeValue P) (encodeValue_injective P)
      (encodeValueList_injective P) (wrapped_encodeValue P)
  let pairParser := parser.mapSecond S
  have hpairParser : pairParser.run =
      (id : List Bool × List P.K → List Bool × List P.K) := by
    funext pair
    rcases pair with ⟨bits, answers⟩
    rfl
  have hnoComma (bits : List Bool) (symbol : Alphabet)
      (hmem : symbol ∈ encodeBits bits) : symbol ≠ .comma := by
    obtain ⟨bit, _, rfl⟩ := List.mem_map.mp hmem
    cases bit <;> decide
  have hinput : Nonempty (Turing.TM2ComputableInPolyTime
      (encodeRecoveryInput P)
      (prodBitEncoding S A).encode
      (id : List Bool × List P.K → List Bool × List P.K)) := by
    change Nonempty (Turing.TM2ComputableInPolyTime
      (encodePair encodeBits (encodeList (encodeValue P)))
      (prodBitEncoding S A).encode
      (id : List Bool × List P.K → List Bool × List P.K))
    have hphysical := PublicPairUnpacker.pairPolytimeWitness
      encodeBits (encodeList (encodeValue P))
      encodeBits_injective (encodeValueList_injective P) hnoComma
    have h := TM2OutputSize.comp_polytime_witnesses
      ⟨hphysical⟩ pairParser.polytime
    rw [hpairParser] at h
    simpa [S, wholeAnswers,
      Function.comp_def, id] using h
  let rawPair := publicSourceToRaw.mapFirst A
  have hrawPair : rawPair.run =
      (id : List Bool × List P.K → List Bool × List P.K) := by
    funext pair
    rcases pair with ⟨bits, answers⟩
    rfl
  have hraw := TM2OutputSize.comp_polytime_witnesses
    hinput rawPair.polytime
  rw [hrawPair] at hraw
  have hcore := TM2OutputSize.comp_polytime_witnesses
    hraw reduction.recoveryProgram.polytime
  have hpublic := TM2OutputSize.comp_polytime_witnesses
    hcore ⟨naturalToStatementPolytimeWitness⟩
  have hrun : (fun xy => reduction.recoveryProgram.run xy) =
      (fun xy => reduction.recover xy.1 xy.2) := by
    funext xy
    exact reduction.recoveryProgram_run xy
  simpa [Function.comp_def, id, hrun] using hpublic

/-- The public query transcript has a polynomial bit bound, extracted
from the exact query-list machine. -/
theorem StructuredFiniteQuery.publicQueryLengthBound
    (reduction : StructuredFiniteQuery
      bitstringEncoding (planeInputBitEncoding P)
      natBitEncoding (valueBitEncoding P)
      source (planarHolantTarget P)) :
    ∃ bound : Polynomial ℕ, ∀ input : List Bool,
      (encodeList (encodePlaneInput P) (reduction.queries input)).length ≤
        bound.eval (encodeBits input).length := by
  obtain ⟨witness⟩ :=
    SymPlGH.Bridge.StructuredFiniteQuery.publicQueries_polytime
      P reduction
  exact ⟨Polynomial.X + witness.time *
    Polynomial.C (TM2OutputSize.machinePushBudget witness.tm),
    fun input => by
      simpa using TM2OutputSize.witness_output_length_le
        witness input⟩

end SymPlGH.Bridge
