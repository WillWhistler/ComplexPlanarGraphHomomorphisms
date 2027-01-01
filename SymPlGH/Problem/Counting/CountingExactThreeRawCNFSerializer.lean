module

public import SymPlGH.Problem.Counting.CountingExactThreeRawCNFProgram
public import SymPlGH.Bridge.Challenge.ChallengeRowSerializer
public import SymPlGH.Bridge.Challenge.ChallengeAlphabetDecodeMachine
public import SymPlGH.Complexity.Structured.Finite
public import SymPlGH.Complexity.Structured.FramedListMap
public import SymPlGH.Complexity.TM2.Composition

/-!
# Public clause-table serializer for exact-three CNF

This composes the checked literal pair machine with two levels of the
generic framed-list serializer. The input is a canonically bit-framed
numeric clause table; the output is the three-bit representation of its
exact public Γ′ table word. Conversion of the final three-bit word to
literal Γ′ symbols, and the full formula input parser, are separate.
-/

@[expose] public section

namespace SymPlGH.Problem.ThreeCNF

open SymPlGH.Statement
open SymPlGH.Bridge
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

noncomputable abbrev CountingExactThreeRawCNFSerializer.bitizedBoolEncoding : BitEncoding Bool :=
  bitizedEncoding encodeBool encodeBool_injective
open CountingExactThreeRawCNFSerializer

/-- A finite lookup converts the canonical Boolean bit to the three-bit
statement-symbol representation. -/
noncomputable def boolToBitizedProgram :
    Program Bool Bool boolBitEncoding bitizedBoolEncoding :=
  ofFiniteDomain boolBitEncoding bitizedBoolEncoding id

/-- Exact public word of one raw numbered, signed literal. -/
def rawLiteralStatementWord (literal : ℕ × Bool) :
    List Alphabet :=
  encodePair encodeNat encodeBool literal

noncomputable def rawLiteralPairWitness :
    Turing.TM2ComputableInPolyTime
      (prodBitEncoding bitizedNaturalEncoding
        bitizedBoolEncoding).encode
      alphabetWordBitEncoding.encode
      rawLiteralStatementWord where
  tm := RecoveryPairMachine.pairWitness.tm
  inputAlphabet := RecoveryPairMachine.pairWitness.inputAlphabet
  outputAlphabet := RecoveryPairMachine.pairWitness.outputAlphabet
  time := RecoveryPairMachine.pairWitness.time
  outputsFun literal := by
    rcases literal with ⟨number, sign⟩
    have h := RecoveryPairMachine.pairWitness.outputsFun
      (encodeNat number, encodeBool sign)
    have hword :
        encodePair id id (encodeNat number, encodeBool sign) =
          rawLiteralStatementWord (number, sign) := by
      simp [encodePair, rawLiteralStatementWord]
    simp only [id_eq] at h
    rw [hword] at h
    simpa [rawLiteralStatementWord,
      bitizedNaturalEncoding, bitizedBoolEncoding,
      bitizedEncoding_encode, alphabetWordBitEncoding,
      prodBitEncoding_encode] using h

theorem rawLiteralPair_outputSize :
    PolynomialOutputSize
      (prodBitEncoding bitizedNaturalEncoding
        bitizedBoolEncoding)
      alphabetWordBitEncoding rawLiteralStatementWord := by
  refine ⟨9, 1, ?_⟩
  intro literal
  have hpair := encodePair_length encodeNat encodeBool literal
  simp only [rawLiteralStatementWord,
    alphabetWordBitEncoding_size,
    prodBitEncoding_size,
    bitizedNaturalEncoding, bitizedBoolEncoding,
    bitizedEncoding_size, pow_one]
  omega

/-- Canonical Boolean literal bits to the exact bitized public pair
word, using the finite pair punctuation machine. -/
noncomputable def rawLiteralSerializerProgram :
    Program (ℕ × Bool) (List Alphabet)
      rawLiteralBitEncoding alphabetWordBitEncoding :=
  ({ run := rawLiteralStatementWord
     outputSize := rawLiteralPair_outputSize
     polytime := ⟨rawLiteralPairWitness⟩ } :
    Program (ℕ × Bool) (List Alphabet)
      (prodBitEncoding bitizedNaturalEncoding
        bitizedBoolEncoding)
      alphabetWordBitEncoding).comp
    (naturalToBitizedProgram.parallel boolToBitizedProgram)

/-- `rawLiteralSerializerProgram` computes `rawLiteralStatementWord`. -/
@[simp] theorem rawLiteralSerializerProgram_run
    (literal : ℕ × Bool) :
    rawLiteralSerializerProgram.run literal =
      rawLiteralStatementWord literal := by
  rcases literal with ⟨number, sign⟩
  rfl

/-- One canonical bit-framed clause becomes its exact public list word,
represented in three-bit statement symbols. -/
noncomputable def rawClauseSerializerProgram :
    Program (List (ℕ × Bool)) (List Alphabet)
      (listBitEncoding rawLiteralBitEncoding)
      alphabetWordBitEncoding :=
  (statementWordListSerializerProgram.comp
    (mapFramedList rawLiteralSerializerProgram)).transport
      (encodeList rawLiteralStatementWord)
      (by intro clause
          simp [statementWordListSerializerProgram,
            rawLiteralSerializerProgram_run,
            encodeList, List.flatMap_map])

/-- `rawClauseSerializerProgram` computes `encodeList`. -/
@[simp] theorem rawClauseSerializerProgram_run
    (clause : List (ℕ × Bool)) :
    rawClauseSerializerProgram.run clause =
      encodeList rawLiteralStatementWord clause := rfl

/-- Nested use of the same framed-list map writes a complete clause
table's public Γ′ word in the three-bit statement-symbol encoding. -/
noncomputable def rawClauseTableSerializerProgram :
    Program (List (List (ℕ × Bool))) (List Alphabet)
      (listBitEncoding (listBitEncoding rawLiteralBitEncoding))
      alphabetWordBitEncoding :=
  (statementWordListSerializerProgram.comp
    (mapFramedList rawClauseSerializerProgram)).transport
      (encodeList (encodeList rawLiteralStatementWord))
      (by intro clauses
          simp [statementWordListSerializerProgram,
            rawClauseSerializerProgram_run,
            encodeList, List.flatMap_map])

/-- `rawClauseTableSerializerProgram` computes `encodeList`. -/
@[simp] theorem rawClauseTableSerializerProgram_run
    (clauses : List (List (ℕ × Bool))) :
    rawClauseTableSerializerProgram.run clauses =
      encodeList (encodeList rawLiteralStatementWord) clauses := rfl

/-- Complete checked framed-bit program for the padded public clause
table, before changing its output alphabet from Boolean triples to Γ′. -/
noncomputable def paddedRawClauseTableSerializerProgram :
    Program (List (List (ℕ × Bool))) (List Alphabet)
      (listBitEncoding (listBitEncoding rawLiteralBitEncoding))
      alphabetWordBitEncoding :=
  (rawClauseTableSerializerProgram.comp
    padRawClauseTableProgram).transport
      (fun clauses =>
        encodeList (encodeList rawLiteralStatementWord)
          (clauses.map padRawClause))
      (by intro clauses; rfl)

/-- `paddedRawClauseTableSerializerProgram` computes `encodeList`. -/
@[simp] theorem paddedRawClauseTableSerializerProgram_run
    (clauses : List (List (ℕ × Bool))) :
    paddedRawClauseTableSerializerProgram.run clauses =
      encodeList (encodeList rawLiteralStatementWord)
        (clauses.map padRawClause) := rfl

end SymPlGH.Problem.ThreeCNF
