module

public import SymPlGH.Problem.Counting.CountingExactThreeRawCNFSerializer

/-!
# Formula wrapper around the checked exact-three clause-table writer

The variable count enters in its public unary representation. Its exact
symbol word is retained while the canonically framed numeric clause table
is padded and serialized. The machine builds the official pair punctuation
and then decodes the three-bit output to literal Γ′ symbols. The output is
the no-empty-clause branch of `rawExactCNFWord`; empty-clause detection and
the public formula input parser remain separate.
-/

@[expose] public section

namespace SymPlGH.Problem.ThreeCNF

open SymPlGH.Statement
open SymPlGH.Bridge
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

/-- The unary count encoding is injective. -/
theorem encodeUnaryCount_injective :
    Function.Injective encodeUnaryCount := by
  intro first second h
  have hlength := congrArg List.length h
  simpa [encodeUnaryCount] using hlength

/-- The public unary-count word, with each Γ′ symbol represented by three
Boolean bits. This is the appropriate count input after public pair
unpacking; no binary-to-unary expansion is assumed. -/
noncomputable abbrev bitizedUnaryCountEncoding : BitEncoding ℕ :=
  bitizedEncoding encodeUnaryCount encodeUnaryCount_injective

def rawFormulaPairStatementWord
    (fields : ℕ × List Alphabet) : List Alphabet :=
  encodePair encodeUnaryCount id fields

noncomputable def rawFormulaPairWitness :
    Turing.TM2ComputableInPolyTime
      (prodBitEncoding bitizedUnaryCountEncoding
        alphabetWordBitEncoding).encode
      alphabetWordBitEncoding.encode
      rawFormulaPairStatementWord where
  tm := RecoveryPairMachine.pairWitness.tm
  inputAlphabet := RecoveryPairMachine.pairWitness.inputAlphabet
  outputAlphabet := RecoveryPairMachine.pairWitness.outputAlphabet
  time := RecoveryPairMachine.pairWitness.time
  outputsFun fields := by
    rcases fields with ⟨count, tableWord⟩
    have h := RecoveryPairMachine.pairWitness.outputsFun
      (encodeUnaryCount count, tableWord)
    have hword :
        encodePair id id (encodeUnaryCount count, tableWord) =
          rawFormulaPairStatementWord (count, tableWord) := by
      simp [rawFormulaPairStatementWord, encodePair]
    simp only [id_eq] at h
    rw [hword] at h
    simpa [rawFormulaPairStatementWord,
      bitizedUnaryCountEncoding, bitizedEncoding_encode,
      alphabetWordBitEncoding, prodBitEncoding_encode] using h

theorem rawFormulaPair_outputSize :
    PolynomialOutputSize
      (prodBitEncoding bitizedUnaryCountEncoding
        alphabetWordBitEncoding)
      alphabetWordBitEncoding rawFormulaPairStatementWord := by
  refine ⟨9, 1, ?_⟩
  intro fields
  have hpair := encodePair_length encodeUnaryCount id fields
  simp only [rawFormulaPairStatementWord,
    alphabetWordBitEncoding_size, prodBitEncoding_size,
    bitizedUnaryCountEncoding, bitizedEncoding_size, pow_one]
  simp only [id_eq] at hpair ⊢
  omega

noncomputable def rawFormulaPairProgram :
    Program (ℕ × List Alphabet) (List Alphabet)
      (prodBitEncoding bitizedUnaryCountEncoding
        alphabetWordBitEncoding)
      alphabetWordBitEncoding where
  run := rawFormulaPairStatementWord
  outputSize := rawFormulaPair_outputSize
  polytime := ⟨rawFormulaPairWitness⟩

/-- Serialize an unmodified numeric clause table into the exact public
three-CNF word, retaining the supplied unary variable count. Unlike
the exactification writer below, this performs no clause padding. -/
noncomputable def rawFormulaSerializerProgram :
    Program (ℕ × List (List (ℕ × Bool))) (List Alphabet)
      (prodBitEncoding bitizedUnaryCountEncoding
        (listBitEncoding (listBitEncoding
          rawLiteralBitEncoding)))
      alphabetWordBitEncoding :=
  (rawFormulaPairProgram.comp
    ((Program.identity bitizedUnaryCountEncoding).parallel
      rawClauseTableSerializerProgram)).transport
    (fun fields => encodePair encodeUnaryCount
      (encodeList (encodeList rawLiteralStatementWord)) fields)
    (by intro fields; rcases fields with ⟨count, clauses⟩; rfl)

/-- `rawFormulaSerializerProgram` computes `encodePair`. -/
@[simp] theorem rawFormulaSerializerProgram_run
    (count : ℕ) (clauses : List (List (ℕ × Bool))) :
    rawFormulaSerializerProgram.run (count, clauses) =
      encodePair encodeUnaryCount
        (encodeList (encodeList rawLiteralStatementWord))
        (count, clauses) := rfl

/-- Checked formula writer for the normal branch, starting from a bitized
public unary count and a canonical bit-framed numeric clause table. -/
noncomputable def paddedRawFormulaSerializerProgram :
    Program (ℕ × List (List (ℕ × Bool))) (List Alphabet)
      (prodBitEncoding bitizedUnaryCountEncoding
        (listBitEncoding (listBitEncoding
          rawLiteralBitEncoding)))
      alphabetWordBitEncoding :=
  (rawFormulaPairProgram.comp
    ((Program.identity bitizedUnaryCountEncoding).parallel
      paddedRawClauseTableSerializerProgram)).transport
    (fun fields => encodePair encodeUnaryCount
      (encodeList (encodeList rawLiteralStatementWord))
      (fields.1, fields.2.map padRawClause))
    (by intro fields; rcases fields with ⟨count, clauses⟩; rfl)

/-- `paddedRawFormulaSerializerProgram` computes `encodePair`. -/
@[simp] theorem paddedRawFormulaSerializerProgram_run
    (count : ℕ) (clauses : List (List (ℕ × Bool))) :
    paddedRawFormulaSerializerProgram.run (count, clauses) =
      encodePair encodeUnaryCount
        (encodeList (encodeList rawLiteralStatementWord))
        (count, clauses.map padRawClause) := rfl

end SymPlGH.Problem.ThreeCNF
