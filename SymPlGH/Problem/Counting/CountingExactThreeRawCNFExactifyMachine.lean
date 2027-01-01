module

public import SymPlGH.Problem.Counting.CountingExactThreeRawCNFDeserializer
public import SymPlGH.Complexity.Structured.FramedListFilter
public import SymPlGH.Complexity.Structured.FramedListLength
public import SymPlGH.Complexity.Structured.Conditional

/-!
# Total public exact-three normalization machine

The public input parser, row padding, and public output serializer are
combined with a physical empty-clause test. The test filters empty framed
rows, then checks whether the filtered table has positive length. This
supplies the contradiction branch required by `rawExactCNFWord`.
-/

@[expose] public section

namespace SymPlGH.Problem.ThreeCNF

open SymPlGH.Statement
open SymPlGH.Bridge
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

abbrev RawLiteralBits := rawLiteralBitEncoding
abbrev RawClauseBits := listBitEncoding RawLiteralBits
abbrev RawTableBits := listBitEncoding RawClauseBits

/-- Physical zero-length test for a canonically framed clause. -/
noncomputable def emptyRawClauseProgram :
    Program (List (ℕ × Bool)) Bool
      RawClauseBits boolBitEncoding :=
  equal.comp
    ((lengthFramedList RawLiteralBits).fanout
      (constant RawClauseBits natBitEncoding 0))

/-- The empty clause test checks whether a clause is empty. -/
@[simp] theorem emptyRawClauseProgram_run
    (clause : List (ℕ × Bool)) :
    emptyRawClauseProgram.run clause = decide (clause = []) := by
  simp [emptyRawClauseProgram, List.length_eq_zero_iff]

/-- Filter physically empty rows and test whether a survivor exists. -/
noncomputable def hasEmptyRawClauseProgram :
    Program (List (List (ℕ × Bool))) Bool
      RawTableBits boolBitEncoding := by
  let emptyRows : Program (List (List (ℕ × Bool)))
      (List (List (ℕ × Bool))) RawTableBits RawTableBits :=
    filterFramedList emptyRawClauseProgram
  let survivorCount : Program (List (List (ℕ × Bool))) ℕ
      RawTableBits natBitEncoding :=
    (lengthFramedList RawClauseBits).comp emptyRows
  let positive : Program (List (List (ℕ × Bool))) Bool
      RawTableBits boolBitEncoding :=
    lessThan.comp
      ((constant RawTableBits natBitEncoding 0).fanout
        survivorCount)
  exact positive.transport
    (fun clauses => decide ([] ∈ clauses))
    (by
      intro clauses
      dsimp [positive, survivorCount, emptyRows]
      simp only [filterFramedList_run]
      induction clauses with
      | nil => rfl
      | cons clause clauses ih =>
          by_cases h : clause = []
          · subst clause
            simp
          · simp [h])

/-- The empty clause test checks whether some clause is empty. -/
@[simp] theorem hasEmptyRawClauseProgram_run
    (clauses : List (List (ℕ × Bool))) :
    hasEmptyRawClauseProgram.run clauses =
      decide ([] ∈ clauses) := rfl

/-- Total exact-three normalization from parsed public fields. The
count remains in its public unary representation; only the clause table
has been converted to canonical framed numeric bits. -/
noncomputable def rawExactCNFFieldsProgram :
    Program (ℕ × List (List (ℕ × Bool))) (List Alphabet)
      (prodBitEncoding bitizedUnaryCountEncoding RawTableBits)
      alphabetWordBitEncoding := by
  let I := prodBitEncoding bitizedUnaryCountEncoding RawTableBits
  let condition : Program (ℕ × List (List (ℕ × Bool))) Bool
      I boolBitEncoding :=
    hasEmptyRawClauseProgram.comp
      (projectSecond bitizedUnaryCountEncoding RawTableBits)
  let normal : Program (ℕ × List (List (ℕ × Bool)))
      (List Alphabet) I alphabetWordBitEncoding :=
    paddedRawFormulaSerializerProgram
  let contradiction : Program (ℕ × List (List (ℕ × Bool)))
      (List Alphabet) I alphabetWordBitEncoding :=
    constant I alphabetWordBitEncoding exactContradiction.encode
  let selected : Program (ℕ × List (List (ℕ × Bool)))
      (List Alphabet) I alphabetWordBitEncoding :=
    (selectByBool alphabetWordBitEncoding).comp
      (condition.fanout
        (contradiction.fanout normal))
  exact selected.transport
    (fun fields => rawExactCNFWord fields.1 fields.2)
    (by
      intro fields
      rcases fields with ⟨count, clauses⟩
      dsimp [selected, condition, normal, contradiction]
      have hword : rawLiteralStatementWord =
          encodePair encodeNat encodeBool := rfl
      by_cases h : [] ∈ clauses
      · simp [rawExactCNFWord, h]
      · simp [rawExactCNFWord, h, hword])

/-- The program makes the raw clauses exactly three-literal. -/
@[simp] theorem rawExactCNFFieldsProgram_run
    (count : ℕ) (clauses : List (List (ℕ × Bool))) :
    rawExactCNFFieldsProgram.run (count, clauses) =
      rawExactCNFWord count clauses := rfl

/-- Complete checked normalization on the bitized official public
formula word. -/
noncomputable def bitizedRawExactCNFProgram :
    Program (ℕ × List (List (ℕ × Bool))) (List Alphabet)
      bitizedRawFormulaFieldsEncoding alphabetWordBitEncoding :=
  (rawExactCNFFieldsProgram.comp
    bitizedRawFormulaFieldsToCanonical).transport
      (fun fields => rawExactCNFWord fields.1 fields.2)
      (by intro fields; rcases fields with ⟨count, clauses⟩; rfl)

/-- `bitizedRawExactCNFProgram` computes `rawExactCNFWord`. -/
@[simp] theorem bitizedRawExactCNFProgram_run
    (fields : ℕ × List (List (ℕ × Bool))) :
    bitizedRawExactCNFProgram.run fields =
      rawExactCNFWord fields.1 fields.2 := rfl

end SymPlGH.Problem.ThreeCNF
