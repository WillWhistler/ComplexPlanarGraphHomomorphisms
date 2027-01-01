module

public import SymPlGH.Source.Numeric.NumericFaceGaugeVariableIdsProgram
public import SymPlGH.Complexity.Structured.RetainedWordRow

/-!
# Reindex signed physical charge words by template position

Physical word printers name vertices by their canonical representative
dart IDs. Signed-gate templates are stored in the representative list's
order. Each letter is therefore converted to its list position before
the word is passed to the packet compiler.
-/

@[expose] public section

namespace SymPlGH.Source

open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

abbrev NumericPhysicalSignedWordReindexProgram.N := natBitEncoding
open NumericPhysicalSignedWordReindexProgram
abbrev NumericPhysicalSignedWordReindexProgram.B := boolBitEncoding
abbrev NumericPhysicalSignedWordReindexProgram.LN := listBitEncoding N
abbrev NumericPhysicalSignedWordReindexProgram.Letter := prodBitEncoding N B
abbrev NumericPhysicalSignedWordReindexProgram.Word := listBitEncoding Letter
abbrev NumericPhysicalSignedWordReindexProgram.ClientEncoding := prodBitEncoding LN Letter

/-- Replace one representative dart ID by its template-list index,
retaining the inversion flag. -/
noncomputable def numericPhysicalSignedLetterReindexProgram :
    Program (List ℕ × (ℕ × Bool)) (ℕ × Bool)
      ClientEncoding Letter := by
  let vertices : Program _ _ ClientEncoding LN :=
    projectFirst LN Letter
  let letter : Program _ _ ClientEncoding Letter :=
    projectSecond LN Letter
  let vertexId : Program _ _ ClientEncoding N :=
    (projectFirst N B).comp letter
  let inverse : Program _ _ ClientEncoding B :=
    (projectSecond N B).comp letter
  let index : Program _ _ ClientEncoding N :=
    numericFaceGaugeFaceIdProgram.comp
      (vertexId.fanout vertices)
  exact index.fanout inverse

/-- Running `numericPhysicalSignedLetterReindexProgram` on `(vertices, letter)` returns
    `(vertices.idxOf letter.1, letter.2)`. -/
@[simp] theorem numericPhysicalSignedLetterReindexProgram_run
    (vertices : List ℕ) (letter : ℕ × Bool) :
    numericPhysicalSignedLetterReindexProgram.run
      (vertices, letter) =
      (vertices.idxOf letter.1, letter.2) :=
  rfl

/-- Reindex every signed letter against the physically printed
canonical vertex-representative list. -/
noncomputable def numericPhysicalSignedWordReindexProgram :
    Program (List ℕ × List (ℕ × Bool))
      (List (ℕ × Bool))
      (prodBitEncoding LN Word) Word :=
  retainedWordRow numericPhysicalSignedLetterReindexProgram

/-- The reindex program replaces each letter by its position among the vertices and keeps the sign. -/
@[simp] theorem numericPhysicalSignedWordReindexProgram_run
    (vertices : List ℕ)
    (word : List (ℕ × Bool)) :
    numericPhysicalSignedWordReindexProgram.run
      (vertices, word) =
      word.map (fun letter =>
        (vertices.idxOf letter.1, letter.2)) := by
  simp [numericPhysicalSignedWordReindexProgram]

end SymPlGH.Source
