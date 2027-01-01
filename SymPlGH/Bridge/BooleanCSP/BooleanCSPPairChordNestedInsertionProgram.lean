module

public import SymPlGH.Bridge.BooleanCSP.BooleanCSPPairChordFramedEditProgram

/-!
# Costed insertion into one numbered variable row

The program selects an existing framed row, inserts a fresh occurrence
ID after a supplied position, and replaces that row. Its loops visit
the physically encoded row frames; row and position numbers control
only comparisons and bounded arithmetic.
-/

@[expose] public section

namespace SymPlGH.Bridge
open SymPlGH.Complexity.Structured

abbrev BooleanCSPPairChordNestedInsertionProgram.N := natBitEncoding
open BooleanCSPPairChordNestedInsertionProgram
abbrev BooleanCSPPairChordNestedInsertionProgram.L := listBitEncoding N
abbrev BooleanCSPPairChordNestedInsertionProgram.LL := listBitEncoding L
abbrev BooleanCSPPairChordNestedInsertionProgram.Control := prodBitEncoding N (prodBitEncoding N (prodBitEncoding N LL))

/-- The program inserting an entry after a position in one numbered row. -/
noncomputable def nestedInsertAfterProgram :
    Program (ℕ × (ℕ × (ℕ × List (List ℕ))))
      (List (List ℕ)) Control LL := by
  let I := Control
  let tail₁ : Program _ (ℕ × (ℕ × List (List ℕ))) I
      (prodBitEncoding N (prodBitEncoding N LL)) :=
    projectSecond N (prodBitEncoding N (prodBitEncoding N LL))
  let tail₂ : Program _ (ℕ × List (List ℕ)) I
      (prodBitEncoding N LL) :=
    (projectSecond N (prodBitEncoding N LL)).comp tail₁
  let rowIndex : Program _ ℕ I N :=
    projectFirst N (prodBitEncoding N (prodBitEncoding N LL))
  let portIndex : Program _ ℕ I N :=
    (projectFirst N (prodBitEncoding N LL)).comp tail₁
  let newId : Program _ ℕ I N :=
    (projectFirst N LL).comp tail₂
  let rows : Program _ (List (List ℕ)) I LL :=
    (projectSecond N LL).comp tail₂
  let oldRow := (selectFramedListGetD L []).comp
    (rowIndex.fanout rows)
  let newRow := (framedInsertAtProgram N).comp
    ((successor.comp portIndex).fanout (newId.fanout oldRow))
  exact (framedReplaceAtProgram L).comp
    (rowIndex.fanout (newRow.fanout rows))

/-- The nested insertion program inserts the new identifier into the given row after the given
    port. -/
@[simp] theorem nestedInsertAfterProgram_run
    (rowIndex portIndex newId : ℕ) (rows : List (List ℕ)) :
    nestedInsertAfterProgram.run
      (rowIndex, (portIndex, (newId, rows))) =
    rows.take rowIndex ++
      [(rows[rowIndex]?.getD []).take (portIndex + 1) ++
        [newId] ++ (rows[rowIndex]?.getD []).drop (portIndex + 1)] ++
      rows.drop (rowIndex + 1) := by
  simp [nestedInsertAfterProgram]

end SymPlGH.Bridge
