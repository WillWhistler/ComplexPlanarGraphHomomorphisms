module

public import SymPlGH.Problem.Counting.CountingExactThreeRawCNF
public import SymPlGH.Complexity.Structured.FramedListPadThree

/-!
# Standard-bit realization of exact-three raw clause padding

The raw semantic operation is implemented on canonical Boolean framed
lists by the generic opaque row machine. Mapping that machine over a
framed clause table is also polynomial time. The public Γ′ formula-word
conversion and its empty-clause contradiction branch are separate.
-/

@[expose] public section

namespace SymPlGH.Problem

open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

namespace ThreeCNF

/-- Canonical bit encoding of a raw numeric literal. -/
def rawLiteralBitEncoding : BitEncoding (ℕ × Bool) :=
  prodBitEncoding natBitEncoding boolBitEncoding

/-- Padding a raw clause pads it to three values. -/
@[simp] theorem padRawClause_eq_padThreeValues
    (clause : List (ℕ × Bool)) :
    padRawClause clause = padThreeValues clause := by
  rcases clause with _ | ⟨a, rest⟩
  · rfl
  rcases rest with _ | ⟨b, rest⟩
  · rfl
  rcases rest with _ | ⟨c, rest⟩
  · rfl
  rfl

theorem padRawClause_funext :
    padRawClause = (padThreeValues : List (ℕ × Bool) → List (ℕ × Bool)) :=
  funext padRawClause_eq_padThreeValues

/-- The exact raw clause operation has a standard two-tape machine and
a bundled polynomial encoded-output bound. -/
noncomputable def padRawClauseProgram :
    Program (List (ℕ × Bool)) (List (ℕ × Bool))
      (listBitEncoding rawLiteralBitEncoding)
      (listBitEncoding rawLiteralBitEncoding) :=
  (padThreeFramedList rawLiteralBitEncoding).transport
    padRawClause (by intro clause; exact
      (padRawClause_eq_padThreeValues clause).symm)

/-- `padRawClauseProgram` computes `padRawClause`. -/
@[simp] theorem padRawClauseProgram_run
    (clause : List (ℕ × Bool)) :
    padRawClauseProgram.run clause = padRawClause clause := rfl

/-- Map the checked raw-row machine over a canonical framed table. -/
noncomputable def padRawClauseTableProgram :
    Program (List (List (ℕ × Bool)))
      (List (List (ℕ × Bool)))
      (listBitEncoding (listBitEncoding rawLiteralBitEncoding))
      (listBitEncoding (listBitEncoding rawLiteralBitEncoding)) :=
  (mapPadThreeFramedLists rawLiteralBitEncoding).transport
    (fun clauses => clauses.map padRawClause)
    (by
      intro clauses
      simp only [mapPadThreeFramedLists_run,
        padRawClause_funext])

/-- The padding program pads each clause. -/
@[simp] theorem padRawClauseTableProgram_run
    (clauses : List (List (ℕ × Bool))) :
    padRawClauseTableProgram.run clauses =
      clauses.map padRawClause := rfl

end ThreeCNF
end SymPlGH.Problem
