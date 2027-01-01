module

public import SymPlGH.Problem.Planar.PlanarPottsDisjointSumNumericTables
public import SymPlGH.Complexity.Structured.FramedListAppend
public import SymPlGH.Complexity.Structured.FramedListLength

/-!
# Source-paid numeric tables for disjoint plane maps

The physical program reads two pairs of framed successor rows,
computes the left dart count from its rotation row, shifts both right
rows by that count, and appends the two corresponding rows. This is
the first stage of an official first-attachment word writer.
-/

@[expose] public section

namespace SymPlGH.Problem.Potts

open SymPlGH.Complexity.Structured

abbrev PlanarPottsDisjointSumTablesProgram.N := natBitEncoding
open PlanarPottsDisjointSumTablesProgram
abbrev PlanarPottsDisjointSumTablesProgram.NL := listBitEncoding N
abbrev PlanarPottsDisjointSumTablesProgram.Rows := prodBitEncoding NL NL
abbrev PlanarPottsDisjointSumTablesProgram.Both := prodBitEncoding Rows Rows

noncomputable def PlanarPottsDisjointSumTablesProgram.leftRows :
    Program ((List ℕ × List ℕ) × (List ℕ × List ℕ))
      (List ℕ × List ℕ) Both Rows :=
  projectFirst Rows Rows

noncomputable def PlanarPottsDisjointSumTablesProgram.rightRows :
    Program ((List ℕ × List ℕ) × (List ℕ × List ℕ))
      (List ℕ × List ℕ) Both Rows :=
  projectSecond Rows Rows

noncomputable def leftRotation :
    Program ((List ℕ × List ℕ) × (List ℕ × List ℕ))
      (List ℕ) Both NL :=
  (projectFirst NL NL).comp leftRows

noncomputable def leftPairing :
    Program ((List ℕ × List ℕ) × (List ℕ × List ℕ))
      (List ℕ) Both NL :=
  (projectSecond NL NL).comp leftRows

noncomputable def rightRotation :
    Program ((List ℕ × List ℕ) × (List ℕ × List ℕ))
      (List ℕ) Both NL :=
  (projectFirst NL NL).comp rightRows

noncomputable def rightPairing :
    Program ((List ℕ × List ℕ) × (List ℕ × List ℕ))
      (List ℕ) Both NL :=
  (projectSecond NL NL).comp rightRows

noncomputable def PlanarPottsDisjointSumTablesProgram.leftCount :
    Program ((List ℕ × List ℕ) × (List ℕ × List ℕ))
      ℕ Both N :=
  (lengthFramedList N).comp leftRotation

noncomputable def shiftedRightRotation :
    Program ((List ℕ × List ℕ) × (List ℕ × List ℕ))
      (List ℕ) Both NL :=
  addOffset.comp (leftCount.fanout rightRotation)

noncomputable def shiftedRightPairing :
    Program ((List ℕ × List ℕ) × (List ℕ × List ℕ))
      (List ℕ) Both NL :=
  addOffset.comp (leftCount.fanout rightPairing)

/-- The complete numeric disjoint-sum tables are printed by one
standard polynomial-time bit program. -/
noncomputable def disjointSumTablesProgram :
    Program ((List ℕ × List ℕ) × (List ℕ × List ℕ))
      (List ℕ × List ℕ) Both Rows :=
  ((appendFramedList N).comp
    (leftRotation.fanout shiftedRightRotation)).fanout
    ((appendFramedList N).comp
      (leftPairing.fanout shiftedRightPairing))

/-- The program computes the disjoint sum of numeric tables. -/
@[simp] theorem disjointSumTablesProgram_run
    (left right : List ℕ × List ℕ) :
    disjointSumTablesProgram.run (left, right) =
      disjointSumNumericTables left right := by
  rcases left with ⟨leftRotation, leftPairing⟩
  rcases right with ⟨rightRotation, rightPairing⟩
  rfl

end SymPlGH.Problem.Potts
