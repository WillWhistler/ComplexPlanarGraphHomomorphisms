module

public import SymPlGH.Problem.Planar.PlanarPottsVertexCornerNumericTables
public import SymPlGH.Problem.Planar.PlanarPottsTwoCornerFieldsProgram
public import SymPlGH.Bridge.Challenge.ChallengeAlphabetDecodeMachine

/-!
# Source-paid public writer for a same-face vertex join

Two framed binary corner indices and the two framed old map tables
produce the exact official public word of the joined plane map. The
rotation row is updated by two physically selected values and two
framed-list set operations; the pairing row is retained literally.
-/

@[expose] public section

namespace SymPlGH.Problem.Potts

open SymPlGH.Statement
open SymPlGH.Bridge
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

abbrev PlanarPottsVertexCornerWordProgram.N := natBitEncoding
open PlanarPottsVertexCornerWordProgram
abbrev PlanarPottsVertexCornerWordProgram.NL := listBitEncoding N
abbrev PlanarPottsVertexCornerWordProgram.Rows := prodBitEncoding NL NL
abbrev PlanarPottsVertexCornerWordProgram.Sites := prodBitEncoding N N
abbrev PlanarPottsVertexCornerWordProgram.Input := prodBitEncoding Sites Rows
abbrev PlanarPottsVertexCornerWordProgram.Fields := prodBitEncoding N NL
private abbrev B := alphabetWordBitEncoding

noncomputable def PlanarPottsVertexCornerWordProgram.sitesField :
    Program ((ℕ × ℕ) × (List ℕ × List ℕ)) (ℕ × ℕ)
      Input Sites :=
  projectFirst Sites Rows

noncomputable def PlanarPottsVertexCornerWordProgram.firstField :
    Program ((ℕ × ℕ) × (List ℕ × List ℕ)) ℕ Input N :=
  (projectFirst N N).comp sitesField

noncomputable def PlanarPottsVertexCornerWordProgram.secondField :
    Program ((ℕ × ℕ) × (List ℕ × List ℕ)) ℕ Input N :=
  (projectSecond N N).comp sitesField

noncomputable def PlanarPottsVertexCornerWordProgram.tablesField :
    Program ((ℕ × ℕ) × (List ℕ × List ℕ))
      (List ℕ × List ℕ) Input Rows :=
  projectSecond Sites Rows

noncomputable def PlanarPottsVertexCornerWordProgram.rotationField :
    Program ((ℕ × ℕ) × (List ℕ × List ℕ)) (List ℕ) Input NL :=
  (projectFirst NL NL).comp tablesField

noncomputable def PlanarPottsVertexCornerWordProgram.pairingField :
    Program ((ℕ × ℕ) × (List ℕ × List ℕ)) (List ℕ) Input NL :=
  (projectSecond NL NL).comp tablesField

noncomputable def PlanarPottsVertexCornerWordProgram.firstSuccessorField :
    Program ((ℕ × ℕ) × (List ℕ × List ℕ)) ℕ Input N :=
  (selectFramedListGetD N 0).comp (firstField.fanout rotationField)

noncomputable def PlanarPottsVertexCornerWordProgram.secondSuccessorField :
    Program ((ℕ × ℕ) × (List ℕ × List ℕ)) ℕ Input N :=
  (selectFramedListGetD N 0).comp (secondField.fanout rotationField)

noncomputable def firstChangedRotation :
    Program ((ℕ × ℕ) × (List ℕ × List ℕ)) (List ℕ) Input NL :=
  (setFramedList N).comp
    ((firstField.fanout secondSuccessorField).fanout rotationField)

noncomputable def changedRotation :
    Program ((ℕ × ℕ) × (List ℕ × List ℕ)) (List ℕ) Input NL :=
  (setFramedList N).comp
    ((secondField.fanout firstSuccessorField).fanout
      firstChangedRotation)

/-- Standard TM2 retaining the two separate updated numeric rows. -/
noncomputable def joinVertexTables :
    Program ((ℕ × ℕ) × (List ℕ × List ℕ))
      (List ℕ × List ℕ) Input Rows :=
  changedRotation.fanout pairingField

/-- The program computes the joined vertex numeric tables. -/
@[simp] theorem joinVertexTables_run
    (first second : ℕ) (tables : List ℕ × List ℕ) :
    joinVertexTables.run ((first, second), tables) =
      joinVertexNumericTables first second tables := by
  rcases tables with ⟨rotation, pairing⟩
  rfl

noncomputable def PlanarPottsVertexCornerWordProgram.oldCountField :
    Program ((ℕ × ℕ) × (List ℕ × List ℕ)) ℕ Input N :=
  (lengthFramedList N).comp rotationField

noncomputable def wholeTableField :
    Program ((ℕ × ℕ) × (List ℕ × List ℕ)) (List ℕ) Input NL :=
  (appendFramedList N).comp joinVertexTables

/-- The numeric count and combined table field for the public
statement-alphabet serializer. -/
noncomputable def joinVertexFields :
    Program ((ℕ × ℕ) × (List ℕ × List ℕ))
      (ℕ × List ℕ) Input Fields :=
  oldCountField.fanout wholeTableField

/-- The join fields program writes the joined tables. -/
@[simp] theorem joinVertexFields_run
    (first second : ℕ) (tables : List ℕ × List ℕ) :
    joinVertexFields.run ((first, second), tables) =
      (tables.1.length,
        (joinVertexNumericTables first second tables).1 ++
          (joinVertexNumericTables first second tables).2) := by
  rcases tables with ⟨rotation, pairing⟩
  rfl

end SymPlGH.Problem.Potts
