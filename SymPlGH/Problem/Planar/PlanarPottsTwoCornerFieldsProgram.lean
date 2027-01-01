module

public import SymPlGH.Problem.Planar.PlanarPottsTwoCornerNumericTables
public import SymPlGH.Problem.Planar.PlanarPottsPendantFieldsProgram

/-!
# Physical framed fields for a two-corner map edge

This standard TM2 composition reads the rotation-row length, selects
both old successors, changes two row entries, appends the two fresh
rotation and pairing entries, and returns the complete public fields.
The two site indices are physically framed binary naturals. Correctness
for certified distinct sites is an exact output equality.
-/

@[expose] public section

namespace SymPlGH.Problem.Potts

open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

abbrev PlanarPottsTwoCornerFieldsProgram.N := natBitEncoding
open PlanarPottsTwoCornerFieldsProgram
abbrev PlanarPottsTwoCornerFieldsProgram.NL := listBitEncoding N
abbrev PlanarPottsTwoCornerFieldsProgram.Rows := prodBitEncoding NL NL
abbrev PlanarPottsTwoCornerFieldsProgram.Sites := prodBitEncoding N N
abbrev PlanarPottsTwoCornerFieldsProgram.Input := prodBitEncoding Sites Rows
abbrev PlanarPottsTwoCornerFieldsProgram.Fields := prodBitEncoding N NL

noncomputable def PlanarPottsTwoCornerFieldsProgram.sitesField :
    Program ((ℕ × ℕ) × (List ℕ × List ℕ)) (ℕ × ℕ)
      Input Sites :=
  projectFirst Sites Rows

noncomputable def PlanarPottsTwoCornerFieldsProgram.firstField :
    Program ((ℕ × ℕ) × (List ℕ × List ℕ)) ℕ Input N :=
  (projectFirst N N).comp sitesField

noncomputable def PlanarPottsTwoCornerFieldsProgram.secondField :
    Program ((ℕ × ℕ) × (List ℕ × List ℕ)) ℕ Input N :=
  (projectSecond N N).comp sitesField

noncomputable def PlanarPottsTwoCornerFieldsProgram.tablesField :
    Program ((ℕ × ℕ) × (List ℕ × List ℕ)) (List ℕ × List ℕ)
      Input Rows :=
  projectSecond Sites Rows

noncomputable def PlanarPottsTwoCornerFieldsProgram.rotationField :
    Program ((ℕ × ℕ) × (List ℕ × List ℕ)) (List ℕ) Input NL :=
  (projectFirst NL NL).comp tablesField

noncomputable def PlanarPottsTwoCornerFieldsProgram.pairingField :
    Program ((ℕ × ℕ) × (List ℕ × List ℕ)) (List ℕ) Input NL :=
  (projectSecond NL NL).comp tablesField

noncomputable def PlanarPottsTwoCornerFieldsProgram.oldCountField :
    Program ((ℕ × ℕ) × (List ℕ × List ℕ)) ℕ Input N :=
  (lengthFramedList N).comp rotationField

noncomputable def PlanarPottsTwoCornerFieldsProgram.nextCountField :
    Program ((ℕ × ℕ) × (List ℕ × List ℕ)) ℕ Input N :=
  successor.comp oldCountField

noncomputable def PlanarPottsTwoCornerFieldsProgram.newCountField :
    Program ((ℕ × ℕ) × (List ℕ × List ℕ)) ℕ Input N :=
  successor.comp nextCountField

noncomputable def PlanarPottsTwoCornerFieldsProgram.firstSuccessorField :
    Program ((ℕ × ℕ) × (List ℕ × List ℕ)) ℕ Input N :=
  (selectFramedListGetD N 0).comp (firstField.fanout rotationField)

noncomputable def PlanarPottsTwoCornerFieldsProgram.secondSuccessorField :
    Program ((ℕ × ℕ) × (List ℕ × List ℕ)) ℕ Input N :=
  (selectFramedListGetD N 0).comp (secondField.fanout rotationField)

noncomputable def firstChangedRotationField :
    Program ((ℕ × ℕ) × (List ℕ × List ℕ)) (List ℕ) Input NL :=
  (setFramedList N).comp
    ((firstField.fanout oldCountField).fanout rotationField)

noncomputable def PlanarPottsTwoCornerFieldsProgram.changedRotationField :
    Program ((ℕ × ℕ) × (List ℕ × List ℕ)) (List ℕ) Input NL :=
  (setFramedList N).comp
    ((secondField.fanout nextCountField).fanout
      firstChangedRotationField)

noncomputable def PlanarPottsTwoCornerFieldsProgram.rotationSuffixField :
    Program ((ℕ × ℕ) × (List ℕ × List ℕ)) (List ℕ) Input NL :=
  twoNaturalEntries.comp
    (firstSuccessorField.fanout secondSuccessorField)

noncomputable def PlanarPottsTwoCornerFieldsProgram.pairingSuffixField :
    Program ((ℕ × ℕ) × (List ℕ × List ℕ)) (List ℕ) Input NL :=
  twoNaturalEntries.comp
    (nextCountField.fanout oldCountField)

noncomputable def PlanarPottsTwoCornerFieldsProgram.newRotationField :
    Program ((ℕ × ℕ) × (List ℕ × List ℕ)) (List ℕ) Input NL :=
  (appendFramedList N).comp
    (changedRotationField.fanout rotationSuffixField)

noncomputable def PlanarPottsTwoCornerFieldsProgram.newPairingField :
    Program ((ℕ × ℕ) × (List ℕ × List ℕ)) (List ℕ) Input NL :=
  (appendFramedList N).comp
    (pairingField.fanout pairingSuffixField)

noncomputable def PlanarPottsTwoCornerFieldsProgram.newWholeTableField :
    Program ((ℕ × ℕ) × (List ℕ × List ℕ)) (List ℕ) Input NL :=
  (appendFramedList N).comp
    (newRotationField.fanout newPairingField)

/-- Standard TM2 producing the numeric count and concatenated tables. -/
noncomputable def twoCornerFields :
    Program ((ℕ × ℕ) × (List ℕ × List ℕ)) (ℕ × List ℕ)
      Input Fields :=
  newCountField.fanout newWholeTableField

/-- Total semantic function computed by the physical field program. -/
def twoCornerNumericFields (first second : ℕ)
    (tables : List ℕ × List ℕ) : ℕ × List ℕ :=
  let changed := twoCornerNumericTables first second tables
  (tables.1.length + 2, changed.1 ++ changed.2)

/-- The program computes the two-corner numeric fields. -/
@[simp]
theorem twoCornerFields_run (first second : ℕ)
    (rotation pairing : List ℕ) :
    twoCornerFields.run ((first, second), (rotation, pairing)) =
      twoCornerNumericFields first second (rotation, pairing) := by
  rfl

end SymPlGH.Problem.Potts
