module

public import SymPlGH.Problem.Planar.PlanarPottsPendantNumericTables
public import SymPlGH.Complexity.Structured.FramedListSet
public import SymPlGH.Complexity.Structured.FramedListSelect
public import SymPlGH.Complexity.Structured.FramedListLength
public import SymPlGH.Complexity.Structured.FramedListAppend
public import SymPlGH.Complexity.Structured.FramedListSingleton
public import SymPlGH.Complexity.Structured.Natural
public import SymPlGH.Complexity.Structured.ProductRouting

/-!
# Physical framed-field writer for a pendant plane-map edge

This is a literal standard-TM2 composition. It gets the old dart count
from the framed rotation-row length, reads one old successor, replaces
one rotation entry, appends the two fresh entries to both tables, and
returns the updated count plus concatenated tables. The indexed site is
a canonical binary natural; out-of-range sites are handled by the total
list primitives, although the certified comparison uses a true dart.
-/

@[expose] public section

namespace SymPlGH.Problem.Potts

open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

abbrev PlanarPottsPendantFieldsProgram.N := natBitEncoding
open PlanarPottsPendantFieldsProgram
abbrev PlanarPottsPendantFieldsProgram.NL := listBitEncoding N
abbrev PlanarPottsPendantFieldsProgram.Rows := prodBitEncoding NL NL
abbrev PlanarPottsPendantFieldsProgram.Input := prodBitEncoding N Rows
abbrev PlanarPottsPendantFieldsProgram.Fields := prodBitEncoding N NL

/-- Wrap two binary naturals as a two-element framed list. -/
noncomputable def twoNaturalEntries :
    Program (ℕ × ℕ) (List ℕ)
      (prodBitEncoding N N) NL :=
  (appendFramedList N).comp
    ((singletonFramedList N).parallel (singletonFramedList N))

/-- The two-entry program lists both numbers. -/
@[simp] theorem twoNaturalEntries_run (first second : ℕ) :
    twoNaturalEntries.run (first, second) = [first, second] := rfl

noncomputable def PlanarPottsPendantFieldsProgram.siteField :
    Program (ℕ × (List ℕ × List ℕ)) ℕ Input N :=
  projectFirst N Rows

noncomputable def PlanarPottsPendantFieldsProgram.tablesField :
    Program (ℕ × (List ℕ × List ℕ)) (List ℕ × List ℕ)
      Input Rows :=
  projectSecond N Rows

noncomputable def PlanarPottsPendantFieldsProgram.rotationField :
    Program (ℕ × (List ℕ × List ℕ)) (List ℕ) Input NL :=
  (projectFirst NL NL).comp tablesField

noncomputable def PlanarPottsPendantFieldsProgram.pairingField :
    Program (ℕ × (List ℕ × List ℕ)) (List ℕ) Input NL :=
  (projectSecond NL NL).comp tablesField

noncomputable def PlanarPottsPendantFieldsProgram.oldCountField :
    Program (ℕ × (List ℕ × List ℕ)) ℕ Input N :=
  (lengthFramedList N).comp rotationField

noncomputable def PlanarPottsPendantFieldsProgram.nextCountField :
    Program (ℕ × (List ℕ × List ℕ)) ℕ Input N :=
  successor.comp oldCountField

noncomputable def PlanarPottsPendantFieldsProgram.newCountField :
    Program (ℕ × (List ℕ × List ℕ)) ℕ Input N :=
  successor.comp nextCountField

noncomputable def oldSuccessorField :
    Program (ℕ × (List ℕ × List ℕ)) ℕ Input N :=
  (selectFramedListGetD N 0).comp
    (siteField.fanout rotationField)

noncomputable def PlanarPottsPendantFieldsProgram.changedRotationField :
    Program (ℕ × (List ℕ × List ℕ)) (List ℕ) Input NL :=
  (setFramedList N).comp
    ((siteField.fanout oldCountField).fanout rotationField)

noncomputable def PlanarPottsPendantFieldsProgram.rotationSuffixField :
    Program (ℕ × (List ℕ × List ℕ)) (List ℕ) Input NL :=
  twoNaturalEntries.comp
    (oldSuccessorField.fanout nextCountField)

noncomputable def PlanarPottsPendantFieldsProgram.pairingSuffixField :
    Program (ℕ × (List ℕ × List ℕ)) (List ℕ) Input NL :=
  twoNaturalEntries.comp
    (nextCountField.fanout oldCountField)

noncomputable def PlanarPottsPendantFieldsProgram.newRotationField :
    Program (ℕ × (List ℕ × List ℕ)) (List ℕ) Input NL :=
  (appendFramedList N).comp
    (changedRotationField.fanout rotationSuffixField)

noncomputable def PlanarPottsPendantFieldsProgram.newPairingField :
    Program (ℕ × (List ℕ × List ℕ)) (List ℕ) Input NL :=
  (appendFramedList N).comp
    (pairingField.fanout pairingSuffixField)

/-- Retain the two enlarged rows separately for subsequent physical map
operations, rather than serializing them immediately. -/
noncomputable def pendantTables :
    Program (ℕ × (List ℕ × List ℕ)) (List ℕ × List ℕ)
      Input Rows :=
  newRotationField.fanout newPairingField

/-- The pendant tables program writes the pendant numeric tables. -/
@[simp]
theorem pendantTables_run (site : ℕ)
    (tables : List ℕ × List ℕ) :
    pendantTables.run (site, tables) =
      pendantNumericTables site tables := by
  rcases tables with ⟨rotation, pairing⟩
  rfl

noncomputable def PlanarPottsPendantFieldsProgram.newWholeTableField :
    Program (ℕ × (List ℕ × List ℕ)) (List ℕ) Input NL :=
  (appendFramedList N).comp
    (newRotationField.fanout newPairingField)

/-- Total canonical framed-field program for the enlarged map. -/
noncomputable def pendantFields :
    Program (ℕ × (List ℕ × List ℕ)) (ℕ × List ℕ)
      Input Fields :=
  newCountField.fanout newWholeTableField

/-- Semantic total field operation matching the physical program. -/
def pendantNumericFields (site : ℕ) (tables : List ℕ × List ℕ) :
    ℕ × List ℕ :=
  let changed := pendantNumericTables site tables
  (tables.1.length + 2, changed.1 ++ changed.2)

/-- The pendant fields program writes the pendant numeric fields. -/
@[simp] theorem pendantFields_run
    (site : ℕ) (rotation pairing : List ℕ) :
    pendantFields.run (site, (rotation, pairing)) =
      pendantNumericFields site (rotation, pairing) := by
  rfl

end SymPlGH.Problem.Potts
