module

public import SymPlGH.Bridge.Compact.CompactAcceptedStatePhysicalSemantics
public import SymPlGH.Bridge.FieldWitnessPivotStepProgram
public import SymPlGH.Bridge.CoordinateOrderedPivotFoldCorrect
public import SymPlGH.Core.ExactPivotWitnessReduction
public import SymPlGH.Core.ExactPivotCompactBasis
public import SymPlGH.Complexity.Structured.FramedListZipDefault
public import SymPlGH.Complexity.Structured.FramedListMap

/-!
# Costed reconstruction of witnessed pivot rows

The raw compact accepted state stores numeric pivot rows and
normalized witness rows as two aligned framed lists. This standard
TM2 program pairs them positionally and reassociates each entry into
the exact input format of the physical witnessed pivot client. It is
total on malformed states, using an empty witness row when the second
list is short. On an actual compact state, the two lengths agree and
the output is the literal witnessed-row serialization.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH
open SymPlGH.Statement
open SymPlGH.Complexity.Structured

/-- The program reconstructing the witnessed pivot rows of an accepted state. -/
noncomputable def rawCompactWitnessRowsProgram
    {d : ℕ} (P : Presentation d)
    {A : Type} (aEncoding : BitEncoding A) :
    Program (RawCompactAcceptedState A P.K)
      (List (ℕ × (List P.K × List (A × P.K))))
      (rawCompactAcceptedStateEncoding aEncoding P.bitEncoding)
      (listBitEncoding
        (prodBitEncoding natBitEncoding
          (prodBitEncoding (listBitEncoding P.bitEncoding)
            (listBitEncoding
              (prodBitEncoding aEncoding P.bitEncoding))))) := by
  let labels := listBitEncoding aEncoding
  let row := listBitEncoding P.bitEncoding
  let weights := listBitEncoding
    (prodBitEncoding aEncoding P.bitEncoding)
  let pivotRow := prodBitEncoding natBitEncoding row
  let numericRows := listBitEncoding pivotRow
  let weightRows := listBitEncoding weights
  let tail := projectSecond labels
    (prodBitEncoding numericRows weightRows)
  let zip := zipFramedListsWithDefault pivotRow weights
    ([] : List (A × P.K))
  let reassociate := mapFramedList
    (associateRightProduct natBitEncoding row weights)
  exact (reassociate.comp zip).comp tail

end SymPlGH.Bridge
