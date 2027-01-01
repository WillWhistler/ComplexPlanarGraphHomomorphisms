module

public import SymPlGH.Bridge.Map.MapPhysicalFaceGaugeFamilyIndexProgram
public import SymPlGH.Complexity.Structured.FramedListLookup
public import SymPlGH.Source.Map.MapCanonicalOrbitAttachment

/-!
# Fixed-palette numeric cyclic face index lookup

A cyclic face key is printed as a Boolean shore, numeric palette
label and numeric offset. For a fixed palette, a constant finite
table maps every valid numeric key to the corresponding dependent
family index. The physical first-occurrence lookup is a standard
polynomial-time TM2; the table is fixed before the input diagram.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem.CSP
open SymPlGH.Complexity.Structured
open SymPlGH.Source
open scoped Classical

variable {G K : Type} [Group G] [Zero K] {d : ℕ}

abbrev NumericKey := Bool × (ℕ × ℕ)
abbrev NumericKeyEncoding :=
  prodBitEncoding boolBitEncoding
    (prodBitEncoding natBitEncoding natBitEncoding)

/-- Erase bounded proof fields from a palette-fixed cyclic face key. -/
def officialCyclicFaceKeyToNumeric
    (palette : Palette K d) (key : OfficialCyclicFaceKey palette) :
    NumericKey :=
  (key.1, (key.2.1.val, key.2.2.val))

/-- All dependent cyclic keys of the fixed palette, with each
numeric key appearing exactly once. -/
noncomputable def officialCyclicFaceKeyOrder
    (palette : Palette K d) :
    List (OfficialCyclicFaceKey palette) :=
  Finset.univ.toList

abbrev N_mapPhysicalFaceGaugeNumericIndexProgram := natBitEncoding

/-- Fixed-table standard TM2 from an unchecked numeric key to a
numeric index of the palette cyclic face list. A malformed key
receives zero; validity is checked by the caller. -/
noncomputable def officialNumericCyclicFaceIndexProgram
    (palette : Palette K d) (states : Fin d ≃ G) :
    Program NumericKey ℕ NumericKeyEncoding N_mapPhysicalFaceGaugeNumericIndexProgram := by
  let keys := officialCyclicFaceKeyOrder palette
  let numericKeys := keys.map (officialCyclicFaceKeyToNumeric palette)
  let values := keys.map fun key =>
    (officialCyclicFaceIndex palette states key).val
  let tableEncoding := prodBitEncoding
    (listBitEncoding NumericKeyEncoding)
    (listBitEncoding N_mapPhysicalFaceGaugeNumericIndexProgram)
  let table : Program NumericKey (List NumericKey × List ℕ)
      NumericKeyEncoding tableEncoding :=
    constant NumericKeyEncoding tableEncoding
      (numericKeys, values)
  exact (firstValueForKey NumericKeyEncoding N_mapPhysicalFaceGaugeNumericIndexProgram 0).comp
    ((Program.identity NumericKeyEncoding).fanout table)

end SymPlGH.Bridge
