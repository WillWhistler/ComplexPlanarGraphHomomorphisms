module

public import SymPlGH.Source.Numeric.NumericCheckerboardMoveTables
public import SymPlGH.Source.Numeric.NumericSweptCurrentRetraction
public import SymPlGH.Complexity.Structured.FramedListSet
public import SymPlGH.Complexity.Structured.FramedListLength
public import SymPlGH.Complexity.Structured.FramedListAppend
public import SymPlGH.Complexity.Structured.FixedProgramList

/-!
# Insert one measured contact in the old mate and rotation rows

The first fresh dart faces the selected original end. The second
faces its old mate. They form the rotation of the new degree-two
site while the issued physical gate address stays attached to the pair.
-/

@[expose] public section

namespace SymPlGH.Source

open SymPlGH.Complexity SymPlGH.Complexity.Structured

abbrev NumericSweptContactInsert.N := natBitEncoding
open NumericSweptContactInsert
abbrev NumericSweptContactInsert.Row := listBitEncoding N
abbrev NumericSweptContactInsert.Pair := prodBitEncoding N N
abbrev NumericSweptContactInsert.Map := numericCheckerboardMapBits

/-- The directed old dart and the two coordinates of its emitted gate address. -/
abbrev NumericSweptContact := ℕ × SweptWireAddress

/-- The two fresh darts, the emitted gate address and the new map tables. -/
abbrev NumericSweptContactInsertion := ((ℕ × ℕ) × SweptWireAddress) × NumericCheckerboardMap

/-- The bit encoding of a measured contact. -/
abbrev numericSweptContactBits : BitEncoding NumericSweptContact :=
  prodBitEncoding N Pair

/-- The bit encoding of contact insertions: two dart pairs and a map. -/
abbrev numericSweptContactInsertionBits : BitEncoding NumericSweptContactInsertion :=
  prodBitEncoding (prodBitEncoding Pair Pair) Map

abbrev NumericSweptContactInsert.Request := prodBitEncoding Map numericSweptContactBits

/-- Install the new mate and rotation rows at the old directed occurrence. -/
def numericSweptContactInsert (map : NumericCheckerboardMap) (contact : NumericSweptContact) :
    NumericSweptContactInsertion :=
  let n := map.1.length
  let d := contact.1
  let m := map.2[d]?.getD 0
  (((n,n+1),contact.2),
    (map.1 ++ [n+1,n], ((map.2.set d n).set m (n+1)) ++ [d,m]))

/-- Read the actual current mate of the supplied dart and issue
one new degree-two rotation with its original gate address. -/
noncomputable def numericSweptContactInsertProgram :
    Program (NumericCheckerboardMap × NumericSweptContact) NumericSweptContactInsertion
      Request numericSweptContactInsertionBits := by
  let map := projectFirst Map numericSweptContactBits
  let contact := projectSecond Map numericSweptContactBits
  let rotation := (projectFirst Row Row).comp map
  let pairing := (projectSecond Row Row).comp map
  let dart := (projectFirst N Pair).comp contact
  let gate := (projectSecond N Pair).comp contact
  let mate := (selectFramedListGetD N 0).comp (dart.fanout pairing)
  let first := (lengthFramedList N).comp rotation
  let second := successor.comp first
  let freshRotation := listFixedPrograms Request N [second,first]
  let freshMates := listFixedPrograms Request N [dart,mate]
  let setFirst := (setFramedList N).comp ((dart.fanout first).fanout pairing)
  let setSecond := (setFramedList N).comp ((mate.fanout second).fanout setFirst)
  let rotate := (appendFramedList N).comp (rotation.fanout freshRotation)
  let pair := (appendFramedList N).comp (setSecond.fanout freshMates)
  exact ((first.fanout second).fanout gate).fanout (rotate.fanout pair)

/-- The insertion program inserts a swept contact into the numeric map. -/
@[simp] theorem numericSweptContactInsertProgram_run (map : NumericCheckerboardMap) (c : NumericSweptContact) :
    numericSweptContactInsertProgram.run (map,c) = numericSweptContactInsert map c := by
  simp [numericSweptContactInsertProgram,numericSweptContactInsert]

/-- Inserting a contact keeps the rotation entry of every old dart. -/
theorem numericSweptContactInsert_oldRotation (map : NumericCheckerboardMap) (c : NumericSweptContact)
    {d : ℕ} (old : d < map.1.length) :
    (numericSweptContactInsert map c).2.1[d]? = map.1[d]? :=
  List.getElem?_append_left old

/-- Inserting a contact pairs the contact dart and its mate with the two new darts and keeps the
    other mates. -/
theorem numericSweptContactInsert_oldMate (map : NumericCheckerboardMap) (c : NumericSweptContact)
    {d : ℕ} (old : d < map.2.length) :
    let m := map.2[c.1]?.getD 0
    let n := map.1.length
    (numericSweptContactInsert map c).2.2[d]? =
      if d = m then some (n+1) else if d = c.1 then some n else map.2[d]? := by
  dsimp only [numericSweptContactInsert]
  rw [List.getElem?_append_left (by simpa only [List.length_set] using old)]
  by_cases h : d = map.2[c.1]?.getD 0
  · subst d
    rw [ite_eq_left rfl,List.getElem?_set_self (by simpa only [List.length_set] using old)]
  · rw [ite_eq_right h,List.getElem?_set_ne (Ne.symm h)]
    by_cases last : d = c.1
    · subst d
      rw [ite_eq_left rfl,List.getElem?_set_self old]
    · rw [ite_eq_right last,List.getElem?_set_ne (Ne.symm last)]

/-- At the two added addresses read exactly the original endpoint
mates and the two-cycle at the contact. -/
theorem numericSweptContactInsert_newRows (map : NumericCheckerboardMap) (c : NumericSweptContact)
    (same : map.2.length = map.1.length) :
    let n := map.1.length
    let m := map.2[c.1]?.getD 0
    let out := (numericSweptContactInsert map c).2
    out.1[n]? = some (n+1) ∧ out.1[n+1]? = some n ∧
      out.2[n]? = some c.1 ∧ out.2[n+1]? = some m := by
  simp [numericSweptContactInsert,same]

end SymPlGH.Source
