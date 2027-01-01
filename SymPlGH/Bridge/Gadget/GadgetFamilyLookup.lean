module

public import SymPlGH.Bridge.Gadget.GadgetSubstitutionFamily
public import SymPlGH.Complexity.Structured.FramedListLookup

/-!
# Fixed finite lookup table for replacement gadget data

The adjoined palette is finite. This module materializes every possible
replacement code and projective scalar in one constant table, indexed by
the actual side-and-number vertex labels. The table lookup is a concrete
standard TM2; its data are fixed with the presentation and palette.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Diagram
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open SymPlGH.Encoding

abbrev GadgetFamilyLookup.labelEncoding : BitEncoding (Bool × ℕ) :=
  prodBitEncoding boolBitEncoding natBitEncoding
open GadgetFamilyLookup

abbrev GadgetFamilyLookup.replacementData {d : ℕ} (P : Presentation d) :=
  Option (LabelledCode (fun _ => Bool × ℕ) × P.K)

noncomputable abbrev replacementDataEncoding {d : ℕ} (P : Presentation d) :
    BitEncoding (replacementData P) :=
  optionBitEncoding
    (prodBitEncoding closedLabelledRawBackedBitEncoding
      (valueBitEncoding P))

namespace FixedPaletteSubstitution

variable {d : ℕ} (P : Presentation d)
variable (newLeft newRight : List (Statement.Signature P.K d))
variable (family : FixedPaletteSubstitution P newLeft newRight)

abbrev totalLabels : ℕ :=
  (P.palette.extend newLeft newRight).left.length +
    (P.palette.extend newLeft newRight).right.length

abbrev GadgetFamilyLookup.labelSplit :
    Fin (totalLabels P newLeft newRight) →
      Fin (P.palette.extend newLeft newRight).left.length ⊕
        Fin (P.palette.extend newLeft newRight).right.length :=
  finSumFinEquiv.symm
open GadgetFamilyLookup

def keyOfSideIndex {left right : ℕ} :
    Fin left ⊕ Fin right → Bool × ℕ
  | .inl index => (false, index.val)
  | .inr index => (true, index.val)

private theorem keyOfSideIndex_injective {left right : ℕ} :
    Function.Injective (keyOfSideIndex (left := left) (right := right)) := by
  intro first second heq
  cases first <;> cases second <;>
    simp [keyOfSideIndex] at heq ⊢
  all_goals exact Fin.ext heq

/-- Side-and-index key at one position of the finite extended palette. -/
def tableKeyAt (position : Fin (totalLabels P newLeft newRight)) :
    Bool × ℕ :=
  keyOfSideIndex (labelSplit P newLeft newRight position)

/-- The table key map is injective. -/
theorem tableKeyAt_injective :
    Function.Injective (tableKeyAt P newLeft newRight) := by
  intro first second heq
  apply (finSumFinEquiv.symm :
    Fin (totalLabels P newLeft newRight) ≃
      Fin (P.palette.extend newLeft newRight).left.length ⊕
        Fin (P.palette.extend newLeft newRight).right.length).injective
  exact keyOfSideIndex_injective heq

/-- A source label has no replacement. A foreign label stores its fixed
source-palette gadget code and exact projective scalar. -/
noncomputable def tableDataAt
    (position : Fin (totalLabels P newLeft newRight)) :
    replacementData P :=
  match labelSplit P newLeft newRight position with
  | .inl index =>
      if hforeign : IsForeignLabel P.palette (false, index.val) then
        let realization := family.realization
          ((P.palette.extend newLeft newRight).left.get index).arity
          (false, index.val) ⟨index, rfl, rfl⟩ hforeign
        some (realization.gadget, realization.scalar)
      else none
  | .inr index =>
      if hforeign : IsForeignLabel P.palette (true, index.val) then
        let realization := family.realization
          ((P.palette.extend newLeft newRight).right.get index).arity
          (true, index.val) ⟨index, rfl, rfl⟩ hforeign
        some (realization.gadget, realization.scalar)
      else none

/-- The keys of the replacement lookup table. -/
def tableKeys : List (Bool × ℕ) :=
  List.ofFn (tableKeyAt P newLeft newRight)

/-- The table keys are distinct. -/
theorem tableKeys_nodup :
    (tableKeys P newLeft newRight).Nodup := by
  exact List.nodup_ofFn_ofInjective
    (tableKeyAt_injective P newLeft newRight)

/-- The replacement data of the lookup table. -/
noncomputable def tableData : List (replacementData P) :=
  List.ofFn (tableDataAt P newLeft newRight family)

/-- A fixed constant-table TM2 returns the gadget and scalar associated
with a side-and-index label, or `none` if the label has no replacement. -/
noncomputable def lookupProgram :
    Program (Bool × ℕ) (replacementData P)
      labelEncoding (replacementDataEncoding P) := by
  let rowsEncoding :=
    prodBitEncoding (listBitEncoding labelEncoding)
      (listBitEncoding (replacementDataEncoding P))
  let table := constant labelEncoding rowsEncoding
    (tableKeys P newLeft newRight,
      tableData P newLeft newRight family)
  let input := (Program.identity labelEncoding).fanout table
  exact (firstValueForKey labelEncoding
    (replacementDataEncoding P) none).comp input

/-- The lookup program reads the gadget of a label. -/
@[simp]
theorem lookupProgram_run (label : Bool × ℕ) :
    (lookupProgram P newLeft newRight family).run label =
      (tableData P newLeft newRight family)[
        (tableKeys P newLeft newRight).idxOf label]?.getD none :=
  rfl

/-- Reading the table by the key at any physical table position returns
exactly the data stored at that position. -/
theorem lookupProgram_tableKeyAt
    (position : Fin (totalLabels P newLeft newRight)) :
    (lookupProgram P newLeft newRight family).run
        (tableKeyAt P newLeft newRight position) =
      tableDataAt P newLeft newRight family position := by
  let keyIndex : Fin (tableKeys P newLeft newRight).length :=
    ⟨position.val, by simp [tableKeys, position.isLt]⟩
  have hkey : (tableKeys P newLeft newRight).get keyIndex =
      tableKeyAt P newLeft newRight position := by
    simp [tableKeys, keyIndex]
  have hindex := List.get_idxOf
    (tableKeys_nodup P newLeft newRight) keyIndex
  rw [hkey] at hindex
  rw [lookupProgram_run, hindex]
  simp [tableData, keyIndex]

/-- On every valid adjoined palette label, the fixed table returns
exactly the certified gadget and scalar selected by the family. -/
theorem lookupProgram_realization
    (arity : ℕ) (label : Bool × ℕ)
    (hvalid : PaletteLabelValid
      (P.palette.extend newLeft newRight) arity label)
    (hforeign : IsForeignLabel P.palette label) :
    (lookupProgram P newLeft newRight family).run label =
      some ((family.realization arity label hvalid hforeign).gadget,
        (family.realization arity label hvalid hforeign).scalar) := by
  obtain ⟨index, hindex, harity⟩ := hvalid
  rcases label with ⟨side, number⟩
  cases side with
  | false =>
      change Fin (P.palette.extend newLeft newRight).left.length at index
      change index.val = number at hindex
      subst number
      change ((P.palette.extend newLeft newRight).left.get index).arity =
        arity at harity
      subst arity
      let position : Fin (totalLabels P newLeft newRight) :=
        finSumFinEquiv (Sum.inl index)
      have hkey : tableKeyAt P newLeft newRight position =
          (false, index.val) := by
        simp [tableKeyAt, position, labelSplit, keyOfSideIndex]
      calc
        _ = (lookupProgram P newLeft newRight family).run
              (tableKeyAt P newLeft newRight position) := by rw [hkey]
        _ = tableDataAt P newLeft newRight family position :=
          lookupProgram_tableKeyAt P newLeft newRight family position
        _ = _ := by
          simp [tableDataAt, position, labelSplit, hforeign]

  | true =>
      change Fin (P.palette.extend newLeft newRight).right.length at index
      change index.val = number at hindex
      subst number
      change ((P.palette.extend newLeft newRight).right.get index).arity =
        arity at harity
      subst arity
      let position : Fin (totalLabels P newLeft newRight) :=
        finSumFinEquiv (Sum.inr index)
      have hkey : tableKeyAt P newLeft newRight position =
          (true, index.val) := by
        simp [tableKeyAt, position, labelSplit, keyOfSideIndex]
      calc
        _ = (lookupProgram P newLeft newRight family).run
              (tableKeyAt P newLeft newRight position) := by rw [hkey]
        _ = tableDataAt P newLeft newRight family position :=
          lookupProgram_tableKeyAt P newLeft newRight family position
        _ = _ := by
          simp [tableDataAt, position, labelSplit, hforeign]

/-- The lookup used after scanning a foreign host vertex returns exactly
the gadget and scalar used by the semantic one-step substitution. -/
theorem lookupProgram_hostReplacement
    (host : ClosedPalettePlaneCode
      (P.palette.extend newLeft newRight))
    (removed : Fin host.code.shape.vertexCount)
    (hforeign : IsForeignLabel P.palette
      (host.code.signatureCode removed)) :
    (lookupProgram P newLeft newRight family).run
        (host.code.signatureCode removed) =
      some ((host.replacement P newLeft newRight
        family removed hforeign).gadget,
        (host.replacement P newLeft newRight
          family removed hforeign).scalar) := by
  exact lookupProgram_realization P newLeft newRight family
    _ _ (host.plane.colorConsistent.1 removed) hforeign

end FixedPaletteSubstitution

end SymPlGH.Bridge
