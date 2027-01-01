module

public import SymPlGH.Complexity.TM2.BinaryVertexExcisionRecord.Size
public import SymPlGH.Complexity.TM2.CanonicalNatural
public import SymPlGH.Complexity.Structured.FramedListSelect
public import SymPlGH.Complexity.Structured.ProductRouting
public import SymPlGH.Encoding.IndexRemoval
public import Mathlib.Data.List.GetD

/-!
# Bounded port-table selection for vertex excision

The first nontrivial route of the vertex-excision record machine selects the
requested port row and deletes it from the table.  This file composes the
generic finite select/erase TM2 with encoded option defaulting.  The selected
row defaults to empty when the requested index lies beyond the physically
stored table.  It is a complete polynomial-time machine for this stage,
under the canonical binary index encoding; the full record router and its
arbitrary-word index entry remain separate obligations.
-/

@[expose] public section

namespace SymPlGH.Complexity.TM2BinaryVertexExcisionRecord

open SymPlGH.Complexity.Structured
open SymPlGH.Encoding.IndexRemoval

/-- One port row is a framed list of opaque Boolean words. -/
abbrev portRowEncoding : BitEncoding (List (List Bool)) :=
  RecordWords.rowEncoding

/-- The port table is a framed list of port rows. -/
abbrev portTableEncoding :
    BitEncoding (List (List (List Bool))) :=
  listBitEncoding portRowEncoding

/-- Total semantic selection and deletion of a physical port row. -/
def selectErasePortTable
    (input : ℕ × List (List (List Bool))) :
    List (List Bool) × List (List (List Bool)) :=
  (input.2[input.1]?.getD [], eraseOne input.2 input.1)

/-- A finite polynomial-time TM2 for port-row selection and same-position
deletion, obtained by composing audited generic finite machines. -/
noncomputable def selectErasePortTableProgram :
    Program
      (ℕ × List (List (List Bool)))
      (List (List Bool) × List (List (List Bool)))
      (prodBitEncoding natBitEncoding portTableEncoding)
      (prodBitEncoding portRowEncoding portTableEncoding) :=
  (((optionGetD portRowEncoding []).mapFirst portTableEncoding).comp
    (selectEraseFramedList portRowEncoding)).transport
      selectErasePortTable
      (fun input => by
        rcases input with ⟨index, rows⟩
        rfl)

/-- The program returns the selected port row and the table with that row erased. -/
@[simp]
theorem selectErasePortTableProgram_run
    (index : ℕ) (rows : List (List (List Bool))) :
    selectErasePortTableProgram.run (index, rows) =
      (rows[index]?.getD [], eraseOne rows index) :=
  rfl

/-- The exact arbitrary-word index operation needed by the record router. -/
def selectErasePortTableWords
    (input : List Bool × List (List (List Bool))) :
    List (List Bool) × List (List (List Bool)) :=
  selectErasePortTable (littleEndianValue input.1, input.2)

/-- The canonicalizing first stage and the finite select/erase stage form
one standard polynomial-time program for arbitrary index words. -/
noncomputable def selectErasePortTableWordsProgram :
    Program
      (List Bool × List (List (List Bool)))
      (List (List Bool) × List (List (List Bool)))
      (prodBitEncoding bitstringEncoding portTableEncoding)
      (prodBitEncoding portRowEncoding portTableEncoding) :=
  (selectErasePortTableProgram.comp
    (TM2CanonicalNatural.valueProgram.mapFirst
      portTableEncoding)).transport
        selectErasePortTableWords
        (fun input => by
          rcases input with ⟨index, rows⟩
          rfl)

/-- The program computes `selectErasePortTableWords`. -/
@[simp]
theorem selectErasePortTableWordsProgram_run
    (input : List Bool × List (List (List Bool))) :
    selectErasePortTableWordsProgram.run input =
      selectErasePortTableWords input :=
  rfl

/-- This stage emits exactly the selected and surviving port rows of the
arbitrary-word vertex-excision specification. -/
theorem selectErasePortTableWords_record
    (record : RecordWords) (removedVertex : List Bool) :
    selectErasePortTableWords
        (removedVertex, record.portFlag) =
      (record.vertexPortRow removedVertex,
        eraseOne record.portFlag
          (littleEndianValue removedVertex)) := by
  simp only [selectErasePortTableWords,
    selectErasePortTable, RecordWords.vertexPortRow]
  rw [List.getD_eq_getElem?_getD]

end SymPlGH.Complexity.TM2BinaryVertexExcisionRecord
