module

public import SymPlGH.Complexity.Structured.Constant
public import SymPlGH.Complexity.Structured.FramedListSelect
public import SymPlGH.Complexity.Structured.IndexRemovalTwo
public import SymPlGH.Complexity.EncodingTransport
public import SymPlGH.Diagram.RawGlueSize

/-!
# Finite extraction of raw pair-glue record fields

Raw shape records are encoded as a framed list of framed natural-number
rows.  The extraction programs below operate on those physical frames and
use fixed-index selection or erasure.  In particular, no semantic record
projection is charged zero machine time.
-/

@[expose] public section

namespace SymPlGH.Diagram.RawShapeCode

open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

abbrev RawGlueMachineFields.natRowEncoding : BitEncoding (List ℕ) :=
  listBitEncoding natBitEncoding
open RawGlueMachineFields

abbrev RawGlueMachineFields.rawRowsEncoding : BitEncoding (List (List ℕ)) :=
  listBitEncoding natRowEncoding

/-- Reinterpret a raw shape record as the nested row list represented by
exactly the same public bytes. -/
noncomputable def recordRowsProgram :
    Program RawShapeCode (List (List ℕ))
      bitEncoding rawRowsEncoding where
  run := serialise
  outputSize :=
    PolynomialOutputSize.transport_encoding
      (rawFunction := id)
      serialise serialise
      (fun _ => rfl)
      (fun _ => rfl)
      (Program.identity rawRowsEncoding).outputSize
  polytime :=
    PolytimeComputable.transport_encoding
      (rawFunction := id)
      serialise serialise
      (fun _ => rfl)
      (fun _ => rfl)
      (Program.identity rawRowsEncoding).polytime

/-- The record rows program serialises the code. -/
@[simp]
theorem recordRowsProgram_run (code : RawShapeCode) :
    recordRowsProgram.run code = code.serialise :=
  rfl

/-- Select one fixed outer row, defaulting to empty. -/
noncomputable def fixedNaturalRowProgram (position : ℕ) :
    Program RawShapeCode (List ℕ)
      bitEncoding natRowEncoding :=
  (selectFramedListGetD natRowEncoding []).comp
    ((constant bitEncoding natBitEncoding position).fanout
      recordRowsProgram)

/-- The program reads the row at a fixed position. -/
@[simp]
theorem fixedNaturalRowProgram_run
    (code : RawShapeCode) (position : ℕ) :
    (fixedNaturalRowProgram position).run code =
      code.serialise[position]?.getD [] :=
  rfl

/-- Select the first natural number of a fixed scalar row. -/
noncomputable def scalarNaturalProgram (position : ℕ) :
    Program RawShapeCode ℕ
      bitEncoding natBitEncoding :=
  (selectFramedListGetD natBitEncoding 0).comp
    ((constant bitEncoding natBitEncoding 0).fanout
      (fixedNaturalRowProgram position))

/-- The program reads the scalar at a fixed position. -/
@[simp]
theorem scalarNaturalProgram_run
    (code : RawShapeCode) (position : ℕ) :
    (scalarNaturalProgram position).run code =
      (code.serialise[position]?.getD [])[0]?.getD 0 :=
  rfl

/-- One physical erasure of the first outer record row. -/
noncomputable def eraseFirstNaturalOuterRowProgram :
    Program (List (List ℕ)) (List (List ℕ))
      rawRowsEncoding rawRowsEncoding :=
  (eraseFramedList natRowEncoding).comp
    ((constant rawRowsEncoding natBitEncoding 0).fanout
      (Program.identity rawRowsEncoding))

/-- The program erases the first row. -/
@[simp]
theorem eraseFirstNaturalOuterRowProgram_run
    (rows : List (List ℕ)) :
    eraseFirstNaturalOuterRowProgram.run rows =
      rows.eraseIdx 0 :=
  rfl

/-- Eight literal erasures remove the fixed field prefix and leave the
complete vertex port-table suffix. -/
noncomputable def eraseEightNaturalOuterRowsProgram :
    Program (List (List ℕ)) (List (List ℕ))
      rawRowsEncoding rawRowsEncoding :=
  eraseFirstNaturalOuterRowProgram.comp
    (eraseFirstNaturalOuterRowProgram.comp
      (eraseFirstNaturalOuterRowProgram.comp
        (eraseFirstNaturalOuterRowProgram.comp
          (eraseFirstNaturalOuterRowProgram.comp
            (eraseFirstNaturalOuterRowProgram.comp
              (eraseFirstNaturalOuterRowProgram.comp
                eraseFirstNaturalOuterRowProgram))))))

/-- Extract every vertex port row with its framing intact. -/
noncomputable def naturalPortRowsProgram :
    Program RawShapeCode (List (List ℕ))
      bitEncoding rawRowsEncoding :=
  (eraseEightNaturalOuterRowsProgram.comp
    recordRowsProgram).transport
      RawShapeCode.portFlag
      (fun code => by
        cases code
        rfl)

/-- The program reads the port rows. -/
@[simp]
theorem naturalPortRowsProgram_run
    (code : RawShapeCode) :
    naturalPortRowsProgram.run code = code.portFlag :=
  rfl

/-- The scalar field program at index zero reads the flag count. -/
@[simp]
theorem scalarNaturalProgram_zero (code : RawShapeCode) :
    (scalarNaturalProgram 0).run code = code.flag_count := by
  simp [scalarNaturalProgram_run, serialise]

/-- The scalar at position one is the vertex count. -/
@[simp]
theorem scalarNaturalProgram_one (code : RawShapeCode) :
    (scalarNaturalProgram 1).run code = code.vertexCount := by
  simp [scalarNaturalProgram_run, serialise]

/-- The scalar at position two is the boundary count. -/
@[simp]
theorem scalarNaturalProgram_two (code : RawShapeCode) :
    (scalarNaturalProgram 2).run code = code.boundaryCount := by
  simp [scalarNaturalProgram_run, serialise]

/-- The scalar at position three is the circle count. -/
@[simp]
theorem scalarNaturalProgram_three (code : RawShapeCode) :
    (scalarNaturalProgram 3).run code = code.circles := by
  simp [scalarNaturalProgram_run, serialise]

/-- The row at position four is the attachment row. -/
@[simp]
theorem fixedNaturalRowProgram_four (code : RawShapeCode) :
    (fixedNaturalRowProgram 4).run code = code.attach := by
  simp [fixedNaturalRowProgram_run, serialise]

/-- The row at position five is the pairing row. -/
@[simp]
theorem fixedNaturalRowProgram_five (code : RawShapeCode) :
    (fixedNaturalRowProgram 5).run code = code.pairing := by
  simp [fixedNaturalRowProgram_run, serialise]

/-- The row at position six is the arity row. -/
@[simp]
theorem fixedNaturalRowProgram_six (code : RawShapeCode) :
    (fixedNaturalRowProgram 6).run code = code.arity := by
  simp [fixedNaturalRowProgram_run, serialise]

/-- The row at position seven is the boundary flag row. -/
@[simp]
theorem fixedNaturalRowProgram_seven (code : RawShapeCode) :
    (fixedNaturalRowProgram 7).run code = code.boundaryFlag := by
  simp [fixedNaturalRowProgram_run, serialise]

end SymPlGH.Diagram.RawShapeCode
