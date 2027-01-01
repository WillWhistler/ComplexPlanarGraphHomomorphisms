module

public import SymPlGH.Source.RawShapeCanonicalRotation
public import SymPlGH.Diagram.RawGlueMachineFields
public import SymPlGH.Complexity.Structured.FramedListFirstIndex
public import SymPlGH.Complexity.Structured.FramedListLength
public import SymPlGH.Complexity.Structured.NaturalDivision

/-!
# Source-paid canonical rotation lookup

The raw closed-shape rotation scans the actual attachment and ordered
port rows. Every scan, binary arithmetic step, and selection is a
standard polynomial-time TM2 program. The semantic correctness on
well-formed closed shapes is in `RawShapeCanonicalRotation`.
-/

@[expose] public section

namespace SymPlGH.Source

open SymPlGH.Diagram
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

abbrev RawShapeCanonicalRotationProgram.N := natBitEncoding
open RawShapeCanonicalRotationProgram
abbrev RawShapeCanonicalRotationProgram.LN := listBitEncoding N
abbrev RawShapeCanonicalRotationProgram.LLN := listBitEncoding LN
abbrev RawShapeCanonicalRotationProgram.R := RawShapeCode.bitEncoding
abbrev RawShapeCanonicalRotationProgram.RN := prodBitEncoding R N
private abbrev NN := prodBitEncoding N N

/-- Physically read one canonical rotation successor from a closed raw
shape. Invalid tables have the same total default semantics as
`rawClosedRotationAt`. -/
noncomputable def rawClosedRotationAtProgram :
    Program (RawShapeCode × ℕ) ℕ RN N := by
  let raw : Program _ _ RN R := projectFirst R N
  let dart : Program _ _ RN N := projectSecond R N
  let attachments : Program _ _ RN LN :=
    (RawShapeCode.fixedNaturalRowProgram 4).comp raw
  let attachment : Program _ _ RN N :=
    (selectFramedListGetD N 0).comp (dart.fanout attachments)
  let vertex : Program _ _ RN N := divTwo.comp attachment
  let rows : Program _ _ RN LLN :=
    RawShapeCode.naturalPortRowsProgram.comp raw
  let row : Program _ _ RN LN :=
    (selectFramedListGetD LN []).comp (vertex.fanout rows)
  let port : Program _ _ RN N :=
    (firstIndexFramedList N).comp (dart.fanout row)
  let rowLength : Program _ _ RN N :=
    (lengthFramedList N).comp row
  let sum : Program _ _ RN N := add.comp (port.fanout rowLength)
  let predecessor : Program _ _ RN N :=
    (subtractWithBorrow true).comp
      (sum.fanout (constant RN N 0))
  let remainder : Program _ _ RN N :=
    (projectSecond N N).comp
      (naturalDivMod.comp (predecessor.fanout rowLength))
  exact ((selectFramedListGetD N 0).comp
    (remainder.fanout row)).transport
      (fun input => rawClosedRotationAt input.1 input.2)
      (by
        rintro ⟨source, index⟩
        simp [rawClosedRotationAt, raw, attachments, attachment,
          dart, vertex, rows, row, port, rowLength, sum, predecessor,
          remainder, RawShapeCode.serialise])

/-- Running `rawClosedRotationAtProgram` on `(raw, dart)` returns `rawClosedRotationAt raw dart`. -/
@[simp] theorem rawClosedRotationAtProgram_run
    (raw : RawShapeCode) (dart : ℕ) :
    rawClosedRotationAtProgram.run (raw, dart) =
      rawClosedRotationAt raw dart := rfl

end SymPlGH.Source
