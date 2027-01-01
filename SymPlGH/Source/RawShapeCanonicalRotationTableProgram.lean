module

public import SymPlGH.Source.RawShapeCanonicalRotationProgram
public import SymPlGH.Complexity.Structured.FramedListEnumerate
public import SymPlGH.Complexity.Structured.RetainedWordRow
public import SymPlGH.Complexity.Structured.FramedListAppend

/-!
# Source-paid closed-shape canonical rotation table

The attachment row contains one frame per physical dart. Its framed
enumeration drives one checked raw rotation lookup per dart; no
binary count is treated as a free loop bound.
-/

@[expose] public section

namespace SymPlGH.Source

open SymPlGH.Diagram
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

abbrev RawShapeCanonicalRotationTableProgram.N := natBitEncoding
open RawShapeCanonicalRotationTableProgram
abbrev RawShapeCanonicalRotationTableProgram.LN := listBitEncoding N
abbrev RawShapeCanonicalRotationTableProgram.R := RawShapeCode.bitEncoding
abbrev RawShapeCanonicalRotationTableProgram.Indexed := prodBitEncoding N N
abbrev RIndexed := prodBitEncoding R Indexed

/-- Total numeric canonical rotation table of a raw shape. -/
def rawClosedRotationTable (raw : RawShapeCode) : List ℕ :=
  raw.attach.mapIdx fun dart _ => rawClosedRotationAt raw dart

/-- Discard the attachment value but retain its physical row index. -/
noncomputable def rawClosedRotationIndexedProgram :
    Program (RawShapeCode × (ℕ × ℕ)) ℕ RIndexed N := by
  let raw : Program _ _ RIndexed R := projectFirst R Indexed
  let indexed : Program _ _ RIndexed Indexed := projectSecond R Indexed
  let dart : Program _ _ RIndexed N := (projectFirst N N).comp indexed
  exact rawClosedRotationAtProgram.comp (raw.fanout dart)

/-- Running `rawClosedRotationIndexedProgram` on `(raw, (dart, attachment))` returns
    `rawClosedRotationAt raw dart`. -/
@[simp] theorem rawClosedRotationIndexedProgram_run
    (raw : RawShapeCode) (dart attachment : ℕ) :
    rawClosedRotationIndexedProgram.run (raw, (dart, attachment)) =
      rawClosedRotationAt raw dart := rfl

/-- Standard polynomial-time TM2 generating every canonical rotation
entry from the actual attachment frames. -/
noncomputable def rawClosedRotationTableProgram :
    Program RawShapeCode (List ℕ) R LN := by
  let attachments : Program _ _ R LN :=
    RawShapeCode.fixedNaturalRowProgram 4
  let indexed : Program _ _ R (listBitEncoding Indexed) :=
    (enumerateFramedList N).comp attachments
  exact (retainedWordRow rawClosedRotationIndexedProgram).comp
    ((Program.identity R).fanout indexed)

/-- The program computes the closed rotation table of a raw shape code. -/
@[simp] theorem rawClosedRotationTableProgram_run
    (raw : RawShapeCode) :
    rawClosedRotationTableProgram.run raw =
      rawClosedRotationTable raw := by
  simp [rawClosedRotationTableProgram, rawClosedRotationTable,
    RawShapeCode.serialise]
  simp [List.mapIdx_eq_ofFn, List.map_ofFn]
  funext i
  simp

/-- The physical rotation table agrees entrywise with the canonical
finite rotation on a closed well-formed shape. -/
theorem rawClosedRotationTable_ofShapeCode
    (code : ShapeCode) (hwell : code.WellFormed)
    (hclosed : code.boundaryCount = 0) :
    rawClosedRotationTable (RawShapeCode.ofShapeCode code) =
      List.ofFn (fun dart : Fin code.flag_count =>
        (canonicalRotation code hwell dart).val) := by
  simp only [rawClosedRotationTable, List.mapIdx_eq_ofFn,
    RawShapeCode.ofShapeCode_attach_length,
    List.ofFn_inj]
  funext dart
  exact rawClosedRotationAt_ofShapeCode code hwell hclosed dart

end SymPlGH.Source
