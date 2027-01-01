module

public import SymPlGH.Problem.Record.RecordCommonScopeFrame
public import SymPlGH.Problem.Record.RecordUnionFrame

/-!
# Compress a common-scope intersection of support frames
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Core SymPlGH.Complexity.Structured

variable {d n : ℕ}

abbrev Markers_recordCompressedIntersection := listBitEncoding unitBitEncoding
abbrev Rows_recordCompressedIntersection := listBitEncoding (listBitEncoding (finBitEncoding d))
abbrev RecordCompressedIntersection.Frame := recordFrameCodeBits d
open RecordCompressedIntersection

/-- The polynomial-time program sending `frame` to `(frame.1,malTsevTotalCompressedFrameRows d op
    frame.1 frame.2)`. -/
def recordCompressFrameProgram (d : ℕ) (op : Fin d → Fin d → Fin d → Fin d) :
    Program (RecordFrameCode d) (RecordFrameCode d) (Frame (d := d)) (Frame (d := d)) :=
  (projectFirst Markers_recordCompressedIntersection (Rows_recordCompressedIntersection (d := d))).fanout (malTsevTotalCompressedFrameProgram d op)

/-- Running `recordCompressFrameProgram` on `frame` returns
    `(frame.1,malTsevTotalCompressedFrameRows d op frame.1 frame.2)`. -/
theorem recordCompressFrameProgram_run (op : Fin d → Fin d → Fin d → Fin d) (frame : RecordFrameCode d) :
    (recordCompressFrameProgram d op).run frame =
      (frame.1,malTsevTotalCompressedFrameRows d op frame.1 frame.2) := by
  rw [recordCompressFrameProgram,Program.fanout_run,projectFirst_run,malTsevTotalCompressedFrameProgram_run]

/-- Compressing a frame for a relation preserved by a Mal'tsev operation gives a frame for the same
    relation with at most `1 + n d` rows. -/
theorem recordCompressFrameProgram_for (fallback : Fin d) (op : Fin d → Fin d → Fin d → Fin d)
    (malTsev : IsMalTsev op) (relation : (Fin n → Fin d) → Prop) (closed : PreservesRelation op relation)
    (frame : RecordFrameCode d) (good : RecordFrameFor relation frame) :
    RecordFrameFor relation ((recordCompressFrameProgram d op).run frame) ∧
      ((recordCompressFrameProgram d op).run frame).2.length ≤ 1+n*d := by
  rw [recordCompressFrameProgram_run]
  let typed := malTsevTypedRows fallback n frame.2
  have reads := malTsevFrame_typedRows fallback relation frame.2 good.rowLength good.frame
  have small := malTsevTotalCompressedFrameProgram_isFrame op malTsev relation closed typed reads frame.1 good.markers
  dsimp only [typed] at small
  rw [malTsevTypedRows_map_ofFn fallback frame.2 good.rowLength,malTsevTotalCompressedFrameProgram_run] at small
  refine ⟨⟨good.markers,?_,small⟩,?_⟩
  · intro row mem
    exact (malTsevTotalCompressedFrameRows_row_length d op frame.1 frame.2
      (fun a ha => (good.rowLength a ha).trans good.markers.symm) row mem).trans good.markers
  · exact (malTsevTotalCompressedFrameRows_card_le d op frame.1 frame.2).trans_eq
      (congrArg (fun m => 1+m*d) good.markers)

/-- The program that intersects two support frames on a common scope and compresses the result. -/
def recordCompressedIntersectionProgram (fallback : Fin d) (op : Fin d → Fin d → Fin d → Fin d) :
    Program (RecordFrameCode d × RecordFrameCode d) (RecordFrameCode d)
      (prodBitEncoding (Frame (d := d)) (Frame (d := d))) (Frame (d := d)) :=
  (recordCompressFrameProgram d op).comp (recordCommonScopeJoinFrameProgram fallback op)

/-- For relations preserved by a Mal'tsev operation, the compressed intersection of frames of two
    relations is a frame of their intersection with at most `1 + n d` rows. -/
theorem recordCompressedIntersectionProgram_for (fallback : Fin d) (op : Fin d → Fin d → Fin d → Fin d)
    (malTsev : IsMalTsev op) (left right : (Fin n → Fin d) → Prop)
    (leftClosed : PreservesRelation op left) (rightClosed : PreservesRelation op right)
    (a b : RecordFrameCode d) (first : RecordFrameFor left a) (second : RecordFrameFor right b) :
    let output := (recordCompressedIntersectionProgram fallback op).run (a,b)
    RecordFrameFor (fun x => left x ∧ right x) output ∧ output.2.length ≤ 1+n*d := by
  intro output
  exact recordCompressFrameProgram_for fallback op malTsev _
    (fun x y z hx hy hz => ⟨leftClosed x y z hx.1 hy.1 hz.1,rightClosed x y z hx.2 hy.2 hz.2⟩)
    ((recordCommonScopeJoinFrameProgram fallback op).run (a,b))
    (recordCommonScopeJoinFrameProgram_for fallback op malTsev left right leftClosed rightClosed a b first second)

end SymPlGH.Record
