module

public import SymPlGH.Problem.CaiChen.CaiChenPacketRecordLowerPhysicalSource
public import SymPlGH.Complexity.Structured.ProofErasedSubtype
public import SymPlGH.Complexity.Structured.Natural

/-!
# Costed lower physical source printer

The completed packet record supplies the original checked CSP and
suffix, the current markers, and the descending frame. The printer
increments the suffix, drops the final marker, and reads the frame
through the checked occupied-class and cancellation filters.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Statement
open SymPlGH.Complexity.Structured

/-- Print the raw fields of the next physical source from a completed
packet record, with an explicit standard-TM2 implementation. -/
noncomputable def packetRecordLowerRawSourceProgram
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d) :
    Program (OriginalMarginalPacketRecord P L)
      ((CheckedRawCSP L × ℕ) × SplitLocalClassState d)
      (originalMarginalPacketRecordEncoding P L)
      (prodBitEncoding
        (prodBitEncoding
          (checkedRawCSPBitEncoding L) natBitEncoding)
        (splitLocalClassStateEncoding d)) := by
  let In := originalMarginalPacketRecordEncoding P L
  let Entries := listBitEncoding (splitLocalClassEntryEncoding P)
  let Physical := originalMarginalPhysicalRecordEncoding P L
  let Source := originalRaySourceEncoding P L
  let State := splitLocalClassStateEncoding d
  let Cache := splitLocalClassCacheEncoding d
  let Tail := prodBitEncoding State Cache
  let Base := prodBitEncoding
    (checkedRawCSPBitEncoding L) natBitEncoding
  let Table := listBitEncoding (listBitEncoding P.bitEncoding)
  let RawRay := rayClassTableContextEncoding P Base
  let Markers := listBitEncoding unitBitEncoding
  let Rows := listBitEncoding
    (listBitEncoding (finBitEncoding d))
  let physical : Program _ _ In Physical :=
    projectFirst Physical Entries
  let source : Program _ _ In Source :=
    (projectFirst Source Tail).comp physical
  let rawRay : Program _ _ In RawRay :=
    (Program.eraseSubtype RawRay
      (IsCompleteRayClassTable P
        (originalMarginalPrefixArity P L)
        (OriginalMarginalRowSupported P L)
        (originalMarginalRowValue P L))).comp source
  let base : Program _ _ In Base :=
    (projectFirst Base Table).comp rawRay
  let input : Program _ _ In (checkedRawCSPBitEncoding L) :=
    (projectFirst (checkedRawCSPBitEncoding L)
      natBitEncoding).comp base
  let suffix : Program _ _ In natBitEncoding :=
    (projectSecond (checkedRawCSPBitEncoding L)
      natBitEncoding).comp base
  let lowerBase := input.fanout (successor.comp suffix)
  let state : Program _ _ In State :=
    (projectFirst State Cache).comp
      ((projectSecond Source Tail).comp physical)
  let markers : Program _ _ In Markers :=
    (projectFirst Markers Rows).comp state
  let lowerMarkers :=
    (dropLastFramedList unitBitEncoding).comp markers
  let lowerRows := packetRecordDescendingFrameProgram
    P L fallback operation
  exact lowerBase.fanout (lowerMarkers.fanout lowerRows)

/-- The lower raw source of a completed packet record has the same instance with the split
    increased by one, the record's prefix with its last entry dropped, and the record's descending
    frame. -/
@[simp] theorem packetRecordLowerRawSourceProgram_run
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (record : OriginalMarginalPacketRecord P L) :
    (packetRecordLowerRawSourceProgram P L fallback
      operation).run record =
    ((record.1.1.val.1.1, record.1.1.val.1.2 + 1),
      (record.1.2.1.1.dropLast,
        (packetRecordDescendingFrameProgram P L fallback
          operation).run record)) := by
  simp [packetRecordLowerRawSourceProgram,
    Program.comp_run, Program.fanout_run,
    projectFirst_run, projectSecond_run,
    successor_run, dropLastFramedList_run]
  all_goals dsimp [Program.comp, Program.eraseSubtype,
    Program.restrictInput, projectFirst, projectSecond]
  all_goals simp

end SymPlGH.Problem.CaiChen
