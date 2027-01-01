module

public import SymPlGH.Problem.Native.NativeRailTemplateProgram
public import SymPlGH.Problem.Native.NativeRailQuery

/-!
# Read numerical marked sites before attaching the output certificate
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativeRailPiece

open SymPlGH SymPlGH.Complexity.Structured
open SymPlGH.TwoSorted.NativeRailPlacement

variable {l r : ℕ} (P : Presentation l r)

/-- The proof-erased graph and the two exact original mark columns. -/
def readRawFielded (input : FieldedInput P) : RawNativeRailSite :=
  (input.graph.val,input.publicRecord.2)

/-- The polynomial-time program sending `input` to `readRawFielded P input`. -/
def readRawFieldedProgram : Program (FieldedInput P) RawNativeRailSite (fieldedInputBits P) rawNativeRailSiteBits :=
  (PlaneInput.publicToNumericProgram.mapFirst _).comp (fieldedCanonicalRecordProgram P)

/-- The raw read program computes the raw read of a fielded input. -/
@[simp] theorem readRawFieldedProgram_run (input : FieldedInput P) :
    (readRawFieldedProgram P).run input = readRawFielded P input := by
  let read := (fieldedCanonicalRecordProgram P).run input
  change (read.1.val,read.2) = _
  exact congrArg (fun data : PlaneInput × (MarkRows × MarkRows) => (data.1.val,data.2))
    (fieldedCanonicalRecordProgram_run P input)

/-- Collect a literal left and right row at every vertex, including
unmarked and isolated vertices. -/
def rawRailPlacementSite (layout : NativeRailPlacement) : RawNativeRailSite :=
  (layout.graph,layout.allMarks false,layout.allMarks true)

/-- The polynomial-time program sending `layout` to `rawRailPlacementSite layout`. -/
def rawRailPlacementSiteProgram : Program NativeRailPlacement RawNativeRailSite
    nativeRailPlacementBits rawNativeRailSiteBits :=
  graphProgram.fanout ((allMarksProgram false).fanout (allMarksProgram true))

/-- Running `rawRailPlacementSiteProgram` on `layout` returns `rawRailPlacementSite layout`. -/
@[simp] theorem rawRailPlacementSiteProgram_run (layout : NativeRailPlacement) :
    rawRailPlacementSiteProgram.run layout = rawRailPlacementSite layout := by
  simp only [rawRailPlacementSiteProgram,rawRailPlacementSite,Program.fanout_run,graphProgram_run,allMarksProgram_run]

end SymPlGH.TwoSorted.NativeRailPiece
