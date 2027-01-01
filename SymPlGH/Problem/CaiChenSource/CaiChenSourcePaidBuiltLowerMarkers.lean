module

public import SymPlGH.Problem.CaiChenSource.CaiChenSourcePaidBuiltTopLowerFrame

/-!
# Marker width of the stored packet's lower frame

The same source-built provenance that certifies the descending support
frame also fixes its physical unit-marker row. The lower reader drops
the last marker of the selected top packet; its remaining length is
the runtime successor prefix width.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Statement
open SymPlGH.Complexity.Structured

set_option maxRecDepth 4096

/-- The lower frame of the stored packet has the marker width of the lower split. -/
theorem sourcePaidStackRawLowerFrameProgram_markers
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (hfinite : L.FiniteFrameAt (d * d))
    (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (hmalTsev : IsMalTsev operation)
    (default : OriginalMarginalPacketRecord P L)
    (input : CheckedRawCSP L)
    (stack : OriginalMarginalPacketStack P L)
    (hbuilt : IsSourceBuiltPacketStack P L hfinite fallback
      operation hmalTsev input stack)
    (hnonempty : 0 < stack.length)
    (hroom : stack.length + 1 ≤
      input.val.variableCount) :
    ((sourcePaidStackRawLowerFrameProgram P L fallback
      operation default).run (input, stack)).2.1.length =
        input.val.variableCount - (stack.length + 1) := by
  have hindex : stack.length - 1 < stack.length := by omega
  let record := stack[stack.length - 1]'hindex
  have hselected : stack[stack.length - 1]? =
      some record :=
    List.getElem?_eq_some_iff.mpr ⟨hindex, rfl⟩
  obtain ⟨scalar, scalarConstant, exponent, houtput,
    rayReset, cacheReset, classReset, source, hbase,
    hrecord⟩ := hbuilt (stack.length - 1) record hselected
  obtain ⟨_, _, _, hmarkers, _, _⟩ := source.property
  let rowArity := input.val.variableCount -
    (stack.length + 1)
  have hwidth : source.val.2.1.length = rowArity + 1 := by
    rw [hmarkers, hbase]
    simp only [originalMarginalPrefixArity]
    dsimp only [rowArity]
    omega
  have hstored : record.1.2.1.1 = source.val.2.1 := by
    rw [hrecord, sourceBuiltCompletedPacketRecordProgram_at_run,
      completedHigherPacketRecordProgram_run]
  have hdrop : source.val.2.1.dropLast.length =
      rowArity := by
    simp only [List.length_dropLast]
    omega
  rw [sourcePaidStackRawLowerFrameProgram_run,
    stackTopPacketRecordProgram_selected P L default stack
      record hselected,
    packetRecordLowerRawSourceProgram_run]
  change record.1.2.1.1.dropLast.length = rowArity
  rw [hstored]
  exact hdrop

end SymPlGH.Problem.CaiChen
