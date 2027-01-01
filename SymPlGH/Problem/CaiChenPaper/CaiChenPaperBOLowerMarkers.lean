module

public import SymPlGH.Problem.CaiChenSource.CaiChenSourcePaidBuiltLowerMarkers
public import SymPlGH.Problem.CaiChenPaper.CaiChenPaperBOPacketProvenance

/-!
# Marker width of the paper-BO stored lower frame
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Statement
open SymPlGH.Complexity.Structured

set_option maxRecDepth 4096

/-- Under block orthogonality, for a nonempty source-built stack of length `k` with `k + 1` at most
    the number `n` of variables, the lower frame has `n - (k + 1)` markers. -/
theorem sourcePaidStackRawLowerFrameProgram_markers_of_paperBO
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (hBO : HasPaperPurifiedBO P L)
    (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (hmalTsev : IsMalTsev operation)
    (default : OriginalMarginalPacketRecord P L)
    (input : CheckedRawCSP L)
    (stack : OriginalMarginalPacketStack P L)
    (hbuilt : IsPaperBOSourceBuiltPacketStack P L hBO fallback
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
    rw [hrecord, sourceBuiltCompletedPacketRecordProgram_at_of_paperBO_run,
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
