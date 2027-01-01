module

public import SymPlGH.Problem.CaiChenSource.CaiChenSourcePaidBuiltTopLowerFrame
public import SymPlGH.Problem.CaiChenPaper.CaiChenPaperBOSourceBuiltPacketLowerFrame
public import SymPlGH.Problem.CaiChenPaper.CaiChenPaperBOPacketProvenance

/-!
# Lower frame selected from a paper-BO packet stack

The machine reads the literal top packet, while proof-erased
provenance certifies its next support frame and source-paid row count.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Core
open SymPlGH.Statement
open SymPlGH.Complexity.Structured

set_option maxRecDepth 4096

/-- Under block orthogonality, for a nonempty source-built stack the base of the lower frame is the
    instance with split equal to the stack length. -/
theorem sourcePaidStackRawLowerFrameProgram_base_of_paperBO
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
    (hnonempty : 0 < stack.length) :
    ((sourcePaidStackRawLowerFrameProgram P L fallback
      operation default).run (input, stack)).1 =
        (input, stack.length) := by
  have hindex : stack.length - 1 < stack.length := by
    omega
  let record := stack[stack.length - 1]'hindex
  have hselected : stack[stack.length - 1]? =
      some record :=
    List.getElem?_eq_some_iff.mpr ⟨hindex, rfl⟩
  have hrecord := hbuilt (stack.length - 1) record
    hselected
  have hbase := isPaperBOSourceBuiltPacketRecordAt_base P L
    hBO fallback operation hmalTsev input
    (stack.length - 1) record hrecord
  rw [sourcePaidStackRawLowerFrameProgram_run,
    stackTopPacketRecordProgram_selected P L default
      stack record hselected,
    packetRecordLowerRawSourceProgram_run]
  rw [hbase]
  change (input, (stack.length - 1) + 1) =
    (input, stack.length)
  congr 1
  omega

/-- The literal top record's tagged class sweep yields a correctly
typed Mal'tsev frame at the runtime successor suffix. The costed
machine reads only the existing stored packet bytes. -/
theorem sourcePaidStackRawLowerFrameProgram_frame_of_paperBO
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (hBO : HasPaperPurifiedBO P L)
    (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (hmalTsev : IsMalTsev operation)
    (hcommon : ∀ (n : ℕ)
      (relation : (Fin n → Fin d) → Prop),
      NonplanarPPRelation P L n relation →
        PreservesRelation operation relation)
    (default : OriginalMarginalPacketRecord P L)
    (input : CheckedRawCSP L)
    (stack : OriginalMarginalPacketStack P L)
    (hbuilt : IsPaperBOSourceBuiltPacketStack P L hBO fallback
      operation hmalTsev input stack)
    (hnonempty : 0 < stack.length)
    (hroom : stack.length + 1 ≤
      input.val.variableCount) :
    let rowArity := input.val.variableCount -
      (stack.length + 1)
    let lower :=
      (sourcePaidStackRawLowerFrameProgram P L fallback
        operation default).run (input, stack)
    (∀ row ∈ lower.2.2, row.length = rowArity) ∧
    ∀ hlow : (rowArity + 1) +
        ((stack.length - 1) + 1) =
          input.val.variableCount,
      MalTsevFrame
        (fun pre : Fin rowArity → Fin d =>
          nonplanarRowVector
            (input.val.nonplanarMarginal L input.property
              (rowArity + 1)
              ((stack.length - 1) + 1) hlow) pre ≠ 0)
        (fun pre => List.ofFn pre ∈ lower.2.2) := by
  have hindex : stack.length - 1 < stack.length := by
    omega
  let record := stack[stack.length - 1]'hindex
  have hselected : stack[stack.length - 1]? =
      some record :=
    List.getElem?_eq_some_iff.mpr ⟨hindex, rfl⟩
  obtain ⟨scalar, scalarConstant, exponent, houtput,
    rayReset, cacheReset, classReset, source, hbase,
    hrecord⟩ := hbuilt (stack.length - 1) record hselected
  let rowArity := input.val.variableCount -
    (stack.length + 1)
  let suffix := stack.length - 1
  have hhigh : ((rowArity + 1) + 1) + suffix =
      input.val.variableCount := by
    dsimp only [rowArity, suffix]
    omega
  have hlow : (rowArity + 1) + (suffix + 1) =
      input.val.variableCount := by omega
  have hframe := sourceBuiltPacketRecord_lowerFrame_of_paperBO
    P L hBO fallback operation hmalTsev
    hcommon scalar scalarConstant exponent houtput
    rayReset cacheReset classReset source input rowArity
    suffix hbase hhigh hlow
  change (∀ row ∈
      (packetRecordDescendingFrameProgram P L fallback
        operation).run
          ((sourceBuiltCompletedPacketRecordProgramAtOfPaperBO P L
            hBO fallback operation hmalTsev scalar
            scalarConstant exponent houtput rayReset
            cacheReset classReset).run source),
      row.length = rowArity) ∧
    MalTsevFrame
      (fun pre : Fin rowArity → Fin d =>
        nonplanarRowVector
          (input.val.nonplanarMarginal L input.property
            (rowArity + 1) (suffix + 1) hlow) pre ≠ 0)
      (fun pre => List.ofFn pre ∈
        (packetRecordDescendingFrameProgram P L fallback
          operation).run
            ((sourceBuiltCompletedPacketRecordProgramAtOfPaperBO P L
              hBO fallback operation hmalTsev scalar
              scalarConstant exponent houtput rayReset
              cacheReset classReset).run source)) at hframe
  rw [← hrecord] at hframe
  have hrows :
      ((sourcePaidStackRawLowerFrameProgram P L fallback
        operation default).run (input, stack)).2.2 =
          (packetRecordDescendingFrameProgram P L fallback
            operation).run record := by
    rw [sourcePaidStackRawLowerFrameProgram_run,
      stackTopPacketRecordProgram_selected P L default stack
        record hselected,
      packetRecordLowerRawSourceProgram_run]
  dsimp only
  rw [hrows]
  refine ⟨hframe.1, ?_⟩
  intro hlow'
  exact hframe.2

/-- The selected stored packet yields a lower frame whose row count
is uniformly charged to the checked original CSP. -/
theorem sourcePaidStackRawLowerFrameProgram_rows_le_source_of_paperBO
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (hBO : HasPaperPurifiedBO P L)
    (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (hmalTsev : IsMalTsev operation)
    (hcommon : ∀ (n : ℕ)
      (relation : (Fin n → Fin d) → Prop),
      NonplanarPPRelation P L n relation →
        PreservesRelation operation relation)
    (default : OriginalMarginalPacketRecord P L)
    (input : CheckedRawCSP L)
    (stack : OriginalMarginalPacketStack P L)
    (hbuilt : IsPaperBOSourceBuiltPacketStack P L hBO fallback
      operation hmalTsev input stack)
    (hnonempty : 0 < stack.length)
    (hroom : stack.length + 1 ≤
      input.val.variableCount) :
    ((sourcePaidStackRawLowerFrameProgram P L fallback
      operation default).run (input, stack)).2.2.length ≤
      expandedAmbientFrameRowBudget d
        ((checkedRawCSPBitEncoding L).size input) := by
  have hindex : stack.length - 1 < stack.length := by
    omega
  let record := stack[stack.length - 1]'hindex
  have hselected : stack[stack.length - 1]? =
      some record :=
    List.getElem?_eq_some_iff.mpr ⟨hindex, rfl⟩
  obtain ⟨scalar, scalarConstant, exponent, houtput,
    rayReset, cacheReset, classReset, source, hbase,
    hrecord⟩ := hbuilt (stack.length - 1) record hselected
  have hpositive : 0 < originalMarginalPrefixArity P L
      source.val.1 := by
    rw [hbase]
    simp only [originalMarginalPrefixArity]
    omega
  have hbound :=
    sourceBuiltPacketRecord_lowerFrame_rows_le_source_of_paperBO
      P L hBO fallback operation hmalTsev
      hcommon scalar scalarConstant exponent houtput
      rayReset cacheReset classReset source input
      (stack.length - 1) hbase hpositive
  rw [← hrecord] at hbound
  rw [sourcePaidStackRawLowerFrameProgram_run,
    stackTopPacketRecordProgram_selected P L default stack
      record hselected,
    packetRecordLowerRawSourceProgram_run]
  exact hbound


end SymPlGH.Problem.CaiChen
