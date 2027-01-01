module

public import SymPlGH.Problem.CaiChenSource.CaiChenSourceBuiltPacketLowerFrame
public import SymPlGH.Complexity.Structured.FramedListSelect
public import SymPlGH.Complexity.Structured.FramedListLength
public import SymPlGH.Complexity.Structured.Natural
public import SymPlGH.Complexity.Structured.Constant

/-!
# The lower frame from the stored runtime top packet

The machine selects the last packet record from the encoded stack
and runs the scalar-independent descending-frame printer on that
stored record. Provenance and frame correctness are proof-only.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Core
open SymPlGH.Statement
open SymPlGH.Complexity.Structured

set_option maxRecDepth 4096

/-- Select the literal last packet record with a fixed off-stack
default. The current stack length is read at runtime. -/
noncomputable def stackTopPacketRecordProgram
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (default : OriginalMarginalPacketRecord P L) :
    Program (OriginalMarginalPacketStack P L)
      (OriginalMarginalPacketRecord P L)
      (originalMarginalPacketStackEncoding P L)
      (originalMarginalPacketRecordEncoding P L) := by
  let Record := originalMarginalPacketRecordEncoding P L
  let Stack := originalMarginalPacketStackEncoding P L
  let length : Program _ ℕ Stack natBitEncoding :=
    lengthFramedList Record
  let index : Program _ ℕ Stack natBitEncoding :=
    subtract.comp
      (length.fanout (constant Stack natBitEncoding 1))
  exact (selectFramedListGetD Record default).comp
    (index.fanout (Program.identity Stack))

/-- The top packet record program reads the top record of the stack. -/
@[simp] theorem stackTopPacketRecordProgram_run
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (default : OriginalMarginalPacketRecord P L)
    (stack : OriginalMarginalPacketStack P L) :
    (stackTopPacketRecordProgram P L default).run stack =
      stack[stack.length - 1]?.getD default := by
  rfl

/-- On a nonempty stack the costed selector returns its actual
last stored record. -/
theorem stackTopPacketRecordProgram_selected
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (default : OriginalMarginalPacketRecord P L)
    (stack : OriginalMarginalPacketStack P L)
    (record : OriginalMarginalPacketRecord P L)
    (hselected : stack[stack.length - 1]? = some record) :
    (stackTopPacketRecordProgram P L default).run stack =
      record := by
  rw [stackTopPacketRecordProgram_run, hselected]
  rfl

/-- One fixed raw lower-frame printer takes the checked CSP and
packet stack as its entire runtime input. The proof of source-built
provenance is not an encoded input. -/
noncomputable def sourcePaidStackRawLowerFrameProgram
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (default : OriginalMarginalPacketRecord P L) :
    Program (CheckedRawCSP L ×
      OriginalMarginalPacketStack P L)
      ((CheckedRawCSP L × ℕ) × SplitLocalClassState d)
      (prodBitEncoding (checkedRawCSPBitEncoding L)
        (originalMarginalPacketStackEncoding P L))
      (prodBitEncoding
        (prodBitEncoding
          (checkedRawCSPBitEncoding L) natBitEncoding)
        (splitLocalClassStateEncoding d)) := by
  let C := checkedRawCSPBitEncoding L
  let Stack := originalMarginalPacketStackEncoding P L
  let stack : Program _ (OriginalMarginalPacketStack P L)
      (prodBitEncoding C Stack) Stack :=
    projectSecond C Stack
  exact (packetRecordLowerRawSourceProgram P L fallback
    operation).comp
      ((stackTopPacketRecordProgram P L default).comp stack)

/-- The lower frame program reads the lower frame from the stored top packet. -/
@[simp] theorem sourcePaidStackRawLowerFrameProgram_run
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (default : OriginalMarginalPacketRecord P L)
    (input : CheckedRawCSP L)
    (stack : OriginalMarginalPacketStack P L) :
    (sourcePaidStackRawLowerFrameProgram P L fallback
      operation default).run (input, stack) =
      (packetRecordLowerRawSourceProgram P L fallback
        operation).run
          ((stackTopPacketRecordProgram P L default).run
            stack) := by
  rfl

/-- The lower frame's stored base advances the runtime top index.
The source-built stack invariant supplies that top record's base. -/
theorem sourcePaidStackRawLowerFrameProgram_base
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
  have hbase := isSourceBuiltPacketRecordAt_base P L
    hfinite fallback operation hmalTsev input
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
theorem sourcePaidStackRawLowerFrameProgram_frame
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (certificate : FiniteTypeStructuralCertificate P L)
    (hfinite : L.FiniteFrameAt (d * d))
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
    (hbuilt : IsSourceBuiltPacketStack P L hfinite fallback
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
  have hframe := sourceBuiltPacketRecord_lowerFrame
    P L certificate hfinite fallback operation hmalTsev
    hcommon scalar scalarConstant exponent houtput
    rayReset cacheReset classReset source input rowArity
    suffix hbase hhigh hlow
  change (∀ row ∈
      (packetRecordDescendingFrameProgram P L fallback
        operation).run
          ((sourceBuiltCompletedPacketRecordProgramAt P L
            hfinite fallback operation hmalTsev scalar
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
            ((sourceBuiltCompletedPacketRecordProgramAt P L
              hfinite fallback operation hmalTsev scalar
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
theorem sourcePaidStackRawLowerFrameProgram_rows_le_source
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (certificate : FiniteTypeStructuralCertificate P L)
    (hfinite : L.FiniteFrameAt (d * d))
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
    (hbuilt : IsSourceBuiltPacketStack P L hfinite fallback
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
    sourceBuiltPacketRecord_lowerFrame_rows_le_source
      P L certificate hfinite fallback operation hmalTsev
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
