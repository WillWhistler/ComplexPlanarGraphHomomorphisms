module

public import SymPlGH.Problem.CaiChenSource.CaiChenSourcePaidSuccessorOriginalRaySource
public import SymPlGH.Problem.CaiChen.CaiChenUniformPacketRecord

/-!
# Completed source-paid successor packet record

The completed stack-aware ray table, ambient frame, and fresh type
cache produce the public physical packet record. The tagged class
sweep is stored once and later scalar requests only read its bytes.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Statement
open SymPlGH.Complexity.Structured

section

variable {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (default : Fin d)
    (capConstant capExponent : ℕ)
    (hexactRow : ∀ (source : SourcePaidPacketStackSource P L
          fallback operation)
        (pre : List (Fin d)),
      (pre.length + 1) + source.val.2.length =
        source.val.1.val.variableCount →
      (sourcePaidSuccessorRowProgram P L fallback operation
        capConstant capExponent).run (source, pre) =
        List.ofFn (fun colour : Fin d =>
          suffixMarginal (rawListWeight L source.val.1)
            source.val.2.length (pre ++ [colour])))
    (reset : PhysicalTypeSearchFullState
      (NumericSwapSequenceContext
        (SourcePaidSuccessorCompleteRayTable P L fallback
          operation)) d)

/-- Retain the physical source, ambient frame, and type cache in the
public packet-record layout. -/
noncomputable def sourcePaidSuccessorPhysicalRecordProgram :
    Program
      (SourcePaidSuccessorClassRetained P L fallback operation)
      (OriginalMarginalPhysicalRecord P L)
      (sourcePaidSuccessorClassRetainedEncoding P L
        fallback operation)
      (originalMarginalPhysicalRecordEncoding P L) := by
  let Source := sourcePaidSuccessorCompleteRayTableEncoding
    P L fallback operation
  let Raw := originalRaySourceEncoding P L
  let State := splitLocalClassStateEncoding d
  let Cache := splitLocalClassCacheEncoding d
  let Tail := prodBitEncoding State Cache
  let In := sourcePaidSuccessorClassRetainedEncoding P L
    fallback operation
  let table : Program _
      (SourcePaidSuccessorCompleteRayTable P L fallback
        operation) In Source :=
    projectFirst Source Tail
  let tail : Program _
      (SplitLocalClassState d × SplitLocalClassCache d)
      In Tail :=
    projectSecond Source Tail
  let raw : Program _ (OriginalRaySource P L) In Raw :=
    (sourcePaidSuccessorOriginalRaySourceProgram P L
      fallback operation).comp table
  exact raw.fanout tail

/-- The physical record program computes the successor physical record. -/
@[simp] theorem sourcePaidSuccessorPhysicalRecordProgram_run
    (retained : SourcePaidSuccessorClassRetained P L
      fallback operation) :
    (sourcePaidSuccessorPhysicalRecordProgram P L fallback
      operation).run retained =
      (SourcePaidSuccessorCompleteRayTable.toOriginalRaySource
        P L fallback operation retained.1,
        retained.2) := by
  apply Prod.ext
  · apply Subtype.ext
    rfl
  · rfl

/-- Print one full scalar-independent packet record at the current
runtime successor split. -/
noncomputable def sourcePaidSuccessorPacketRecordProgram :
    Program
      (SourcePaidSuccessorClassRetained P L fallback operation)
      (OriginalMarginalPacketRecord P L)
      (sourcePaidSuccessorClassRetainedEncoding P L
        fallback operation)
      (originalMarginalPacketRecordEncoding P L) :=
  (sourcePaidSuccessorPhysicalRecordProgram P L fallback
    operation).fanout
    (sourcePaidSuccessorClassSweepProgram P L fallback
      operation default capConstant capExponent hexactRow
      reset)

/-- The successor packet record program computes the completed successor packet record. -/
@[simp] theorem sourcePaidSuccessorPacketRecordProgram_run
    (retained : SourcePaidSuccessorClassRetained P L
      fallback operation) :
    (sourcePaidSuccessorPacketRecordProgram P L fallback
      operation default capConstant capExponent hexactRow
      reset).run retained =
      ((SourcePaidSuccessorCompleteRayTable.toOriginalRaySource
          P L fallback operation retained.1,
          retained.2),
        (sourcePaidSuccessorClassSweepProgram P L fallback
          operation default capConstant capExponent
          hexactRow reset).run retained) := by
  simp [sourcePaidSuccessorPacketRecordProgram]

end

end SymPlGH.Problem.CaiChen
