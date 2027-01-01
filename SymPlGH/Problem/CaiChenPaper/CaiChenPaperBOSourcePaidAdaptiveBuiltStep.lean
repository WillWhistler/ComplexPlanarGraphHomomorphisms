module

public import SymPlGH.Problem.CaiChenPaper.CaiChenPaperBOSourcePaidAdaptivePhysicalCertified
public import SymPlGH.Problem.CaiChenPaper.CaiChenPaperBOSourcePaidAdaptiveRootPreservation
public import SymPlGH.Problem.CaiChenPaper.CaiChenPaperBOBuiltSuccessorSource
public import SymPlGH.Problem.CaiChenSource.CaiChenSourcePaidAdaptivePhysicalAction

/-!
# Packet-derived adaptive physical step under paper BO

The certified successor packet supplies the current split, preserved
support, and lower Mal'tsev frame for the physical controller.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Core
open SymPlGH.Statement
open SymPlGH.Complexity.Structured

/-- Under block orthogonality, an adaptive step keeps the state certified. -/
theorem paperBOBuiltSourcePaidAdaptivePhysicalStep_certified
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
    (defaultRecord : OriginalMarginalPacketRecord P L)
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
    (source : PaperBOBuiltSourcePaidSuccessorSource P L hBO
      fallback operation hmalTsev)
    (state : SourcePaidAdaptivePhysicalFullState P L fallback
      operation)
    (hstate : let frame :=
        (paperBOBuiltSourcePaidSuccessorFrameProgram P L hBO
          fallback operation hmalTsev defaultRecord).run source
      IsCertifiedSourcePaidAdaptiveFoldState P L fallback
        operation source.val
        (paperBOBuiltSourcePaidSuccessorSource_count P L hBO
          fallback operation hmalTsev source)
        frame.2.1 frame.2.2 default state) :
    let frame :=
      (paperBOBuiltSourcePaidSuccessorFrameProgram P L hBO
        fallback operation hmalTsev defaultRecord).run source
    IsCertifiedSourcePaidAdaptiveFoldState P L fallback
      operation source.val
      (paperBOBuiltSourcePaidSuccessorSource_count P L hBO
        fallback operation hmalTsev source)
      frame.2.1 frame.2.2 default
      ((sourcePaidAdaptivePhysicalStepProgram P L fallback
        operation default capConstant capExponent).run state) := by
  let frame := (paperBOBuiltSourcePaidSuccessorFrameProgram P L hBO
    fallback operation hmalTsev defaultRecord).run source
  let scalar : Program
      (OriginalMarginalRowContext P L × Fin d) P.K
      (prodBitEncoding
        (originalMarginalRowContextEncoding P L)
        (finBitEncoding d)) P.bitEncoding :=
    constant _ P.bitEncoding 0
  exact sourcePaidAdaptivePhysicalStepProgram_certified_of_paperBO
    P L hBO fallback operation default hmalTsev scalar
    capConstant capExponent hexactRow source.val
    (paperBOBuiltSourcePaidSuccessorSource_count P L hBO
      fallback operation hmalTsev source)
    (paperBOBuiltSourcePaidSuccessorSource_preserves P L hBO
      fallback operation hmalTsev hcommon source)
    frame.2.1
    (paperBOBuiltSourcePaidSuccessorFrameProgram_markers P L hBO
      fallback operation hmalTsev defaultRecord source)
    frame.2.2
    (paperBOBuiltSourcePaidSuccessorFrameProgram_rows_width P L
      hBO fallback operation hmalTsev hcommon defaultRecord
      source)
    (paperBOBuiltSourcePaidSuccessorFrameProgram_frame P L hBO
      fallback operation hmalTsev hcommon defaultRecord
      source) state hstate

/-- Under block orthogonality, an adaptive step keeps the root exact. -/
theorem paperBOBuiltSourcePaidAdaptivePhysicalStep_rootExact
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
    (defaultRecord : OriginalMarginalPacketRecord P L)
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
    (source : PaperBOBuiltSourcePaidSuccessorSource P L hBO
      fallback operation hmalTsev)
    (state : SourcePaidAdaptivePhysicalFullState P L fallback
      operation)
    (hstate : let frame :=
        (paperBOBuiltSourcePaidSuccessorFrameProgram P L hBO
          fallback operation hmalTsev defaultRecord).run source
      IsCertifiedSourcePaidAdaptiveFoldState P L fallback
        operation source.val
        (paperBOBuiltSourcePaidSuccessorSource_count P L hBO
          fallback operation hmalTsev source)
        frame.2.1 frame.2.2 default state)
    (hroot : let frame :=
        (paperBOBuiltSourcePaidSuccessorFrameProgram P L hBO
          fallback operation hmalTsev defaultRecord).run source
      IsExactSourcePaidAdaptiveRootOutput P L fallback
        operation source.val
        (paperBOBuiltSourcePaidSuccessorSource_count P L hBO
          fallback operation hmalTsev source)
        frame.2.1 frame.2.2 state) :
    let frame :=
      (paperBOBuiltSourcePaidSuccessorFrameProgram P L hBO
        fallback operation hmalTsev defaultRecord).run source
    IsExactSourcePaidAdaptiveRootOutput P L fallback
      operation source.val
      (paperBOBuiltSourcePaidSuccessorSource_count P L hBO
        fallback operation hmalTsev source)
      frame.2.1 frame.2.2
      ((sourcePaidAdaptivePhysicalStepProgram P L fallback
        operation default capConstant capExponent).run state) := by
  let frame := (paperBOBuiltSourcePaidSuccessorFrameProgram P L hBO
    fallback operation hmalTsev defaultRecord).run source
  let scalar : Program
      (OriginalMarginalRowContext P L × Fin d) P.K
      (prodBitEncoding
        (originalMarginalRowContextEncoding P L)
        (finBitEncoding d)) P.bitEncoding :=
    constant _ P.bitEncoding 0
  exact sourcePaidAdaptivePhysicalStepProgram_preserves_rootExact_of_paperBO
    P L hBO fallback operation default hmalTsev scalar
    capConstant capExponent hexactRow source.val
    (paperBOBuiltSourcePaidSuccessorSource_count P L hBO
      fallback operation hmalTsev source)
    (paperBOBuiltSourcePaidSuccessorSource_preserves P L hBO
      fallback operation hmalTsev hcommon source)
    frame.2.1
    (paperBOBuiltSourcePaidSuccessorFrameProgram_markers P L hBO
      fallback operation hmalTsev defaultRecord source)
    frame.2.2
    (paperBOBuiltSourcePaidSuccessorFrameProgram_rows_width P L
      hBO fallback operation hmalTsev hcommon defaultRecord
      source)
    (paperBOBuiltSourcePaidSuccessorFrameProgram_frame P L hBO
      fallback operation hmalTsev hcommon defaultRecord
      source) state hstate hroot

/-- Under block orthogonality, an adaptive step from a certified state performs an adaptive
    physical action, with some numbers of calls and misses. -/
theorem paperBOBuiltSourcePaidAdaptivePhysicalStep_action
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
    (defaultRecord : OriginalMarginalPacketRecord P L)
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
    (source : PaperBOBuiltSourcePaidSuccessorSource P L hBO
      fallback operation hmalTsev)
    (state : SourcePaidAdaptivePhysicalFullState P L fallback
      operation)
    (hstate : let frame :=
        (paperBOBuiltSourcePaidSuccessorFrameProgram P L hBO
          fallback operation hmalTsev defaultRecord).run source
      IsCertifiedSourcePaidAdaptiveFoldState P L fallback
        operation source.val
        (paperBOBuiltSourcePaidSuccessorSource_count P L hBO
          fallback operation hmalTsev source)
        frame.2.1 frame.2.2 default state)
    (hnonempty : state.2.2.1.1 ≠ []) :
    ∃ calls misses,
      AdaptivePhysicalAction d
        (sourcePaidSuccessorPrefixArity P L fallback operation
          source.val) state.2.2
        ((sourcePaidAdaptivePhysicalStepProgram P L fallback
          operation default capConstant capExponent).run state).2.2
        calls misses := by
  let frame := (paperBOBuiltSourcePaidSuccessorFrameProgram P L hBO
    fallback operation hmalTsev defaultRecord).run source
  have hpost := paperBOBuiltSourcePaidAdaptivePhysicalStep_certified
    P L hBO fallback operation hmalTsev hcommon defaultRecord
    default capConstant capExponent hexactRow source state hstate
  exact sourcePaidAdaptivePhysicalStepProgram_certified_action
    P L fallback operation default capConstant capExponent
    source.val
    (paperBOBuiltSourcePaidSuccessorSource_count P L hBO fallback
      operation hmalTsev source)
    frame.2.1
    (paperBOBuiltSourcePaidSuccessorFrameProgram_markers P L hBO
      fallback operation hmalTsev defaultRecord source)
    frame.2.2 state hstate hnonempty hpost

end SymPlGH.Problem.CaiChen
