module

public import SymPlGH.Problem.CaiChenPaper.CaiChenPaperBOCertifiedSuccessorCappedFold
public import SymPlGH.Problem.CaiChenPaper.CaiChenPaperBOSourcePaidAdaptiveRootPreservation
public import SymPlGH.Problem.CaiChenSource.CaiChenSourcePaidAdaptivePhysicalAction

/-!
# Exact root and action on a semantic BO successor frame

The lower-frame contract and paper BO suffice for one-step root
preservation and literal physical action.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Core
open SymPlGH.Statement
open SymPlGH.Complexity.Structured

/-- Under block orthogonality, a successor step keeps the root exact. -/
theorem IsCertifiedSourcePaidSuccessorLowerFrame.step_rootExact_of_paperBO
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
    (source : CertifiedSourcePaidSuccessorSource P L fallback
      operation defaultRecord)
    (state : SourcePaidAdaptivePhysicalFullState P L fallback
      operation)
    (hstate : let frame :=
        (certifiedSourcePaidSuccessorFrameProgram P L fallback
          operation defaultRecord).run source
      IsCertifiedSourcePaidAdaptiveFoldState P L fallback
        operation source.val
        (source.property.count P L fallback operation
          defaultRecord source.val)
        frame.2.1 frame.2.2 default state)
    (hroot : let frame :=
        (certifiedSourcePaidSuccessorFrameProgram P L fallback
          operation defaultRecord).run source
      IsExactSourcePaidAdaptiveRootOutput P L fallback
        operation source.val
        (source.property.count P L fallback operation
          defaultRecord source.val)
        frame.2.1 frame.2.2 state) :
    let frame := (certifiedSourcePaidSuccessorFrameProgram
      P L fallback operation defaultRecord).run source
    IsExactSourcePaidAdaptiveRootOutput P L fallback operation
      source.val
      (source.property.count P L fallback operation
        defaultRecord source.val)
      frame.2.1 frame.2.2
      ((sourcePaidAdaptivePhysicalStepProgram P L fallback
        operation default capConstant capExponent).run state) := by
  let frame := (certifiedSourcePaidSuccessorFrameProgram P L
    fallback operation defaultRecord).run source
  let scalar : Program
      (OriginalMarginalRowContext P L × Fin d) P.K
      (prodBitEncoding
        (originalMarginalRowContextEncoding P L)
        (finBitEncoding d)) P.bitEncoding :=
    constant _ P.bitEncoding 0
  exact sourcePaidAdaptivePhysicalStepProgram_preserves_rootExact_of_paperBO
    P L hBO fallback operation default hmalTsev scalar
    capConstant capExponent hexactRow source.val
    (source.property.count P L fallback operation defaultRecord
      source.val)
    (source.property.preserves P L fallback operation hcommon
      defaultRecord source.val)
    frame.2.1 source.property.markers frame.2.2
    source.property.rowsWidth source.property.frame state hstate
    hroot

/-- Under block orthogonality, a successor step from a certified lower frame performs an adaptive
    physical action, with some numbers of calls and misses. -/
theorem IsCertifiedSourcePaidSuccessorLowerFrame.step_action_of_paperBO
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
    (source : CertifiedSourcePaidSuccessorSource P L fallback
      operation defaultRecord)
    (state : SourcePaidAdaptivePhysicalFullState P L fallback
      operation)
    (hstate : let frame :=
        (certifiedSourcePaidSuccessorFrameProgram P L fallback
          operation defaultRecord).run source
      IsCertifiedSourcePaidAdaptiveFoldState P L fallback
        operation source.val
        (source.property.count P L fallback operation
          defaultRecord source.val)
        frame.2.1 frame.2.2 default state)
    (hnonempty : state.2.2.1.1 ≠ []) :
    ∃ calls misses,
      AdaptivePhysicalAction d
        (sourcePaidSuccessorPrefixArity P L fallback operation
          source.val) state.2.2
        ((sourcePaidAdaptivePhysicalStepProgram P L fallback
          operation default capConstant capExponent).run
            state).2.2
        calls misses := by
  let frame := (certifiedSourcePaidSuccessorFrameProgram P L
    fallback operation defaultRecord).run source
  have hpost := source.property.step_certified_of_paperBO P L hBO
    fallback operation hmalTsev hcommon defaultRecord default
    capConstant capExponent hexactRow source.val state hstate
  exact sourcePaidAdaptivePhysicalStepProgram_certified_action
    P L fallback operation default capConstant capExponent
    source.val
    (source.property.count P L fallback operation defaultRecord
      source.val)
    frame.2.1 source.property.markers frame.2.2
    state hstate hnonempty hpost


end SymPlGH.Problem.CaiChen
