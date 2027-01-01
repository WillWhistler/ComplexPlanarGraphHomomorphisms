module

public import SymPlGH.Problem.CaiChenPaper.CaiChenPaperBOSourcePaidAdaptiveBuiltStep
public import SymPlGH.Problem.CaiChenPaper.CaiChenPaperBOSourcePaidAdaptiveCertifiedCompletion
public import SymPlGH.Problem.CaiChenPaper.CaiChenPaperBOSourcePaidAdaptiveRootFold
public import SymPlGH.Problem.CaiChenPaper.CaiChenPaperBOSourcePaidAdaptiveRootOutput
public import SymPlGH.Problem.CaiChenSource.CaiChenSourcePaidAdaptiveBuiltTable

/-!
# Complete paper-BO successor table from a source-built packet stack

For each certified nonempty packet stack, the fixed source-capped
physical program prints the complete weighted-ray table at its
successor split. The cap is computed from the original checked CSP.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Core
open SymPlGH.Statement
open SymPlGH.Complexity.Structured
open SymPlGH.Complexity.TM2ThreadedListFold

/-- Under block orthogonality, the capped adaptive fold produces a complete table. -/
theorem paperBOBuiltSourcePaidAdaptiveSourceCappedFoldProgram_completeTable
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
    (reset : SourcePaidAdaptivePhysicalFullState P L fallback
      operation)
    (source : PaperBOBuiltSourcePaidSuccessorSource P L hBO
      fallback operation hmalTsev) :
    IsCompleteRayClassTable P
      (sourcePaidSuccessorPrefixArity P L fallback operation)
      (SourcePaidSuccessorRowSupported P L fallback operation)
      (sourcePaidSuccessorRowValue P L fallback operation)
      (source.val,
        ((paperBOBuiltSourcePaidAdaptiveSourceCappedFoldProgram
          P L hBO fallback operation hmalTsev defaultRecord default
          (sourcePaidAdaptiveFixedRowCapConstant P L fallback
            operation)
          (sourcePaidAdaptiveFixedRowCapExponent P L fallback
            operation) reset).run source).2.2.1) := by
  let c := sourcePaidAdaptiveFixedRowCapConstant P L fallback operation
  let e := sourcePaidAdaptiveFixedRowCapExponent P L fallback operation
  let frame := (paperBOBuiltSourcePaidSuccessorFrameProgram P L hBO
    fallback operation hmalTsev defaultRecord).run source
  let initial := (sourcePaidAdaptiveInitialStateProgram P L
    fallback operation).run frame
  let actions := (adaptivePhysicalSearchMarkersProgram
    (sourcePaidPacketStackSourceEncoding P L fallback
      operation) d).run frame
  let final := foldWords
    (sourcePaidAdaptiveStepClientProgram P L fallback
      operation default c e).run (initial, actions)
  have hexactRow := fun source pre hcount =>
    sourcePaidAdaptiveFixedRowCaps_exact P L fallback operation
      source pre hcount
  have hstep : ∀ state : SourcePaidAdaptivePhysicalFullState P L
      fallback operation,
      let f := (paperBOBuiltSourcePaidSuccessorFrameProgram P L
        hBO fallback operation hmalTsev defaultRecord).run source
      IsCertifiedSourcePaidAdaptiveFoldState P L fallback
        operation source.val
        (paperBOBuiltSourcePaidSuccessorSource_count P L hBO
          fallback operation hmalTsev source)
        f.2.1 f.2.2 default state →
      IsCertifiedSourcePaidAdaptiveFoldState P L fallback
        operation source.val
        (paperBOBuiltSourcePaidSuccessorSource_count P L hBO
          fallback operation hmalTsev source)
        f.2.1 f.2.2 default
        ((sourcePaidAdaptivePhysicalStepProgram P L fallback
          operation default c e).run state) := by
    intro state
    dsimp only
    intro hstate
    exact paperBOBuiltSourcePaidAdaptivePhysicalStep_certified
      P L hBO fallback operation hmalTsev hcommon defaultRecord
      default c e hexactRow source state hstate
  have hrootStep : ∀ state : SourcePaidAdaptivePhysicalFullState P L
      fallback operation,
      let f := (paperBOBuiltSourcePaidSuccessorFrameProgram P L
        hBO fallback operation hmalTsev defaultRecord).run source
      IsCertifiedSourcePaidAdaptiveFoldState P L fallback
        operation source.val
        (paperBOBuiltSourcePaidSuccessorSource_count P L hBO
          fallback operation hmalTsev source)
        f.2.1 f.2.2 default state →
      IsExactSourcePaidAdaptiveRootOutput P L fallback
        operation source.val
        (paperBOBuiltSourcePaidSuccessorSource_count P L hBO
          fallback operation hmalTsev source)
        f.2.1 f.2.2 state →
      IsExactSourcePaidAdaptiveRootOutput P L fallback
        operation source.val
        (paperBOBuiltSourcePaidSuccessorSource_count P L hBO
          fallback operation hmalTsev source)
        f.2.1 f.2.2
        ((sourcePaidAdaptivePhysicalStepProgram P L fallback
          operation default c e).run state) := by
    intro state
    dsimp only
    intro hstate hroot
    exact paperBOBuiltSourcePaidAdaptivePhysicalStep_rootExact
      P L hBO fallback operation hmalTsev hcommon defaultRecord
      default c e hexactRow source state hstate hroot
  have haction : ∀ state : SourcePaidAdaptivePhysicalFullState P L
      fallback operation,
      let f := (paperBOBuiltSourcePaidSuccessorFrameProgram P L
        hBO fallback operation hmalTsev defaultRecord).run source
      IsCertifiedSourcePaidAdaptiveFoldState P L fallback
        operation source.val
        (paperBOBuiltSourcePaidSuccessorSource_count P L hBO
          fallback operation hmalTsev source)
        f.2.1 f.2.2 default state →
      state.2.2.1.1 ≠ [] →
      ∃ calls misses,
        AdaptivePhysicalAction d
          (sourcePaidSuccessorPrefixArity P L fallback
            operation source.val) state.2.2
          ((sourcePaidAdaptivePhysicalStepProgram P L fallback
            operation default c e).run state).2.2
          calls misses := by
    intro state
    dsimp only
    intro hstate hnonempty
    exact paperBOBuiltSourcePaidAdaptivePhysicalStep_action
      P L hBO fallback operation hmalTsev hcommon defaultRecord
      default c e hexactRow source state hstate hnonempty
  have hroot : IsExactSourcePaidAdaptiveRootOutput P L
      fallback operation source.val
      (paperBOBuiltSourcePaidSuccessorSource_count P L hBO
        fallback operation hmalTsev source)
      frame.2.1 frame.2.2 final := by
    simpa only [frame, initial, actions, final,
      foldWords_eq_stateAfter] using
      paperBOBuiltSourcePaidAdaptiveStepClientProgram_rootExact_prefix
        P L hBO fallback operation hmalTsev hcommon
        defaultRecord default c e source hstep hrootStep actions
  have hdone : final.2.2.1.1 = [] := by
    simpa only [frame, initial, actions, final] using
      paperBOBuiltSourcePaidAdaptiveStepClientProgram_certified_complete
        P L hBO fallback operation hmalTsev defaultRecord default
        c e source hstep haction
  have htable :=
    hroot.completeTable_of_paperBO P L hBO fallback operation
      source.val
      (paperBOBuiltSourcePaidSuccessorSource_count P L hBO
        fallback operation hmalTsev source)
      frame.2.1 frame.2.2 final hdone
  have hfold :=
    paperBOBuiltSourcePaidAdaptiveSourceCappedFoldProgram_exact_of_certified
      P L hBO fallback operation hmalTsev hcommon defaultRecord
      default c e reset source hstep
  rw [hfold]
  exact htable

end SymPlGH.Problem.CaiChen
