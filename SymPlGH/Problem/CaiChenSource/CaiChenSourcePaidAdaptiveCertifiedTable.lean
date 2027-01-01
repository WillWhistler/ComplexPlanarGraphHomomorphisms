module

public import SymPlGH.Problem.CaiChenSource.CaiChenSourcePaidAdaptiveRootFold
public import SymPlGH.Problem.CaiChenSource.CaiChenSourcePaidAdaptiveCertifiedCompletion

/-!
# Complete successor ray table from the source-paid controller

The local physical controller must preserve the exact adaptive
state, preserve its weighted root return, and emit one literal
physical action at every nonempty call stack. With precisely those
three obligations, the fixed source-paid capped program returns a
complete weighted-ray table at the successor split selected by the
stored packet stack.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Core
open SymPlGH.Statement
open SymPlGH.Complexity.Structured
open SymPlGH.Complexity.TM2ThreadedListFold

/-- Three local obligations for one source-paid adaptive successor
search. Every field is proof-only; the controller Program receives
only the checked CSP and its stored source-built packet stack. -/
structure SourcePaidAdaptiveLocalCertificate
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (hfinite : L.FiniteFrameAt (d * d))
    (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (hmalTsev : IsMalTsev operation)
    (defaultRecord : OriginalMarginalPacketRecord P L)
    (default : Fin d)
    (capConstant capExponent : ℕ)
    (source : BuiltSourcePaidSuccessorSource P L hfinite
      fallback operation hmalTsev) : Prop where
  preservesState : ∀ state : SourcePaidAdaptivePhysicalFullState
      P L fallback operation,
    let frame := (builtSourcePaidSuccessorFrameProgram P L
      hfinite fallback operation hmalTsev defaultRecord).run
        source
    IsCertifiedSourcePaidAdaptiveFoldState P L fallback
      operation source.val
      (builtSourcePaidSuccessorSource_count P L hfinite
        fallback operation hmalTsev source)
      frame.2.1 frame.2.2 default state →
    IsCertifiedSourcePaidAdaptiveFoldState P L fallback
      operation source.val
      (builtSourcePaidSuccessorSource_count P L hfinite
        fallback operation hmalTsev source)
      frame.2.1 frame.2.2 default
      ((sourcePaidAdaptivePhysicalStepProgram P L fallback
        operation default capConstant capExponent).run state)
  preservesRoot : ∀ state : SourcePaidAdaptivePhysicalFullState
      P L fallback operation,
    let frame := (builtSourcePaidSuccessorFrameProgram P L
      hfinite fallback operation hmalTsev defaultRecord).run
        source
    IsCertifiedSourcePaidAdaptiveFoldState P L fallback
      operation source.val
      (builtSourcePaidSuccessorSource_count P L hfinite
        fallback operation hmalTsev source)
      frame.2.1 frame.2.2 default state →
    IsExactSourcePaidAdaptiveRootOutput P L fallback
      operation source.val
      (builtSourcePaidSuccessorSource_count P L hfinite
        fallback operation hmalTsev source)
      frame.2.1 frame.2.2 state →
    IsExactSourcePaidAdaptiveRootOutput P L fallback
      operation source.val
      (builtSourcePaidSuccessorSource_count P L hfinite
        fallback operation hmalTsev source)
      frame.2.1 frame.2.2
      ((sourcePaidAdaptivePhysicalStepProgram P L fallback
        operation default capConstant capExponent).run state)
  physicalAction : ∀ state : SourcePaidAdaptivePhysicalFullState
      P L fallback operation,
    let frame := (builtSourcePaidSuccessorFrameProgram P L
      hfinite fallback operation hmalTsev defaultRecord).run
        source
    IsCertifiedSourcePaidAdaptiveFoldState P L fallback
      operation source.val
      (builtSourcePaidSuccessorSource_count P L hfinite
        fallback operation hmalTsev source)
      frame.2.1 frame.2.2 default state →
    state.2.2.1.1 ≠ [] →
    ∃ calls misses,
      AdaptivePhysicalAction d
        (sourcePaidSuccessorPrefixArity P L fallback
          operation source.val) state.2.2
        ((sourcePaidAdaptivePhysicalStepProgram P L fallback
          operation default capConstant capExponent).run state).2.2
        calls misses

/-- The actual fixed source-paid capped Program prints a complete
ray table at the runtime successor marginal. Its input contains no
ray table, runtime scalar Program, or polynomial cap advice. -/
theorem sourcePaidAdaptiveSourceCappedFoldProgram_completeTable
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
    (defaultRecord : OriginalMarginalPacketRecord P L)
    (default : Fin d)
    (capConstant capExponent : ℕ)
    (reset : SourcePaidAdaptivePhysicalFullState P L fallback
      operation)
    (source : BuiltSourcePaidSuccessorSource P L hfinite
      fallback operation hmalTsev)
    (hlocal : SourcePaidAdaptiveLocalCertificate P L hfinite
      fallback operation hmalTsev defaultRecord default
        capConstant capExponent source) :
    IsCompleteRayClassTable P
      (sourcePaidSuccessorPrefixArity P L fallback operation)
      (SourcePaidSuccessorRowSupported P L fallback operation)
      (sourcePaidSuccessorRowValue P L fallback operation)
      (source.val,
        ((sourcePaidAdaptiveSourceCappedFoldProgram P L hfinite
          fallback operation hmalTsev defaultRecord default
          capConstant capExponent reset).run source).2.2.1) := by
  let frame := (builtSourcePaidSuccessorFrameProgram P L hfinite
    fallback operation hmalTsev defaultRecord).run source
  let initial := (sourcePaidAdaptiveInitialStateProgram P L
    fallback operation).run frame
  let actions := (adaptivePhysicalSearchMarkersProgram
    (sourcePaidPacketStackSourceEncoding P L fallback
      operation) d).run frame
  let final := foldWords
    (sourcePaidAdaptiveStepClientProgram P L fallback
      operation default capConstant capExponent).run
    (initial, actions)
  have hroot : IsExactSourcePaidAdaptiveRootOutput P L
      fallback operation source.val
      (builtSourcePaidSuccessorSource_count P L hfinite
        fallback operation hmalTsev source)
      frame.2.1 frame.2.2 final := by
    simpa only [frame, initial, actions, final,
      foldWords_eq_stateAfter] using
      sourcePaidAdaptiveStepClientProgram_rootExact_prefix
        P L certificate hfinite fallback operation hmalTsev
        hcommon defaultRecord default capConstant capExponent
        source hlocal.preservesState hlocal.preservesRoot
        actions
  have hdone : final.2.2.1.1 = [] := by
    simpa only [frame, initial, actions, final] using
      sourcePaidAdaptiveStepClientProgram_certified_complete
        P L hfinite fallback operation hmalTsev
        defaultRecord default capConstant capExponent
        source hlocal.preservesState hlocal.physicalAction
  have htable :=
    hroot.complete_table P L hfinite fallback operation
      source.val
      (builtSourcePaidSuccessorSource_count P L hfinite
        fallback operation hmalTsev source)
      frame.2.1 frame.2.2 final hdone
  have hexact :=
    sourcePaidAdaptiveSourceCappedFoldProgram_exact_of_certified
      P L certificate hfinite fallback operation hmalTsev
      hcommon defaultRecord default capConstant capExponent
      reset source hlocal.preservesState
  rw [hexact]
  exact htable

end SymPlGH.Problem.CaiChen
