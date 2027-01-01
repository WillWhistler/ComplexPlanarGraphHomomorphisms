module

public import SymPlGH.Problem.CaiChenSource.CaiChenSourcePaidAdaptivePhysicalAction
public import SymPlGH.Problem.CaiChenSource.CaiChenSourcePaidAdaptiveBuiltCertifiedStep

/-!
# Literal action for the packet-derived successor controller

The stored source-built packet supplies the current split, lower
Mal'tsev frame, and common preservation theorem. Under exactness of
the fixed successor-row program, every nonempty concrete controller
step emits one certified physical action.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Core
open SymPlGH.Statement
open SymPlGH.Complexity.Structured

/-- The actual source-built successor controller emits a literal
rank-decreasing physical action at every nonempty certified state. -/
theorem builtSourcePaidAdaptivePhysicalStep_action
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
    (source : BuiltSourcePaidSuccessorSource P L hfinite
      fallback operation hmalTsev)
    (state : SourcePaidAdaptivePhysicalFullState P L fallback
      operation)
    (hstate : let frame :=
        (builtSourcePaidSuccessorFrameProgram P L hfinite
          fallback operation hmalTsev defaultRecord).run source
      IsCertifiedSourcePaidAdaptiveFoldState P L fallback
        operation source.val
        (builtSourcePaidSuccessorSource_count P L hfinite
          fallback operation hmalTsev source)
        frame.2.1 frame.2.2 default state)
    (hnonempty : state.2.2.1.1 ≠ []) :
    ∃ calls misses,
      AdaptivePhysicalAction d
        (sourcePaidSuccessorPrefixArity P L fallback operation
          source.val)
        state.2.2
        ((sourcePaidAdaptivePhysicalStepProgram P L fallback
          operation default capConstant capExponent).run
            state).2.2
        calls misses := by
  let frame := (builtSourcePaidSuccessorFrameProgram P L hfinite
    fallback operation hmalTsev defaultRecord).run source
  have hpost := builtSourcePaidAdaptivePhysicalStep_certified
    P L certificate hfinite fallback operation hmalTsev
    hcommon defaultRecord default capConstant capExponent
    hexactRow source state hstate
  exact sourcePaidAdaptivePhysicalStepProgram_certified_action
    P L fallback operation default capConstant capExponent
    source.val
    (builtSourcePaidSuccessorSource_count P L hfinite fallback
      operation hmalTsev source)
    frame.2.1
    (builtSourcePaidSuccessorFrameProgram_markers P L hfinite
      fallback operation hmalTsev defaultRecord source)
    frame.2.2 state hstate hnonempty hpost

end SymPlGH.Problem.CaiChen
