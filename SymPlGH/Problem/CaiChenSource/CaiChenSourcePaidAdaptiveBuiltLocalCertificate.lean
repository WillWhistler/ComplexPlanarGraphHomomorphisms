module

public import SymPlGH.Problem.CaiChenSource.CaiChenSourcePaidAdaptiveCertifiedTable
public import SymPlGH.Problem.CaiChenSource.CaiChenSourcePaidAdaptiveBuiltAction

/-!
# Packet-derived local certificate for adaptive successor search

The actual source-built packet supplies the lower frame and exact
current split. The proved controller transition and physical action
discharge two of the three local obligations for the complete-table
theorem. The remaining field states exact weighted-root preservation
by one concrete controller step.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Core
open SymPlGH.Statement
open SymPlGH.Complexity.Structured

/-- A source-built successor packet and an exact fixed row printer
give the complete local controller certificate once exact weighted
root preservation is established for one step. -/
theorem builtSourcePaidAdaptiveLocalCertificate_of_rootPreservation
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
    (hrootStep : ∀ state : SourcePaidAdaptivePhysicalFullState P L
      fallback operation,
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
          operation default capConstant capExponent).run state)) :
    SourcePaidAdaptiveLocalCertificate P L hfinite fallback
      operation hmalTsev defaultRecord default capConstant
      capExponent source := by
  refine ⟨?_, hrootStep, ?_⟩
  · intro state
    dsimp only
    intro hstate
    exact builtSourcePaidAdaptivePhysicalStep_certified P L
      certificate hfinite fallback operation hmalTsev
      hcommon defaultRecord default capConstant capExponent
      hexactRow source state hstate
  · intro state
    dsimp only
    intro hstate hnonempty
    exact builtSourcePaidAdaptivePhysicalStep_action P L
      certificate hfinite fallback operation hmalTsev
      hcommon defaultRecord default capConstant capExponent
      hexactRow source state hstate hnonempty

end SymPlGH.Problem.CaiChen
