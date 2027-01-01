module

public import SymPlGH.Problem.CaiChenPaper.CaiChenPaperBOCertifiedSuccessorCompletion
public import SymPlGH.Problem.CaiChen.CaiChenCertifiedSuccessorRootFold

/-!
# Exact root through a semantic BO successor search

The certified lower frame gives an exact initial root, and each
physical action preserves it.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Statement
open SymPlGH.Complexity.Structured
open SymPlGH.Complexity.TM2ThreadedListFold

/-- Under block orthogonality, the adaptive steps keep the root exact along every prefix. -/
theorem certifiedSourcePaidAdaptiveStepClient_rootExact_prefix_of_paperBO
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
    (consumed : List Unit) :
    let frame := (certifiedSourcePaidSuccessorFrameProgram P L
      fallback operation defaultRecord).run source
    IsExactSourcePaidAdaptiveRootOutput P L fallback operation
      source.val
      (source.property.count P L fallback operation
        defaultRecord source.val)
      frame.2.1 frame.2.2
      (stateAfter
        (sourcePaidAdaptiveStepClientProgram P L fallback
          operation default capConstant capExponent).run
        ((sourcePaidAdaptiveInitialStateProgram P L fallback
          operation).run frame) consumed) := by
  induction consumed using List.reverseRecOn with
  | nil =>
      simpa only [stateAfter_nil,
        certifiedSourcePaidSuccessorFrameProgram_run] using
        sourcePaidAdaptiveInitialStateProgram_rootExact P L
          fallback operation source.val
          (source.property.count P L fallback operation
            defaultRecord source.val)
          _ _ source.property.frame
  | append_singleton consumed0 marker ih =>
      dsimp only
      rw [stateAfter_append_singleton,
        sourcePaidAdaptiveStepClientProgram_run]
      have hcertified :=
        certifiedSourcePaidAdaptiveStepClient_certified_prefix_of_paperBO
          P L hBO fallback operation hmalTsev hcommon
          defaultRecord default capConstant capExponent
          hexactRow source consumed0
      exact IsCertifiedSourcePaidSuccessorLowerFrame.step_rootExact_of_paperBO
        P L hBO fallback operation hmalTsev hcommon
        defaultRecord default capConstant capExponent hexactRow
        source _ hcertified ih


end SymPlGH.Problem.CaiChen
