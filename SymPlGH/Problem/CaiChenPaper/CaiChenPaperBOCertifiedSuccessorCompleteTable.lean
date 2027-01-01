module

public import SymPlGH.Problem.CaiChen.CaiChenCertifiedSuccessorCompleteTable
public import SymPlGH.Problem.CaiChenPaper.CaiChenPaperBOCertifiedSuccessorRootFold
public import SymPlGH.Problem.CaiChenPaper.CaiChenPaperBOSourcePaidAdaptiveRootOutput

/-!
# Complete successor ray table from a semantic BO frame

The exact weighted root of the capped physical search yields a
complete printed ray table under paper BO.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Statement
open SymPlGH.Complexity.Structured
open SymPlGH.Complexity.TM2ThreadedListFold

/-- Under block orthogonality the capped fold produces a complete ray class table. -/
theorem certifiedSourcePaidAdaptiveCappedFoldProgram_completeTable_of_paperBO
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
    (reset : SourcePaidAdaptivePhysicalFullState P L fallback
      operation)
    (source : CertifiedSourcePaidSuccessorSource P L fallback
      operation defaultRecord) :
    IsCompleteRayClassTable P
      (sourcePaidSuccessorPrefixArity P L fallback operation)
      (SourcePaidSuccessorRowSupported P L fallback operation)
      (sourcePaidSuccessorRowValue P L fallback operation)
      (source.val,
        ((certifiedSourcePaidAdaptiveCappedFoldProgram P L
          fallback operation defaultRecord default capConstant
          capExponent reset).run source).2.2.1) := by
  let frame := (certifiedSourcePaidSuccessorFrameProgram P L
    fallback operation defaultRecord).run source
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
      (source.property.count P L fallback operation
        defaultRecord source.val)
      frame.2.1 frame.2.2 final := by
    simpa only [frame, initial, actions, final,
      foldWords_eq_stateAfter] using
      certifiedSourcePaidAdaptiveStepClient_rootExact_prefix_of_paperBO
        P L hBO fallback operation hmalTsev hcommon
        defaultRecord default capConstant capExponent hexactRow
        source actions
  have hdone : final.2.2.1.1 = [] := by
    simpa only [frame, initial, actions, final] using
      certifiedSourcePaidAdaptiveStepClient_complete_of_paperBO P L hBO
        fallback operation hmalTsev hcommon defaultRecord
        default capConstant capExponent hexactRow source
  have htable :=
    hroot.completeTable_of_paperBO P L hBO fallback operation
      source.val
      (source.property.count P L fallback operation
        defaultRecord source.val)
      frame.2.1 frame.2.2 final hdone
  have hexact := certifiedSourcePaidAdaptiveCappedFoldProgram_exact_of_paperBO
    P L hBO fallback operation hmalTsev hcommon
    defaultRecord default capConstant capExponent hexactRow reset
    source
  rw [hexact]
  exact htable

/-- The fixed capped search prints a complete successor ray table
from any semantically certified lower frame. -/
theorem certifiedSourcePaidAdaptiveCappedFoldProgram_fixed_completeTable_of_paperBO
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
    (source : CertifiedSourcePaidSuccessorSource P L fallback
      operation defaultRecord) :
    IsCompleteRayClassTable P
      (sourcePaidSuccessorPrefixArity P L fallback operation)
      (SourcePaidSuccessorRowSupported P L fallback operation)
      (sourcePaidSuccessorRowValue P L fallback operation)
      (source.val,
        ((certifiedSourcePaidAdaptiveCappedFoldProgramFixed P L
          fallback operation defaultRecord default).run
            source).2.2.1) := by
  exact certifiedSourcePaidAdaptiveCappedFoldProgram_completeTable_of_paperBO
    P L hBO fallback operation hmalTsev hcommon defaultRecord
    default
    (sourcePaidAdaptiveFixedRowCapConstant P L fallback operation)
    (sourcePaidAdaptiveFixedRowCapExponent P L fallback operation)
    (fun source pre hcount =>
      sourcePaidAdaptiveFixedRowCaps_exact P L fallback operation
        source pre hcount)
    (sourcePaidAdaptiveFixedReset P L fallback operation) source


end SymPlGH.Problem.CaiChen
