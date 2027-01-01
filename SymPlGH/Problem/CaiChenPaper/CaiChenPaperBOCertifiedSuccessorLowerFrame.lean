module

public import SymPlGH.Problem.CaiChen.CaiChenCertifiedSuccessorLowerFrame
public import SymPlGH.Problem.CaiChenPaper.CaiChenPaperBOSourcePaidAdaptivePhysicalCertified
public import SymPlGH.Problem.CaiChenPaper.CaiChenPaperBOSourcePaidAdaptiveOriginalSourceCap

/-!
# Semantic successor frame under paper BO

A certified lower frame supplies the controller's support resources.
Paper BO supplies ray capacity for its original-input state bound.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Core
open SymPlGH.Statement
open SymPlGH.Complexity.Structured

/-- Under the paper's Block Orthogonality, one step from a certified lower frame gives a certified
    lower frame. -/
theorem IsCertifiedSourcePaidSuccessorLowerFrame.step_certified_of_paperBO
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
    (source : SourcePaidPacketStackSource P L fallback
      operation)
    (hframe : IsCertifiedSourcePaidSuccessorLowerFrame P L
      fallback operation defaultRecord source)
    (state : SourcePaidAdaptivePhysicalFullState P L fallback
      operation)
    (hstate : let lower :=
        (sourcePaidStackRawLowerFrameProgram P L fallback
          operation defaultRecord).run source.val
      IsCertifiedSourcePaidAdaptiveFoldState P L fallback
        operation source
        (hframe.count P L fallback operation defaultRecord source)
        lower.2.1 lower.2.2 default state) :
    let lower :=
      (sourcePaidStackRawLowerFrameProgram P L fallback
        operation defaultRecord).run source.val
    IsCertifiedSourcePaidAdaptiveFoldState P L fallback
      operation source
      (hframe.count P L fallback operation defaultRecord source)
      lower.2.1 lower.2.2 default
      ((sourcePaidAdaptivePhysicalStepProgram P L fallback
        operation default capConstant capExponent).run state) := by
  let lower := (sourcePaidStackRawLowerFrameProgram P L
    fallback operation defaultRecord).run source.val
  let scalar : Program
      (OriginalMarginalRowContext P L × Fin d) P.K
      (prodBitEncoding
        (originalMarginalRowContextEncoding P L)
        (finBitEncoding d)) P.bitEncoding :=
    constant _ P.bitEncoding 0
  exact sourcePaidAdaptivePhysicalStepProgram_certified_of_paperBO
    P L hBO fallback operation default hmalTsev scalar
    capConstant capExponent hexactRow source
    (hframe.count P L fallback operation defaultRecord source)
    (hframe.preserves P L fallback operation hcommon
      defaultRecord source)
    lower.2.1 hframe.markers lower.2.2 hframe.rowsWidth
    hframe.frame state hstate

/-- The same semantic frame properties suffice for the original-CSP
bit allowance of every certified mutable adaptive state. -/
theorem IsCertifiedSourcePaidSuccessorLowerFrame.state_size_le_source_of_paperBO
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (hBO : HasPaperPurifiedBO P L)
    (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (defaultRecord : OriginalMarginalPacketRecord P L)
    (source : SourcePaidPacketStackSource P L fallback
      operation)
    (hframe : IsCertifiedSourcePaidSuccessorLowerFrame P L
      fallback operation defaultRecord source)
    (registry : ActualMarginalRayRegistry P
      (originalSplitMarginal P L
        (source.val.1, source.val.2.length)
        (hframe.count P L fallback operation defaultRecord
          source)))
    (stack : List (PhysicalTypeStackFrame d))
    (hstack : IsBoundedPhysicalTypeStack d
      (sourcePaidSuccessorPrefixArity P L fallback operation
        source) stack)
    (cache : List (List (List (Fin d))))
    (hcache : IsExactAdaptiveTypeCache P
      (originalSplitMarginal P L
        (source.val.1, source.val.2.length)
        (hframe.count P L fallback operation defaultRecord
          source))
      registry cache)
    (lastRow : List (Fin d))
    (hlast : lastRow.Nodup) :
    let lower := (sourcePaidStackRawLowerFrameProgram P L
      fallback operation defaultRecord).run source.val
    (sourcePaidAdaptivePhysicalFullStateEncoding P L fallback
      operation).size
        ((source, lower.2),
          (registry.rows.map List.ofFn,
            ((stack, cache), lastRow))) ≤
      sourcePaidAdaptivePhysicalOriginalSourceBudget P L
        ((checkedRawCSPBitEncoding L).size source.val.1) := by
  let lower := (sourcePaidStackRawLowerFrameProgram P L
    fallback operation defaultRecord).run source.val
  exact sourcePaidAdaptivePhysicalFullState_size_le_originalSourceBudget_of_paperBO
    P L hBO fallback operation source
    (hframe.count P L fallback operation defaultRecord source)
    lower.2.1 hframe.markers lower.2.2 hframe.rowsBound
    (by
      intro row hmem
      rw [hframe.markers]
      exact hframe.rowsWidth row hmem)
    registry stack hstack cache hcache lastRow hlast

end SymPlGH.Problem.CaiChen
