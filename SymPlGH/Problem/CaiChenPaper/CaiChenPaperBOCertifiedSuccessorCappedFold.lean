module

public import SymPlGH.Problem.CaiChen.CaiChenCertifiedSuccessorCappedFold
public import SymPlGH.Problem.CaiChenPaper.CaiChenPaperBOCertifiedSuccessorLowerFrame

/-!
# Capped search on a semantic successor frame under paper BO

The source-capped program runs on any certified lower frame.
Paper BO bounds its mutable registry and prevents cap overflow.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Core
open SymPlGH.Statement
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open SymPlGH.Complexity.TM2ThreadedListFold

/-- Under block orthogonality the controller states stay within the cap. -/
theorem IsCertifiedSourcePaidSuccessorLowerFrame.state_size_le_cap_of_paperBO
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (hBO : HasPaperPurifiedBO P L)
    (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (defaultRecord : OriginalMarginalPacketRecord P L)
    (default : Fin d)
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
        frame.2.1 frame.2.2 default state) :
    (sourcePaidAdaptiveControllerStateEncoding P L fallback
      operation).size state ≤
      (certifiedSourcePaidAdaptiveCapProgram P L fallback
        operation defaultRecord).run source := by
  let frame := (certifiedSourcePaidSuccessorFrameProgram P L
    fallback operation defaultRecord).run source
  rcases state with
    ⟨static, ⟨printed, ⟨⟨stack, cache⟩, lastRow⟩⟩⟩
  rcases hstate with ⟨hstatic, hOld⟩
  obtain ⟨registry, hsearch, _, _, _, _, hlast⟩ := hOld.2
  obtain ⟨hprinted, hcache, hstack⟩ := hsearch
  dsimp only [Prod.fst, Prod.snd] at hstatic hprinted hcache hstack hlast
  subst static
  subst printed
  have hbound := source.property.state_size_le_source_of_paperBO P L
    hBO fallback operation defaultRecord source.val
    registry stack hstack cache hcache lastRow hlast
  have hcap := sourcePaidAdaptiveOriginalBudget_le_capPolynomial
    P L ((checkedRawCSPBitEncoding L).size source.val.val.1)
  calc
    (sourcePaidAdaptiveControllerStateEncoding P L fallback
      operation).size
      (frame, (registry.rows.map List.ofFn,
        ((stack, cache), lastRow))) ≤
      sourcePaidAdaptivePhysicalOriginalSourceBudget P L
        ((checkedRawCSPBitEncoding L).size source.val.val.1) := by
          simpa only [frame,
            certifiedSourcePaidSuccessorFrameProgram_run,
            Prod.mk.eta] using hbound
    _ ≤ (certifiedSourcePaidAdaptiveCapProgram P L fallback
        operation defaultRecord).run source := by
          rw [certifiedSourcePaidAdaptiveCapProgram_run]
          exact hcap

/-- Every prefix of the actual search schedule preserves certified
state under the semantic lower-frame contract. -/
theorem certifiedSourcePaidAdaptiveStepClient_certified_prefix_of_paperBO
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
    IsCertifiedSourcePaidAdaptiveFoldState P L fallback
      operation source.val
      (source.property.count P L fallback operation
        defaultRecord source.val)
      frame.2.1 frame.2.2 default
      (stateAfter
        (sourcePaidAdaptiveStepClientProgram P L fallback
          operation default capConstant capExponent).run
        ((sourcePaidAdaptiveInitialStateProgram P L fallback
          operation).run frame) consumed) := by
  induction consumed using List.reverseRecOn with
  | nil =>
      simpa only [stateAfter_nil,
        certifiedSourcePaidSuccessorFrameProgram_run] using
        sourcePaidAdaptiveInitialStateProgram_certified P L
          fallback operation source.val
          (source.property.count P L fallback operation
            defaultRecord source.val) _ source.property.markers _
          default
  | append_singleton consumed0 marker ih =>
      dsimp only
      rw [stateAfter_append_singleton,
        sourcePaidAdaptiveStepClientProgram_run]
      exact source.property.step_certified_of_paperBO P L hBO fallback
        operation hmalTsev hcommon defaultRecord default
        capConstant capExponent hexactRow source.val _ ih

/-- The source-generated unary cap never resets a certified search
prefix. The result equals the literal fold over all physical action
markers. -/
theorem certifiedSourcePaidAdaptiveCappedFoldProgram_exact_of_paperBO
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
    let frame := (certifiedSourcePaidSuccessorFrameProgram P L
      fallback operation defaultRecord).run source
    let cap := (certifiedSourcePaidAdaptiveCapProgram P L
      fallback operation defaultRecord).run source
    (certifiedSourcePaidAdaptiveCappedFoldProgram P L fallback
      operation defaultRecord default capConstant capExponent
      reset).run source =
      (cap, foldWords
        (sourcePaidAdaptiveStepClientProgram P L fallback
          operation default capConstant capExponent).run
        ((sourcePaidAdaptiveInitialStateProgram P L fallback
          operation).run frame,
          (adaptivePhysicalSearchMarkersProgram
            (sourcePaidPacketStackSourceEncoding P L fallback
              operation) d).run frame)) := by
  let frame := (certifiedSourcePaidSuccessorFrameProgram P L
    fallback operation defaultRecord).run source
  let cap := (certifiedSourcePaidAdaptiveCapProgram P L
    fallback operation defaultRecord).run source
  have hprefix : ∀ consumed remaining,
      (adaptivePhysicalSearchMarkersProgram
        (sourcePaidPacketStackSourceEncoding P L fallback
          operation) d).run frame = consumed ++ remaining →
      (sourcePaidAdaptiveControllerStateEncoding P L fallback
        operation).size
        (stateAfter
          (sourcePaidAdaptiveStepClientProgram P L fallback
            operation default capConstant capExponent).run
          ((sourcePaidAdaptiveInitialStateProgram P L fallback
            operation).run frame) consumed) ≤ cap := by
    intro consumed remaining _
    exact IsCertifiedSourcePaidSuccessorLowerFrame.state_size_le_cap_of_paperBO
      P L hBO fallback operation defaultRecord default
      source _
      (certifiedSourcePaidAdaptiveStepClient_certified_prefix_of_paperBO
        P L hBO fallback operation hmalTsev hcommon
        defaultRecord default capConstant capExponent hexactRow
        source consumed)
  rw [certifiedSourcePaidAdaptiveCappedFoldProgram_run,
    sourcePaidAdaptivePreparedFoldProgram_run]
  exact cappedThreadFold_run_of_prefixBound
    (sourcePaidAdaptiveControllerStateEncoding P L fallback
      operation) unitBitEncoding
      (sourcePaidAdaptiveStepClientProgram P L fallback
        operation default capConstant capExponent)
      reset _ cap _ hprefix


end SymPlGH.Problem.CaiChen
