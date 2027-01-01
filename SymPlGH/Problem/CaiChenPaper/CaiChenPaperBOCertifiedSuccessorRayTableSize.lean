module

public import SymPlGH.Problem.CaiChen.CaiChenCertifiedSuccessorRayTableSize
public import SymPlGH.Problem.CaiChenPaper.CaiChenPaperBOCertifiedSuccessorRayTableSource
public import SymPlGH.Problem.CaiChenPaper.CaiChenPaperBORegistryCapacity

/-!
# Original-input size of a semantic BO successor table

The exact physical registry contains actual marginal rows. Paper BO
bounds their distinct rays by the domain size.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Statement
open SymPlGH.Complexity.Structured
open SymPlGH.Complexity.TM2ThreadedListFold


/-- Under block orthogonality, the successor ray table has encoded size at most the adaptive
    registry bit budget of the source size. -/
theorem certifiedSourcePaidSuccessorRayTable_tableSize_of_paperBO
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
    (listBitEncoding (listBitEncoding P.bitEncoding)).size
      ((certifiedSourcePaidSuccessorRayTableProgramOfPaperBO P L hBO
        fallback operation hmalTsev hcommon defaultRecord
          default).run source).val.2 ≤
      adaptiveRegistryBitBudget d
        (originalMarginalFieldSourceBitBudget P L
          ((checkedRawCSPBitEncoding L).size
            source.val.val.1)) := by
  let capConstant := sourcePaidAdaptiveFixedRowCapConstant P L
    fallback operation
  let capExponent := sourcePaidAdaptiveFixedRowCapExponent P L
    fallback operation
  let reset := sourcePaidAdaptiveFixedReset P L fallback
    operation
  let frame := (certifiedSourcePaidSuccessorFrameProgram P L
    fallback operation defaultRecord).run source
  let initial := (sourcePaidAdaptiveInitialStateProgram P L
    fallback operation).run frame
  let actions := (adaptivePhysicalSearchMarkersProgram
    (sourcePaidPacketStackSourceEncoding P L fallback operation)
      d).run frame
  let final := foldWords
    (sourcePaidAdaptiveStepClientProgram P L fallback operation
      default capConstant capExponent).run (initial, actions)
  have hroot : IsExactSourcePaidAdaptiveRootOutput P L fallback
      operation source.val
      (source.property.count P L fallback operation
        defaultRecord source.val)
      frame.2.1 frame.2.2 final := by
    simpa only [frame, initial, actions, final,
      foldWords_eq_stateAfter] using
      certifiedSourcePaidAdaptiveStepClient_rootExact_prefix_of_paperBO
        P L hBO fallback operation hmalTsev hcommon
        defaultRecord default capConstant capExponent
        (fun source pre hcount =>
          sourcePaidAdaptiveFixedRowCaps_exact P L fallback
            operation source pre hcount)
        source actions
  have hdone : final.2.2.1.1 = [] := by
    simpa only [frame, initial, actions, final] using
      certifiedSourcePaidAdaptiveStepClient_complete_of_paperBO P L hBO
        fallback operation hmalTsev hcommon defaultRecord
        default capConstant capExponent
        (fun source pre hcount =>
          sourcePaidAdaptiveFixedRowCaps_exact P L fallback
            operation source pre hcount) source
  obtain ⟨registry, hprinted, _⟩ := hroot hdone
  have hlength : registry.rows.length ≤ d :=
    registry.length_le_domain_of_paperBO P L hBO
      (originalSplitMarginal P L
        (source.val.val.1, source.val.val.2.length)
        (source.property.count P L fallback operation
          defaultRecord source.val))
      (originalSplitMarginal_realizable P L
        (source.val.val.1, source.val.val.2.length)
        (source.property.count P L fallback operation
          defaultRecord source.val))
  have htable :
      ((certifiedSourcePaidSuccessorRayTableProgramOfPaperBO P L hBO
        fallback operation hmalTsev hcommon defaultRecord
          default).run source).val.2 =
        registry.rows.map List.ofFn := by
    rw [certifiedSourcePaidSuccessorRayTableProgram_of_paperBO_run_val]
    have hexact := certifiedSourcePaidAdaptiveCappedFoldProgram_exact_of_paperBO
      P L hBO fallback operation hmalTsev hcommon
      defaultRecord default capConstant capExponent
      (fun source pre hcount =>
        sourcePaidAdaptiveFixedRowCaps_exact P L fallback
          operation source pre hcount) reset source
    change (certifiedSourcePaidAdaptiveCappedFoldProgram P L
      fallback operation defaultRecord default capConstant
        capExponent reset).run source = _ at hexact
    change ((certifiedSourcePaidAdaptiveCappedFoldProgram P L
      fallback operation defaultRecord default capConstant
        capExponent reset).run source).2.2.1 = _
    rw [hexact]
    exact hprinted
  rw [htable]
  exact actualOriginalMarginalRayTable_size_le_source P L
    (source.val.val.1, source.val.val.2.length)
    (source.property.count P L fallback operation
      defaultRecord source.val) registry hlength


end SymPlGH.Problem.CaiChen
