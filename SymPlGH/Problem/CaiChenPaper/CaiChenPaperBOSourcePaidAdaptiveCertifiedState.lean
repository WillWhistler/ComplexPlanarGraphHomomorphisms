module

public import SymPlGH.Problem.CaiChenPaper.CaiChenPaperBOSourcePaidAdaptiveCapProgram
public import SymPlGH.Problem.CaiChenSource.CaiChenSourcePaidAdaptiveCertifiedState
public import SymPlGH.Problem.CaiChenPaper.CaiChenPaperBOBuiltCertifiedLowerFrame

/-!
# Certified paper-BO successor states under the source cap

The lower frame and exact mutable state are both charged directly
to the original checked CSP word.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Statement
open SymPlGH.Complexity.Structured

/-- Under block orthogonality the adaptive states stay within the cap. -/
theorem paperBOBuiltSourcePaidAdaptiveState_size_le_capProgram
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
    (source : PaperBOBuiltSourcePaidSuccessorSource P L hBO
      fallback operation hmalTsev)
    (registry : ActualMarginalRayRegistry P
      (originalSplitMarginal P L
        (source.val.val.1, source.val.val.2.length)
        (sourcePaidSuccessor_count_of_room P L fallback
          operation source.val source.property.2.2)))
    (stack : List (PhysicalTypeStackFrame d))
    (hstack : IsBoundedPhysicalTypeStack d
      (sourcePaidSuccessorPrefixArity P L fallback operation
        source.val) stack)
    (cache : List (List (List (Fin d))))
    (hcache : IsExactAdaptiveTypeCache P
      (originalSplitMarginal P L
        (source.val.val.1, source.val.val.2.length)
        (sourcePaidSuccessor_count_of_room P L fallback
          operation source.val source.property.2.2))
      registry cache)
    (lastRow : List (Fin d))
    (hlast : lastRow.Nodup) :
    let frame := (paperBOBuiltSourcePaidSuccessorFrameProgram P L hBO
      fallback operation hmalTsev defaultRecord).run source
    (sourcePaidAdaptiveControllerStateEncoding P L fallback operation).size
      (frame, (registry.rows.map List.ofFn,
        ((stack, cache), lastRow))) ≤
      (paperBOBuiltSourcePaidAdaptiveCapProgram P L hBO fallback
        operation hmalTsev).run source := by
  let frame := (paperBOBuiltSourcePaidSuccessorFrameProgram P L
    hBO fallback operation hmalTsev defaultRecord).run source
  have hcertFrame :=
    paperBOBuiltSourcePaidSuccessorSource_certifiedLowerFrame
      P L hBO fallback operation hmalTsev hcommon defaultRecord
        source
  have hmarkers : frame.2.1.length =
      sourcePaidSuccessorPrefixArity P L fallback operation
        source.val := by
    simpa [frame, paperBOBuiltSourcePaidSuccessorFrameProgram_run]
      using hcertFrame.markers
  have hrowsWidth : ∀ row ∈ frame.2.2,
      row.length = sourcePaidSuccessorPrefixArity P L fallback
        operation source.val := by
    simpa [frame, paperBOBuiltSourcePaidSuccessorFrameProgram_run]
      using hcertFrame.rowsWidth
  have hrowsBound : frame.2.2.length ≤
      expandedAmbientFrameRowBudget d
        ((checkedRawCSPBitEncoding L).size source.val.val.1) := by
    simpa [frame, paperBOBuiltSourcePaidSuccessorFrameProgram_run]
      using hcertFrame.rowsBound
  have hrowWidth : ∀ row ∈ frame.2.2,
      row.length = frame.2.1.length := by
    intro row hmem
    rw [hmarkers]
    exact hrowsWidth row hmem
  have hbound :=
    sourcePaidAdaptivePhysicalFullState_size_le_originalSourceBudget_of_paperBO
      P L hBO fallback operation source.val
      (paperBOBuiltSourcePaidSuccessorSource_count P L hBO
        fallback operation hmalTsev source)
      frame.2.1 hmarkers frame.2.2
      hrowsBound hrowWidth
      registry stack hstack cache hcache lastRow hlast
  have hcap := sourcePaidAdaptiveOriginalBudget_le_capPolynomial
    P L ((checkedRawCSPBitEncoding L).size source.val.val.1)
  calc
    (sourcePaidAdaptiveControllerStateEncoding P L fallback operation).size
      ((paperBOBuiltSourcePaidSuccessorFrameProgram P L hBO
        fallback operation hmalTsev defaultRecord).run source,
        (registry.rows.map List.ofFn,
          ((stack, cache), lastRow))) ≤
      sourcePaidAdaptivePhysicalOriginalSourceBudget P L
        ((checkedRawCSPBitEncoding L).size source.val.val.1) := by
          simpa [frame, sourcePaidAdaptiveControllerStateEncoding,
            sourcePaidAdaptivePhysicalFullStateEncoding]
            using hbound
    _ ≤ (paperBOBuiltSourcePaidAdaptiveCapProgram P L hBO fallback
        operation hmalTsev).run source := by
          rw [paperBOBuiltSourcePaidAdaptiveCapProgram_run]
          exact hcap


/-- Under block orthogonality, the initial adaptive state is certified. -/
theorem paperBOBuiltSourcePaidAdaptiveInitialState_certified
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (hBO : HasPaperPurifiedBO P L)
    (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (hmalTsev : IsMalTsev operation)
    (defaultRecord : OriginalMarginalPacketRecord P L)
    (default : Fin d)
    (source : PaperBOBuiltSourcePaidSuccessorSource P L hBO
      fallback operation hmalTsev) :
    let frame := (paperBOBuiltSourcePaidSuccessorFrameProgram P L hBO
      fallback operation hmalTsev defaultRecord).run source
    IsCertifiedSourcePaidAdaptiveFoldState P L fallback
      operation source.val
      (paperBOBuiltSourcePaidSuccessorSource_count P L hBO fallback
        operation hmalTsev source)
      frame.2.1 frame.2.2 default
      ((sourcePaidAdaptiveInitialStateProgram P L fallback
        operation).run frame) := by
  exact sourcePaidAdaptiveInitialStateProgram_certified P L
    fallback operation source.val
    (paperBOBuiltSourcePaidSuccessorSource_count P L hBO fallback
      operation hmalTsev source) _
    (paperBOBuiltSourcePaidSuccessorFrameProgram_markers P L hBO
      fallback operation hmalTsev defaultRecord source) _ default

/-- Every certified state over the packet-derived lower frame fits
the unary cap printed from the original checked CSP. -/
theorem IsCertifiedSourcePaidAdaptiveFoldState.size_le_cap_of_paperBO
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
    (source : PaperBOBuiltSourcePaidSuccessorSource P L hBO
      fallback operation hmalTsev)
    (state : SourcePaidAdaptivePhysicalFullState P L fallback
      operation)
    (hcert : let frame :=
        (paperBOBuiltSourcePaidSuccessorFrameProgram P L hBO
          fallback operation hmalTsev defaultRecord).run source
      IsCertifiedSourcePaidAdaptiveFoldState P L fallback
        operation source.val
        (paperBOBuiltSourcePaidSuccessorSource_count P L hBO fallback
          operation hmalTsev source)
        frame.2.1 frame.2.2 default state) :
    (sourcePaidAdaptiveControllerStateEncoding P L fallback
      operation).size state ≤
      (paperBOBuiltSourcePaidAdaptiveCapProgram P L hBO fallback
        operation hmalTsev).run source := by
  let frame := (paperBOBuiltSourcePaidSuccessorFrameProgram P L hBO
    fallback operation hmalTsev defaultRecord).run source
  rcases state with
    ⟨static, ⟨printed, ⟨⟨stack, cache⟩, lastRow⟩⟩⟩
  rcases hcert with ⟨hstatic, hOld⟩
  obtain ⟨registry, hsearch, _, _, _, _, hlast⟩ := hOld.2
  obtain ⟨hprinted, hcache, hstack⟩ := hsearch
  simp only [Prod.fst, Prod.snd] at hstatic hprinted hcache hstack hlast
  subst static
  subst printed
  simpa only [frame, paperBOBuiltSourcePaidSuccessorFrameProgram_run,
    Prod.mk.eta] using
    paperBOBuiltSourcePaidAdaptiveState_size_le_capProgram P L
    hBO fallback operation hmalTsev hcommon
    defaultRecord source registry stack hstack cache hcache
    lastRow hlast

end SymPlGH.Problem.CaiChen
