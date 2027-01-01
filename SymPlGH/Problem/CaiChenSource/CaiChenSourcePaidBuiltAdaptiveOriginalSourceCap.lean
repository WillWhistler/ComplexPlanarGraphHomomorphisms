module

public import SymPlGH.Problem.CaiChenSource.CaiChenSourcePaidAdaptiveOriginalSourceCap
public import SymPlGH.Problem.CaiChenSource.CaiChenSourcePaidBuiltLowerTypeSearch

/-!
# Original-source cap for a packet-derived adaptive frame

The lower frame read from the top completed packet has the width and
row count needed by the adaptive successor bit allowance. The
mutable registry, stack, cache, and last-row invariants remain
explicit in the state-size theorem.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Statement
open SymPlGH.Complexity.Structured

/-- A nonterminal source-paid stack has a valid successor split. -/
theorem sourcePaidSuccessor_count_of_room
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (source : SourcePaidPacketStackSource P L fallback operation)
    (hroom : source.val.2.length + 1 ≤
      source.val.1.val.variableCount) :
    (sourcePaidSuccessorPrefixArity P L fallback operation
      source + 1) + source.val.2.length =
        source.val.1.val.variableCount := by
  dsimp only [sourcePaidSuccessorPrefixArity,
    originalMarginalPrefixArity]
  omega

/-- The packet-derived frame has a source-sized row count and
correct width on every row. -/
theorem sourcePaidBuiltLowerFrame_originalSourceResources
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
    (default : OriginalMarginalPacketRecord P L)
    (source : SourcePaidPacketStackSource P L fallback operation)
    (hbuilt : IsSourceBuiltPacketStack P L hfinite fallback
      operation hmalTsev source.val.1 source.val.2)
    (hnonempty : 0 < source.val.2.length)
    (hroom : source.val.2.length + 1 ≤
      source.val.1.val.variableCount) :
    let frame :=
      ((sourcePaidBuiltLowerTypeSearchSourceProgram P L fallback
        operation default).run source).2
    frame.1.length =
      sourcePaidSuccessorPrefixArity P L fallback operation source ∧
    (∀ row ∈ frame.2, row.length = frame.1.length) ∧
    frame.2.length ≤ expandedAmbientFrameRowBudget d
      ((checkedRawCSPBitEncoding L).size source.val.1) := by
  let lower := (sourcePaidStackRawLowerFrameProgram P L
    fallback operation default).run source.val
  have hmarkers := sourcePaidStackRawLowerFrameProgram_markers
    P L hfinite fallback operation hmalTsev default
    source.val.1 source.val.2 hbuilt hnonempty hroom
  have hshape := sourcePaidStackRawLowerFrameProgram_frame
    P L certificate hfinite fallback operation hmalTsev
    hcommon default source.val.1 source.val.2 hbuilt
    hnonempty hroom
  have hrows := sourcePaidStackRawLowerFrameProgram_rows_le_source
    P L certificate hfinite fallback operation hmalTsev
    hcommon default source.val.1 source.val.2 hbuilt
    hnonempty hroom
  change lower.2.1.length =
      sourcePaidSuccessorPrefixArity P L fallback operation source ∧
    (∀ row ∈ lower.2.2, row.length = lower.2.1.length) ∧
    lower.2.2.length ≤ expandedAmbientFrameRowBudget d
      ((checkedRawCSPBitEncoding L).size source.val.1)
  refine ⟨?_, ?_, hrows⟩
  · dsimp only [sourcePaidSuccessorPrefixArity,
      originalMarginalPrefixArity]
    exact hmarkers
  · intro row hmem
    rw [hmarkers]
    exact hshape.1 row hmem

/-- Every exact mutable state attached to the actual packet-derived
lower frame fits the original checked-CSP bit allowance. The frame
width and row-count premises are supplied by its constructor. -/
theorem sourcePaidBuiltLowerAdaptiveFullState_size_le_originalSourceBudget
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
    (default : OriginalMarginalPacketRecord P L)
    (source : SourcePaidPacketStackSource P L fallback operation)
    (hbuilt : IsSourceBuiltPacketStack P L hfinite fallback
      operation hmalTsev source.val.1 source.val.2)
    (hnonempty : 0 < source.val.2.length)
    (hroom : source.val.2.length + 1 ≤
      source.val.1.val.variableCount)
    (registry : ActualMarginalRayRegistry P
      (originalSplitMarginal P L
        (source.val.1, source.val.2.length)
        (sourcePaidSuccessor_count_of_room P L fallback
          operation source hroom)))
    (stack : List (PhysicalTypeStackFrame d))
    (hstack : IsBoundedPhysicalTypeStack d
      (sourcePaidSuccessorPrefixArity P L fallback operation source)
      stack)
    (cache : List (List (List (Fin d))))
    (hcache : IsExactAdaptiveTypeCache P
      (originalSplitMarginal P L
        (source.val.1, source.val.2.length)
        (sourcePaidSuccessor_count_of_room P L fallback
          operation source hroom))
      registry cache)
    (lastRow : List (Fin d))
    (hlast : lastRow.Nodup) :
    let frame :=
      (sourcePaidBuiltLowerTypeSearchSourceProgram P L fallback
        operation default).run source
    (sourcePaidAdaptivePhysicalFullStateEncoding P L fallback
      operation).size
        (frame, (registry.rows.map List.ofFn,
          ((stack, cache), lastRow))) ≤
      sourcePaidAdaptivePhysicalOriginalSourceBudget P L
        ((checkedRawCSPBitEncoding L).size source.val.1) := by
  have hresources :=
    sourcePaidBuiltLowerFrame_originalSourceResources
      P L certificate hfinite fallback operation hmalTsev
      hcommon default source hbuilt hnonempty hroom
  let lower := (sourcePaidStackRawLowerFrameProgram P L
    fallback operation default).run source.val
  have hframe : lower.2.1.length =
      sourcePaidSuccessorPrefixArity P L fallback operation source ∧
      (∀ row ∈ lower.2.2, row.length = lower.2.1.length) ∧
      lower.2.2.length ≤ expandedAmbientFrameRowBudget d
        ((checkedRawCSPBitEncoding L).size source.val.1) := by
    simpa only [sourcePaidBuiltLowerTypeSearchSourceProgram_run]
      using hresources
  change (sourcePaidAdaptivePhysicalFullStateEncoding P L
      fallback operation).size
        ((source, lower.2),
          (registry.rows.map List.ofFn,
            ((stack, cache), lastRow))) ≤ _
  exact sourcePaidAdaptivePhysicalFullState_size_le_originalSourceBudget
    P L hfinite fallback operation source
    (sourcePaidSuccessor_count_of_room P L fallback
      operation source hroom)
    lower.2.1 hframe.1 lower.2.2 hframe.2.2 hframe.2.1
    registry stack hstack cache hcache lastRow hlast

end SymPlGH.Problem.CaiChen
