module

public import SymPlGH.Problem.CaiChenSource.CaiChenSourcePaidSuccessorDescendingFrame

/-!
# Row budget for the source-paid successor packet record

The completed record stores one class entry for each fixed domain
value. Each class-frame printer has the generic polynomial row bound,
so its descending frame stays inside the original CSP's row budget.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Statement
open SymPlGH.Complexity.Structured

/-- The descending rows of the successor record are bounded by the source. -/
theorem sourcePaidSuccessorPacketRecord_descendingRows_le_source
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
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
    (reset : PhysicalTypeSearchFullState
      (NumericSwapSequenceContext
        (SourcePaidSuccessorCompleteRayTable P L fallback
          operation)) d)
    (table : SourcePaidSuccessorCompleteRayTable P L fallback
      operation)
    (markers : List Unit)
    (hlen : markers.length =
      sourcePaidSuccessorPrefixArity P L fallback operation
        table.val.1)
    (rows : List (List (Fin d)))
    (cache : List (List (List (Fin d)))) :
    ((packetRecordDescendingFrameProgram P L fallback
      operation).run
        ((sourcePaidSuccessorPacketRecordProgram P L fallback
          operation default capConstant capExponent
          hexactRow reset).run
            (table, ((markers, rows), cache)))).length ≤
      expandedAmbientFrameRowBudget d
        ((checkedRawCSPBitEncoding L).size
          table.val.1.val.1) := by
  let retained : SourcePaidSuccessorClassRetained P L fallback
      operation := (table, ((markers, rows), cache))
  let record := (sourcePaidSuccessorPacketRecordProgram P L
    fallback operation default capConstant capExponent
    hexactRow reset).run retained
  let n := sourcePaidSuccessorPrefixArity P L fallback
    operation table.val.1
  have hmarkers : record.1.2.1.1.length = n := by
    dsimp only [record, retained, n]
    rw [sourcePaidSuccessorPacketRecordProgram_run]
    exact hlen
  have hentries : record.2.length ≤ d := by
    dsimp only [record, retained]
    rw [sourcePaidSuccessorPacketRecordProgram_run]
    exact le_of_eq (sourcePaidSuccessorClassSweepProgram_length
      P L fallback operation default capConstant
      capExponent hexactRow reset
        (table, ((markers, rows), cache)))
  have hentryRows : ∀ entry ∈ record.2,
      entry.2.2.2.length ≤ n * d + n * d * d := by
    intro entry hmem
    dsimp only [record, retained] at hmem
    rw [sourcePaidSuccessorPacketRecordProgram_run,
      sourcePaidSuccessorClassSweepProgram_run] at hmem
    obtain ⟨classId, _, hentryEq⟩ := List.mem_map.mp hmem
    subst entry
    rw [sourcePaidSuccessorClassEntryProgram_run]
    let arity : SourcePaidSuccessorCompleteRayTable P L
        fallback operation → ℕ :=
      fun t => sourcePaidSuccessorPrefixArity P L fallback
        operation t.val.1
    let support : (t : SourcePaidSuccessorCompleteRayTable
        P L fallback operation) →
        (Fin (arity t) → Fin d) → Prop :=
      fun t pre => SourcePaidSuccessorRowSupported P L
        fallback operation t.val.1 pre
    let label : (t : SourcePaidSuccessorCompleteRayTable
        P L fallback operation) →
        (Fin (arity t) → Fin d) → Fin d :=
      fun t pre => suppliedRayClassLabel P
        (sourcePaidPacketStackSourceEncoding P L fallback
          operation)
        (sourcePaidSuccessorRowProgram P L fallback operation
          capConstant capExponent) default t pre
    let oracle := sourcePaidSuccessorSuppliedRayLabelOracle
      P L fallback operation default capConstant
        capExponent hexactRow
    have hbound := classFrameSourceProgram_length_le
      (sourcePaidSuccessorCompleteRayTableEncoding P L
        fallback operation)
      d fallback operation arity support label oracle
      reset table markers rows cache classId
    change ((classFrameSourceProgram
      (sourcePaidSuccessorCompleteRayTableEncoding P L
        fallback operation)
      d fallback operation arity support label oracle
      reset).run
        ((table, ((markers, rows), cache)),
          classId)).length ≤ _
    simpa only [hlen, n] using hbound
  have hbound :=
    packetRecordDescendingFrameProgram_length_le_priorShape
      P L fallback operation record n hmarkers hentries
        hentryRows
  have hvars :=
    table.val.1.val.1.val.variableCount_le_complexityBitEncoding_size
  have hn : n ≤ (checkedRawCSPBitEncoding L).size
      table.val.1.val.1 := by
    have hprefix : n ≤
        table.val.1.val.1.val.variableCount := by
      unfold n sourcePaidSuccessorPrefixArity
        originalMarginalPrefixArity
      exact Nat.sub_le _ _
    exact hprefix.trans hvars
  have hmono : expandedAmbientFrameRowBudget d n ≤
      expandedAmbientFrameRowBudget d
        ((checkedRawCSPBitEncoding L).size
          table.val.1.val.1) := by
    unfold expandedAmbientFrameRowBudget
    dsimp only
    gcongr
  exact hbound.trans hmono

end SymPlGH.Problem.CaiChen
