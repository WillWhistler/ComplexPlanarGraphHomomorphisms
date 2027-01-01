module

public import SymPlGH.Problem.CaiChen.CaiChenCertifiedSuccessorPacketSize
public import SymPlGH.Problem.CaiChenPaper.CaiChenPaperBOCertifiedSuccessorPacketPrinter
public import SymPlGH.Problem.CaiChenPaper.CaiChenPaperBOCertifiedSuccessorRayTableSize
public import SymPlGH.Problem.CaiChenPaper.CaiChenPaperBOSourcePaidSuccessorClassFrame
public import SymPlGH.Problem.CaiChenPaper.CaiChenPaperBOSourcePaidSuccessorFreshTypeCache

/-!
# Original-input size of a semantic BO successor packet

The printed table, support frame, cache, and tagged class sweep all
fit the fixed original-CSP packet budget.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Core
open SymPlGH.Statement
open SymPlGH.Complexity.Structured
open SymPlGH.Problem.CSP


/-- Under block orthogonality, the successor packets are bounded by the source. -/
theorem certifiedSourcePaidSuccessorPacketPrinter_size_le_source_of_paperBO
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
    (tables : MalTsevPaletteTables L operation)
    (defaultRecord : OriginalMarginalPacketRecord P L)
    (default : Fin d)
    (source : CertifiedSourcePaidSuccessorSource P L fallback
      operation defaultRecord)
    (hpositive : 0 < sourcePaidSuccessorPrefixArity P L
      fallback operation source.val) :
    (originalMarginalPacketRecordEncoding P L).size
      ((certifiedSourcePaidSuccessorPacketPrinterOfPaperBO P L
        hBO fallback operation hmalTsev
        hcommon tables defaultRecord default).run source) ≤
      completedPacketRecordSourceBudget P L
        ((checkedRawCSPBitEncoding L).size
          source.val.val.1) := by
  let capConstant := sourcePaidAdaptiveFixedRowCapConstant P L
    fallback operation
  let capExponent := sourcePaidAdaptiveFixedRowCapExponent P L
    fallback operation
  let hexactRow := fun source pre hcount =>
    sourcePaidAdaptiveFixedRowCaps_exact P L fallback
      operation source pre hcount
  let classReset := paperBOBuiltSourcePaidSuccessorClassFixedReset P L hBO
    fallback operation hmalTsev hcommon tables defaultRecord
      default
  let cacheReset := paperBOBuiltSourcePaidSuccessorCacheFixedReset P L hBO
    fallback operation hmalTsev hcommon tables defaultRecord
      default
  let table := (certifiedSourcePaidSuccessorRayTableProgramOfPaperBO P L
    hBO fallback operation hmalTsev hcommon defaultRecord
      default).run source
  let frame := (sourcePaidStackRawLowerFrameProgram P L fallback
    operation defaultRecord).run source.val.val
  let cache := (sourcePaidSuccessorFreshTypeCacheProgram P L
    fallback operation default capConstant capExponent hexactRow
      cacheReset).run (table, frame.2)
  let retained : SourcePaidSuccessorClassRetained P L fallback
      operation := (table, (frame.2, cache))
  let record := (sourcePaidSuccessorPacketRecordProgram P L
    fallback operation default capConstant capExponent
      hexactRow classReset).run retained
  let S := (checkedRawCSPBitEncoding L).size source.val.val.1
  let tableBudget := adaptiveRegistryBitBudget d
    (originalMarginalFieldSourceBitBudget P L S)
  let rowBudget := expandedAmbientFrameRowBudget d S
  have hsource : table.val.1 = source.val := by
    simp [table, certifiedSourcePaidSuccessorRayTableProgram_of_paperBO_run_val]
  have hcount : (sourcePaidSuccessorPrefixArity P L fallback
      operation table.val.1 + 1) + table.val.1.val.2.length =
      table.val.1.val.1.val.variableCount := by
    simpa only [hsource] using source.property.count P L fallback
      operation defaultRecord source.val
  have hpositive' : 0 < sourcePaidSuccessorPrefixArity P L
      fallback operation table.val.1 := by
    simpa only [hsource] using hpositive
  have hmarkers : frame.2.1.length =
      sourcePaidSuccessorPrefixArity P L fallback operation
        table.val.1 := by
    simpa only [hsource] using source.property.markers
  have hrows : ∀ row ∈ frame.2.2,
      row.length = sourcePaidSuccessorPrefixArity P L fallback
        operation table.val.1 := by
    simpa only [hsource] using source.property.rowsWidth
  have hframe : MalTsevFrame
      (SourcePaidSuccessorRowSupported P L fallback operation
        table.val.1)
      (fun tuple => List.ofFn tuple ∈ frame.2.2) := by
    rw [hsource]
    exact source.property.frame
  have hpreserves : PreservesRelation operation
      (SourcePaidSuccessorRowSupported P L fallback operation
        table.val.1) := by
    rw [hsource]
    exact source.property.preserves P L fallback operation
      hcommon defaultRecord source.val
  have hvalid := sourcePaidSuccessorFreshTypeCacheProgram_valid_of_paperBO
    P L hBO fallback operation default capConstant
      capExponent hexactRow hmalTsev cacheReset table hcount
      hpreserves frame.2.1 hmarkers frame.2.2 hrows hframe
  have htable : (listBitEncoding
      (listBitEncoding P.bitEncoding)).size table.val.2 ≤
      tableBudget := by
    simpa only [tableBudget, S, table] using
      certifiedSourcePaidSuccessorRayTable_tableSize_of_paperBO P L
        hBO fallback operation hmalTsev hcommon
        defaultRecord default source
  have hambient : frame.2.2.length ≤ rowBudget := by
    simpa only [rowBudget, S] using source.property.rowsBound
  have hrow : ∀ pre,
      SourcePaidSuccessorRowSupported P L fallback operation
        table.val.1 pre →
      (sourcePaidSuccessorRowProgram P L fallback operation
        capConstant capExponent).run
          (table.val.1, List.ofFn pre) =
        List.ofFn (sourcePaidSuccessorRowValue P L fallback
          operation table.val.1 pre) := by
    intro pre hpre
    exact sourcePaidSuccessorRowProgram_exact_on_support P L
      fallback operation capConstant capExponent hexactRow
      table.val.1 pre hpre
  have hpartition : IsPrefixTypePartition
      (SourcePaidSuccessorRowSupported P L fallback operation
        table.val.1)
      (suppliedRayClassLabel P
        (sourcePaidPacketStackSourceEncoding P L fallback
          operation)
        (sourcePaidSuccessorRowProgram P L fallback operation
          capConstant capExponent) default table) :=
    sourcePaidSuccessorCompleteRayLabel_typePartition_of_paperBO
      P L hBO fallback operation default capConstant
      capExponent table hcount hrow
  have hentryCount : record.2.length = d := by
    simpa only [record, retained,
      sourcePaidSuccessorPacketRecordProgram_run] using
      sourcePaidSuccessorClassSweepProgram_length P L
        fallback operation default capConstant capExponent
        hexactRow classReset retained
  have hrecordBase : record.1.1.val.1 =
      (table.val.1.val.1, table.val.1.val.2.length) := by
    simp [record, retained,
      sourcePaidSuccessorPacketRecordProgram_run,
      SourcePaidSuccessorCompleteRayTable.toOriginalRaySource]
  have hrecordCache : record.1.2.2 = cache := by
    simp [record, retained,
      sourcePaidSuccessorPacketRecordProgram_run]
  have hrecordInput : record.1.1.val.1.1 =
      source.val.val.1 := by
    rw [hrecordBase, hsource]
  have hentries : ∀ entry ∈ record.2,
      entry.2.1 = List.ofFn
        (physicalRayVector P record.1.1.val.2 entry.1) ∧
      entry.2.2.1.length =
        originalMarginalPrefixArity P L record.1.1.val.1 ∧
      (∀ row ∈ entry.2.2.2,
        row.length = originalMarginalPrefixArity P L
          record.1.1.val.1) ∧
      entry.2.2.2.length ≤
        originalMarginalPrefixArity P L record.1.1.val.1 * d +
        originalMarginalPrefixArity P L record.1.1.val.1 * d * d := by
    change ∀ entry ∈
      (sourcePaidSuccessorClassSweepProgram P L fallback
        operation default capConstant capExponent hexactRow
          classReset).run retained,
      entry.2.1 = List.ofFn
        (physicalRayVector P table.val.2 entry.1) ∧
      entry.2.2.1.length =
        sourcePaidSuccessorPrefixArity P L fallback operation
          table.val.1 ∧
      (∀ row ∈ entry.2.2.2,
        row.length = sourcePaidSuccessorPrefixArity P L
          fallback operation table.val.1) ∧
      entry.2.2.2.length ≤
        sourcePaidSuccessorPrefixArity P L fallback operation
          table.val.1 * d +
        sourcePaidSuccessorPrefixArity P L fallback operation
          table.val.1 * d * d
    intro entry hmem
    rw [sourcePaidSuccessorClassSweepProgram_run] at hmem
    obtain ⟨classId, _, rfl⟩ := List.mem_map.mp hmem
    rw [sourcePaidSuccessorClassEntryProgram_run]
    let arity : SourcePaidSuccessorCompleteRayTable P L
        fallback operation → ℕ :=
      fun t => sourcePaidSuccessorPrefixArity P L fallback
        operation t.val.1
    let support : (t : SourcePaidSuccessorCompleteRayTable P L
        fallback operation) → (Fin (arity t) → Fin d) → Prop :=
      fun t pre => SourcePaidSuccessorRowSupported P L
        fallback operation t.val.1 pre
    let label : (t : SourcePaidSuccessorCompleteRayTable P L
        fallback operation) → (Fin (arity t) → Fin d) → Fin d :=
      fun t pre => suppliedRayClassLabel P
        (sourcePaidPacketStackSourceEncoding P L fallback
          operation)
        (sourcePaidSuccessorRowProgram P L fallback operation
          capConstant capExponent) default t pre
    let oracle := sourcePaidSuccessorSuppliedRayLabelOracle P L
      fallback operation default capConstant capExponent
        hexactRow
    have hbound := classFrameSourceProgram_length_le
      (sourcePaidSuccessorCompleteRayTableEncoding P L fallback
        operation) d fallback operation arity support label
      oracle classReset table frame.2.1 frame.2.2 cache classId
    change ((classFrameSourceProgram
      (sourcePaidSuccessorCompleteRayTableEncoding P L fallback
        operation) d fallback operation arity support label
      oracle classReset).run
        ((table, ((frame.2.1, frame.2.2), cache)),
          classId)).length ≤ _ at hbound
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact (sourcePaidSuccessorTable_vector_ofFn P L
        fallback operation table classId).symm
    · exact hmarkers
    · intro row hmem
      obtain ⟨witness, hwitness, _⟩ :=
        (sourcePaidSuccessorClassFrameProgram_properties_of_paperBO
          P L hBO fallback operation hmalTsev
          hcommon default capConstant capExponent hexactRow
          classReset table hcount hpositive' frame.2.1
          hmarkers frame.2.2 hrows hframe cache hvalid.1
          hvalid.2.1 hvalid.2.2 classId).1 row hmem
      rw [← hwitness]
      exact List.length_ofFn
    · simpa only [sourcePaidSuccessorClassFrameProgram,
        hmarkers] using hbound
  have hsize := originalMarginalPacketRecord_size_le_source
    P L record (by simpa [record, retained,
      sourcePaidSuccessorPacketRecordProgram_run,
      SourcePaidSuccessorCompleteRayTable.toOriginalRaySource,
      sourcePaidSuccessorPrefixArity] using hcount)
    tableBudget (by simpa [record, retained,
      sourcePaidSuccessorPacketRecordProgram_run,
      SourcePaidSuccessorCompleteRayTable.toOriginalRaySource]
        using htable)
    (by simpa [record, retained,
      sourcePaidSuccessorPacketRecordProgram_run,
      SourcePaidSuccessorCompleteRayTable.toOriginalRaySource,
      sourcePaidSuccessorPrefixArity] using hmarkers)
    rowBudget (by simpa [record, retained,
      sourcePaidSuccessorPacketRecordProgram_run,
      SourcePaidSuccessorCompleteRayTable.toOriginalRaySource]
        using hambient)
    (by simpa [record, retained,
      sourcePaidSuccessorPacketRecordProgram_run,
      SourcePaidSuccessorCompleteRayTable.toOriginalRaySource,
      sourcePaidSuccessorPrefixArity] using hrows)
    (SourcePaidSuccessorRowSupported P L fallback operation
      table.val.1)
    (suppliedRayClassLabel P
      (sourcePaidPacketStackSourceEncoding P L fallback
        operation)
      (sourcePaidSuccessorRowProgram P L fallback operation
        capConstant capExponent) default table)
    (by
      change IsPrefixTypePartition
        (SourcePaidSuccessorRowSupported P L fallback operation
          table.val.1)
        (suppliedRayClassLabel P
          (sourcePaidPacketStackSourceEncoding P L fallback
            operation)
          (sourcePaidSuccessorRowProgram P L fallback operation
            capConstant capExponent) default table)
      exact hpartition)
    (by
      change IsFaithfulPhysicalTypeCache
        (SourcePaidSuccessorRowSupported P L fallback operation
          table.val.1)
        (suppliedRayClassLabel P
          (sourcePaidPacketStackSourceEncoding P L fallback
            operation)
          (sourcePaidSuccessorRowProgram P L fallback operation
            capConstant capExponent) default table) cache
      exact hvalid.1)
    hentryCount hentries
  rw [hrecordInput] at hsize
  simpa only [certifiedSourcePaidSuccessorPacketPrinterOfPaperBO,
    Program.comp_run, certifiedSourcePaidSuccessorRetainedProgram_of_paperBO_run,
    record, retained, table, frame, cache,
    completedPacketRecordSourceBudget, tableBudget,
    rowBudget, capConstant, capExponent, hexactRow,
    classReset, cacheReset, S]
    using hsize


end SymPlGH.Problem.CaiChen
