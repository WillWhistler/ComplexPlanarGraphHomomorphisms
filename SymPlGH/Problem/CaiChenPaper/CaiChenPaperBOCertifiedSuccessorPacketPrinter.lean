module

public import SymPlGH.Problem.CaiChen.CaiChenCertifiedSuccessorPacketPrinter
public import SymPlGH.Problem.CaiChenPaper.CaiChenPaperBOCertifiedSuccessorRayTableSource
public import SymPlGH.Problem.CaiChenPaper.CaiChenPaperBOSourcePaidSuccessorClassFixedReset
public import SymPlGH.Problem.CaiChenPaper.CaiChenPaperBOSourcePaidSuccessorFreshTypeCache
public import SymPlGH.Problem.CaiChenPaper.CaiChenPaperBOSourcePaidSuccessorClassFamily

/-!
# Packet printer on a certified successor frame under paper BO

The semantic lower-frame certificate is proof erased. The same
fixed program prints a complete table, fresh cache, and tagged
class packets from the source-paid packet stack.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Core
open SymPlGH.Statement
open SymPlGH.Complexity.Structured
open SymPlGH.Problem.CSP

/-- The packet printer on a certified successor frame under the paper's purified BO hypothesis. -/
noncomputable def certifiedSourcePaidSuccessorRetainedProgramOfPaperBO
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
    (default : Fin d) :
    Program
      (CertifiedSourcePaidSuccessorSource P L fallback
        operation defaultRecord)
      (SourcePaidSuccessorClassRetained P L fallback operation)
      (certifiedSourcePaidSuccessorSourceEncoding P L fallback
        operation defaultRecord)
      (sourcePaidSuccessorClassRetainedEncoding P L fallback
        operation) := by
  let Table := sourcePaidSuccessorCompleteRayTableEncoding P L
    fallback operation
  let State := splitLocalClassStateEncoding d
  let Cache := splitLocalClassCacheEncoding d
  let TableState := prodBitEncoding Table State
  let table := certifiedSourcePaidSuccessorRayTableProgramOfPaperBO P L
    hBO fallback operation hmalTsev hcommon defaultRecord
      default
  let frame := certifiedSourcePaidSuccessorLowerStateProgram P L
    fallback operation defaultRecord
  let tableFrame := table.fanout frame
  let cache : Program _ (SplitLocalClassCache d) TableState
      Cache :=
    sourcePaidSuccessorFreshTypeCacheProgram P L fallback
      operation default
      (sourcePaidAdaptiveFixedRowCapConstant P L fallback
        operation)
      (sourcePaidAdaptiveFixedRowCapExponent P L fallback
        operation)
      (fun source pre hcount =>
        sourcePaidAdaptiveFixedRowCaps_exact P L fallback
          operation source pre hcount)
      (paperBOBuiltSourcePaidSuccessorCacheFixedReset P L hBO
        fallback operation hmalTsev hcommon tables defaultRecord default)
  let tableOnly : Program _ _ TableState Table :=
    projectFirst Table State
  let frameOnly : Program _ _ TableState State :=
    projectSecond Table State
  let retained := tableOnly.fanout (frameOnly.fanout cache)
  exact retained.comp tableFrame

/-- Under block orthogonality, the retained successor program. -/
@[simp] theorem certifiedSourcePaidSuccessorRetainedProgram_of_paperBO_run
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
      operation defaultRecord) :
    (certifiedSourcePaidSuccessorRetainedProgramOfPaperBO P L
      hBO fallback operation hmalTsev hcommon
      tables defaultRecord default).run source =
      let table := (certifiedSourcePaidSuccessorRayTableProgramOfPaperBO
        P L hBO fallback operation hmalTsev hcommon
          defaultRecord default).run source
      let frame := (sourcePaidStackRawLowerFrameProgram P L
        fallback operation defaultRecord).run source.val.val
      (table, (frame.2,
        (sourcePaidSuccessorFreshTypeCacheProgram P L fallback
          operation default
          (sourcePaidAdaptiveFixedRowCapConstant P L fallback
            operation)
          (sourcePaidAdaptiveFixedRowCapExponent P L fallback
            operation)
          (fun source pre hcount =>
            sourcePaidAdaptiveFixedRowCaps_exact P L fallback
              operation source pre hcount)
          (paperBOBuiltSourcePaidSuccessorCacheFixedReset P L hBO
            fallback operation hmalTsev hcommon tables defaultRecord default)).run (table, frame.2))) := by
  rfl

/-- The actual packet-record printer on a proof-erased semantic
lower-frame source. -/
noncomputable def certifiedSourcePaidSuccessorPacketPrinterOfPaperBO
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
    (default : Fin d) :
    Program
      (CertifiedSourcePaidSuccessorSource P L fallback
        operation defaultRecord)
      (OriginalMarginalPacketRecord P L)
      (certifiedSourcePaidSuccessorSourceEncoding P L fallback
        operation defaultRecord)
      (originalMarginalPacketRecordEncoding P L) :=
  (sourcePaidSuccessorPacketRecordProgram P L fallback operation
    default
    (sourcePaidAdaptiveFixedRowCapConstant P L fallback
      operation)
    (sourcePaidAdaptiveFixedRowCapExponent P L fallback
      operation)
    (fun source pre hcount =>
      sourcePaidAdaptiveFixedRowCaps_exact P L fallback
        operation source pre hcount)
    (paperBOBuiltSourcePaidSuccessorClassFixedReset P L hBO
      fallback operation hmalTsev hcommon tables defaultRecord default)).comp
    (certifiedSourcePaidSuccessorRetainedProgramOfPaperBO P L hBO
      fallback operation hmalTsev hcommon tables
        defaultRecord default)

/-- The printed packet gives exact rows at the current stack
length. The source certificate supplies the lower support frame;
the fresh type-cache search supplies each numeric class. -/
theorem certifiedSourcePaidSuccessorPacketPrinter_exact_of_paperBO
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
    HasExactOriginalMarginalPacketRecordAt P L fallback
      operation source.val.val.1 source.val.val.2.length
      ((certifiedSourcePaidSuccessorPacketPrinterOfPaperBO P L
        hBO fallback operation hmalTsev
        hcommon tables defaultRecord default).run source) := by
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
  have hsource : table.val.1 = source.val := by
    simp [table, certifiedSourcePaidSuccessorRayTableProgram_of_paperBO_run_val]
  have hcount : (sourcePaidSuccessorPrefixArity P L fallback
      operation table.val.1 + 1) + table.val.1.val.2.length =
      table.val.1.val.1.val.variableCount := by
    simpa only [hsource]
      using source.property.count P L fallback operation
        defaultRecord source.val
  have hpositive' : 0 < sourcePaidSuccessorPrefixArity P L
      fallback operation table.val.1 := by
    simpa only [hsource]
      using hpositive
  have hmarkers : frame.2.1.length =
      sourcePaidSuccessorPrefixArity P L fallback operation
        table.val.1 := by
    simpa only [hsource]
      using source.property.markers
  have hrows : ∀ row ∈ frame.2.2,
      row.length = sourcePaidSuccessorPrefixArity P L fallback
        operation table.val.1 := by
    simpa only [hsource]
      using source.property.rowsWidth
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
  have hfamily := sourcePaidSuccessorClassSweep_isPhysicalFamily_of_paperBO
    P L hBO fallback operation hmalTsev
      hcommon default capConstant capExponent hexactRow
      classReset table hcount hpositive' frame.2.1 hmarkers
      frame.2.2 hrows hframe cache hvalid.1 hvalid.2.1
      hvalid.2.2
  have hexact := sourcePaidSuccessorPacketRecordProgram_hasExactRows
    P L fallback operation hmalTsev default capConstant
      capExponent hexactRow classReset table hcount
      frame.2.1 frame.2.2 cache hfamily
  simpa only [certifiedSourcePaidSuccessorPacketPrinterOfPaperBO,
    Program.comp_run, certifiedSourcePaidSuccessorRetainedProgram_of_paperBO_run,
    table, frame, cache, capConstant, capExponent,
    hexactRow, classReset, cacheReset,
    certifiedSourcePaidSuccessorRayTableProgram_of_paperBO_run_val]
    using hexact


end SymPlGH.Problem.CaiChen
