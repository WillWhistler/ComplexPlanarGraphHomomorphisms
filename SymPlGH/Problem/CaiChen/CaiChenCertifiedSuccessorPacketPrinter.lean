module

public import SymPlGH.Problem.CaiChenSource.CaiChenSourcePaidSuccessorClassFixedReset
public import SymPlGH.Problem.CaiChenSource.CaiChenSourcePaidSuccessorFreshTypeCache
public import SymPlGH.Problem.CaiChenSource.CaiChenSourcePaidSuccessorPacketRecord
public import SymPlGH.Problem.CaiChen.CaiChenCertifiedSuccessorRayTableSource
public import SymPlGH.Problem.CaiChenSource.CaiChenSourcePaidSuccessorPacketRecordSemantic

/-!
# Packet printer on a certified source-paid successor

The semantic lower-frame certificate is proof erased. The printer
reads only the checked CSP and the physical packet stack; its
complete ray-table and public packet-record outputs carry their
mathematical certificates in subtype fields.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Core
open SymPlGH.Statement
open SymPlGH.Complexity.Structured
open SymPlGH.Problem.CSP

/-- Fixed reset for the fresh type-cache search, using the same
canonical complete table as the class-frame reset. -/
noncomputable def sourcePaidSuccessorCacheFixedReset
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
    (tables : MalTsevPaletteTables L operation) :
    PhysicalTypeSearchFullState
      (SourcePaidSuccessorCompleteRayTable P L fallback
        operation) d :=
  ((sourcePaidSuccessorClassResetTable P L certificate hfinite
      fallback operation hmalTsev hcommon tables, ([], [])),
    (([], []), []))

/-- The stored lower frame, projected from the literal top record. -/
noncomputable def certifiedSourcePaidSuccessorLowerStateProgram
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (defaultRecord : OriginalMarginalPacketRecord P L) :
    Program
      (CertifiedSourcePaidSuccessorSource P L fallback
        operation defaultRecord)
      (SplitLocalClassState d)
      (certifiedSourcePaidSuccessorSourceEncoding P L fallback
        operation defaultRecord)
      (splitLocalClassStateEncoding d) := by
  let Source := sourcePaidPacketStackSourceEncoding P L
    fallback operation
  let Pair := prodBitEncoding (checkedRawCSPBitEncoding L)
    (originalMarginalPacketStackEncoding P L)
  let Base := prodBitEncoding (checkedRawCSPBitEncoding L)
    natBitEncoding
  let State := splitLocalClassStateEncoding d
  let source : Program _ (SourcePaidPacketStackSource P L
      fallback operation) _ Source :=
    Program.eraseSubtype Source
      (IsCertifiedSourcePaidSuccessorLowerFrame P L fallback
        operation defaultRecord)
  let pair : Program _ (CheckedRawCSP L ×
      OriginalMarginalPacketStack P L) _ Pair :=
    (Program.eraseSubtype Pair
      (fun source => IsSourcePaidOriginalMarginalPacketStack P L
        fallback operation source.1 source.2)).comp source
  let lower : Program _ ((CheckedRawCSP L × ℕ) ×
      SplitLocalClassState d) _ (prodBitEncoding Base State) :=
    (sourcePaidStackRawLowerFrameProgram P L fallback
      operation defaultRecord).comp pair
  exact (projectSecond Base State).comp lower

/-- The lower state program computes the successor lower state. -/
@[simp] theorem certifiedSourcePaidSuccessorLowerStateProgram_run
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (defaultRecord : OriginalMarginalPacketRecord P L)
    (source : CertifiedSourcePaidSuccessorSource P L fallback
      operation defaultRecord) :
    (certifiedSourcePaidSuccessorLowerStateProgram P L
      fallback operation defaultRecord).run source =
      ((sourcePaidStackRawLowerFrameProgram P L fallback
        operation defaultRecord).run source.val.val).2 := by
  rfl

/-- Print the complete table, current support frame, and fresh type
cache from the same certified source. -/
noncomputable def certifiedSourcePaidSuccessorRetainedProgram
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
  let table := certifiedSourcePaidSuccessorRayTableProgram P L
    hfinite fallback operation hmalTsev hcommon defaultRecord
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
      (sourcePaidSuccessorCacheFixedReset P L certificate
        hfinite fallback operation hmalTsev hcommon tables)
  let tableOnly : Program _ _ TableState Table :=
    projectFirst Table State
  let frameOnly : Program _ _ TableState State :=
    projectSecond Table State
  let retained := tableOnly.fanout (frameOnly.fanout cache)
  exact retained.comp tableFrame

/-- The retained successor program computes the retained packets. -/
@[simp] theorem certifiedSourcePaidSuccessorRetainedProgram_run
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
    (tables : MalTsevPaletteTables L operation)
    (defaultRecord : OriginalMarginalPacketRecord P L)
    (default : Fin d)
    (source : CertifiedSourcePaidSuccessorSource P L fallback
      operation defaultRecord) :
    (certifiedSourcePaidSuccessorRetainedProgram P L
      certificate hfinite fallback operation hmalTsev hcommon
      tables defaultRecord default).run source =
      let table := (certifiedSourcePaidSuccessorRayTableProgram
        P L hfinite fallback operation hmalTsev hcommon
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
          (sourcePaidSuccessorCacheFixedReset P L certificate
            hfinite fallback operation hmalTsev hcommon
              tables)).run (table, frame.2))) := by
  rfl

/-- The actual packet-record printer on a proof-erased semantic
lower-frame source. -/
noncomputable def certifiedSourcePaidSuccessorPacketPrinter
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
    (sourcePaidSuccessorClassFixedReset P L certificate hfinite
      fallback operation hmalTsev hcommon tables)).comp
    (certifiedSourcePaidSuccessorRetainedProgram P L certificate
      hfinite fallback operation hmalTsev hcommon tables
        defaultRecord default)

/-- The printed packet gives exact rows at the current stack
length. The source certificate supplies the lower support frame;
the fresh type-cache search supplies each numeric class. -/
theorem certifiedSourcePaidSuccessorPacketPrinter_exact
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
    (tables : MalTsevPaletteTables L operation)
    (defaultRecord : OriginalMarginalPacketRecord P L)
    (default : Fin d)
    (source : CertifiedSourcePaidSuccessorSource P L fallback
      operation defaultRecord)
    (hpositive : 0 < sourcePaidSuccessorPrefixArity P L
      fallback operation source.val) :
    HasExactOriginalMarginalPacketRecordAt P L fallback
      operation source.val.val.1 source.val.val.2.length
      ((certifiedSourcePaidSuccessorPacketPrinter P L
        certificate hfinite fallback operation hmalTsev
        hcommon tables defaultRecord default).run source) := by
  let capConstant := sourcePaidAdaptiveFixedRowCapConstant P L
    fallback operation
  let capExponent := sourcePaidAdaptiveFixedRowCapExponent P L
    fallback operation
  let hexactRow := fun source pre hcount =>
    sourcePaidAdaptiveFixedRowCaps_exact P L fallback
      operation source pre hcount
  let classReset := sourcePaidSuccessorClassFixedReset P L
    certificate hfinite fallback operation hmalTsev hcommon
      tables
  let cacheReset := sourcePaidSuccessorCacheFixedReset P L
    certificate hfinite fallback operation hmalTsev hcommon
      tables
  let table := (certifiedSourcePaidSuccessorRayTableProgram P L
    hfinite fallback operation hmalTsev hcommon defaultRecord
      default).run source
  let frame := (sourcePaidStackRawLowerFrameProgram P L fallback
    operation defaultRecord).run source.val.val
  let cache := (sourcePaidSuccessorFreshTypeCacheProgram P L
    fallback operation default capConstant capExponent hexactRow
      cacheReset).run (table, frame.2)
  have hsource : table.val.1 = source.val := by
    simp [table, certifiedSourcePaidSuccessorRayTableProgram_run_val]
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
  have hvalid := sourcePaidSuccessorFreshTypeCacheProgram_valid
    P L certificate fallback operation default capConstant
      capExponent hexactRow hmalTsev cacheReset table hcount
      hpreserves frame.2.1 hmarkers frame.2.2 hrows hframe
  have hfamily := sourcePaidSuccessorClassSweep_isPhysicalFamily
    P L hfinite certificate fallback operation hmalTsev
      hcommon default capConstant capExponent hexactRow
      classReset table hcount hpositive' frame.2.1 hmarkers
      frame.2.2 hrows hframe cache hvalid.1 hvalid.2.1
      hvalid.2.2
  have hexact := sourcePaidSuccessorPacketRecordProgram_hasExactRows
    P L fallback operation hmalTsev default capConstant
      capExponent hexactRow classReset table hcount
      frame.2.1 frame.2.2 cache hfamily
  simpa only [certifiedSourcePaidSuccessorPacketPrinter,
    Program.comp_run, certifiedSourcePaidSuccessorRetainedProgram_run,
    table, frame, cache, capConstant, capExponent,
    hexactRow, classReset, cacheReset,
    certifiedSourcePaidSuccessorRayTableProgram_run_val]
    using hexact

end SymPlGH.Problem.CaiChen
