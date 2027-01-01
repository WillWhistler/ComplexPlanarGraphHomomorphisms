module

public import SymPlGH.Problem.CaiChen.CaiChenCertifiedSuccessorPacketNextFrame
public import SymPlGH.Problem.CaiChenPaper.CaiChenPaperBOCertifiedSuccessorPacketSize
public import SymPlGH.Problem.CaiChenPaper.CaiChenPaperBOSourcePaidSuccessorNextFrame

/-!
# Next semantic successor frame from a BO packet

The newly printed packet supplies the exact lower-frame contract for
the following split, without fixed-split constructor provenance.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Core
open SymPlGH.Statement
open SymPlGH.Complexity.Structured
open SymPlGH.Problem.CSP


/-- Under block orthogonality, the successor packet printer produces the next frame. -/
theorem certifiedSourcePaidSuccessorPacketPrinter_nextFrame_of_paperBO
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
    (hroomNew : (source.val.val.2 ++
      [(certifiedSourcePaidSuccessorPacketPrinterOfPaperBO P L
        hBO fallback operation hmalTsev
        hcommon tables defaultRecord default).run source]).length +
      2 ≤ source.val.val.1.val.variableCount)
    (hpaidNew : IsSourcePaidOriginalMarginalPacketStack P L
      fallback operation source.val.val.1
      (source.val.val.2 ++
        [(certifiedSourcePaidSuccessorPacketPrinterOfPaperBO P L
          hBO fallback operation hmalTsev
          hcommon tables defaultRecord default).run source])) :
    IsCertifiedSourcePaidSuccessorLowerFrame P L fallback
      operation defaultRecord
      ⟨(source.val.val.1, source.val.val.2 ++
        [(certifiedSourcePaidSuccessorPacketPrinterOfPaperBO P L
          hBO fallback operation hmalTsev
          hcommon tables defaultRecord default).run source]),
        hpaidNew⟩ := by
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
    simpa only [hsource] using source.property.count P L fallback
      operation defaultRecord source.val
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
  have hrecord :
      (certifiedSourcePaidSuccessorPacketPrinterOfPaperBO P L
        hBO fallback operation hmalTsev
        hcommon tables defaultRecord default).run source =
      (sourcePaidSuccessorPacketRecordProgram P L fallback
        operation default capConstant capExponent hexactRow
        classReset).run (table, (frame.2, cache)) := by
    rfl
  have hroomNew' : (table.val.1.val.2 ++
      [(sourcePaidSuccessorPacketRecordProgram P L fallback
        operation default capConstant capExponent hexactRow
        classReset).run (table, (frame.2, cache))]).length +
      2 ≤ table.val.1.val.1.val.variableCount := by
    simpa only [hsource, hrecord] using hroomNew
  have hpaidNew' : IsSourcePaidOriginalMarginalPacketStack P L
      fallback operation table.val.1.val.1
      (table.val.1.val.2 ++
        [(sourcePaidSuccessorPacketRecordProgram P L fallback
          operation default capConstant capExponent hexactRow
          classReset).run (table, (frame.2, cache))]) := by
    simpa only [hsource, hrecord] using hpaidNew
  have hnext := sourcePaidSuccessorPacketRecord_nextFrame_of_paperBO
    P L hBO fallback operation hmalTsev
      hcommon default defaultRecord capConstant capExponent
      hexactRow classReset table frame.2.1 hmarkers frame.2.2
      hrows hframe cache hvalid.1 hvalid.2.1 hvalid.2.2
      hroomNew' hpaidNew'
  simpa only [hsource, hrecord] using hnext


end SymPlGH.Problem.CaiChen
