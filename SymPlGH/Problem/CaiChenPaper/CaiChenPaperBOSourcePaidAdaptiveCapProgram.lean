module

public import SymPlGH.Problem.CaiChenSource.CaiChenSourcePaidAdaptiveFold
public import SymPlGH.Problem.CaiChenPaper.CaiChenPaperBOBuiltSuccessorSource
public import SymPlGH.Problem.CaiChenPaper.CaiChenPaperBOCertifiedSuccessorLowerFrame
public import SymPlGH.Problem.CaiChenPaper.CaiChenPaperBOSourcePaidAdaptiveOriginalSourceCap

/-!
# Source-printed adaptive successor cap under paper BO

The physical cap depends only on the original checked CSP word. The
runtime source carries the completed BO packet stack; its proof
fields have no encoded payload.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Statement
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open SymPlGH.Complexity.TM2ThreadedListFold

/-- The polynomial-time program sending `source` to `(sourcePaidAdaptiveCapPolynomial P L).eval
    ((checkedRawCSPBitEncoding L).size source.val.val.1)`. -/
noncomputable def paperBOBuiltSourcePaidAdaptiveCapProgram
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (hBO : HasPaperPurifiedBO P L)
    (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (hmalTsev : IsMalTsev operation) :
    Program
      (PaperBOBuiltSourcePaidSuccessorSource P L hBO fallback
        operation hmalTsev)
      ℕ
      (paperBOBuiltSourcePaidSuccessorSourceEncoding P L hBO
        fallback operation hmalTsev)
      unaryNatBitEncoding := by
  let Built := paperBOBuiltSourcePaidSuccessorSourceEncoding P L
    hBO fallback operation hmalTsev
  let Source := sourcePaidPacketStackSourceEncoding P L fallback
    operation
  let C := checkedRawCSPBitEncoding L
  let Base := prodBitEncoding C natBitEncoding
  let raw : Program _ (SourcePaidPacketStackSource P L fallback
      operation) Built Source :=
    Program.eraseSubtype Source
      (IsPaperBOBuiltSourcePaidSuccessorSource P L hBO fallback
        operation hmalTsev)
  let base : Program _ (CheckedRawCSP L × ℕ)
      Built Base :=
    (sourcePaidSuccessorBaseProgram P L fallback operation).comp
      raw
  let checked : Program _ (CheckedRawCSP L) Built C :=
    (projectFirst C natBitEncoding).comp base
  let sourceBits : Program _ ℕ Built unaryNatBitEncoding :=
    (physicalEncodingSizeUnary C).comp checked
  exact (fixedNaturalPolynomialEval
    (sourcePaidAdaptiveCapPolynomial P L)).comp sourceBits

/-- Under block orthogonality, the adaptive cap program returns the cap polynomial evaluated at the
    encoded size of the source. -/
@[simp] theorem paperBOBuiltSourcePaidAdaptiveCapProgram_run
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (hBO : HasPaperPurifiedBO P L)
    (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (hmalTsev : IsMalTsev operation)
    (source : PaperBOBuiltSourcePaidSuccessorSource P L hBO
      fallback operation hmalTsev) :
    (paperBOBuiltSourcePaidAdaptiveCapProgram P L hBO fallback
      operation hmalTsev).run source =
      (sourcePaidAdaptiveCapPolynomial P L).eval
        ((checkedRawCSPBitEncoding L).size
          source.val.val.1) := by
  rfl


/-- The source-capped adaptive successor fold under the paper's purified BO hypothesis. -/
noncomputable def paperBOBuiltSourcePaidAdaptiveSourceCappedFoldProgram
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (hBO : HasPaperPurifiedBO P L)
    (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (hmalTsev : IsMalTsev operation)
    (defaultRecord : OriginalMarginalPacketRecord P L)
    (default : Fin d)
    (capConstant capExponent : ℕ)
    (reset : SourcePaidAdaptivePhysicalFullState P L fallback
      operation) :
    Program
      (PaperBOBuiltSourcePaidSuccessorSource P L hBO fallback
        operation hmalTsev)
      (ℕ × SourcePaidAdaptivePhysicalFullState P L fallback
        operation)
      (paperBOBuiltSourcePaidSuccessorSourceEncoding P L hBO
        fallback operation hmalTsev)
      (cappedThreadStateEncoding (sourcePaidAdaptiveControllerStateEncoding P L fallback operation)) :=
  (sourcePaidAdaptivePreparedFoldProgram P L fallback operation
    default capConstant capExponent reset).comp
      ((paperBOBuiltSourcePaidAdaptiveCapProgram P L hBO fallback
        operation hmalTsev).fanout
        (paperBOBuiltSourcePaidSuccessorFrameProgram P L hBO
          fallback operation hmalTsev defaultRecord))

/-- Under block orthogonality, the capped adaptive fold program runs the prepared fold with the
    adaptive cap and the successor frame of the source. -/
@[simp] theorem paperBOBuiltSourcePaidAdaptiveSourceCappedFoldProgram_run
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (hBO : HasPaperPurifiedBO P L)
    (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (hmalTsev : IsMalTsev operation)
    (defaultRecord : OriginalMarginalPacketRecord P L)
    (default : Fin d)
    (capConstant capExponent : ℕ)
    (reset : SourcePaidAdaptivePhysicalFullState P L fallback
      operation)
    (source : PaperBOBuiltSourcePaidSuccessorSource P L hBO fallback
      operation hmalTsev) :
    (paperBOBuiltSourcePaidAdaptiveSourceCappedFoldProgram P L hBO
      fallback operation hmalTsev defaultRecord default
      capConstant capExponent reset).run source =
    (sourcePaidAdaptivePreparedFoldProgram P L fallback
      operation default capConstant capExponent reset).run
      ((paperBOBuiltSourcePaidAdaptiveCapProgram P L hBO fallback
        operation hmalTsev).run source,
        (paperBOBuiltSourcePaidSuccessorFrameProgram P L hBO
          fallback operation hmalTsev defaultRecord).run
            source) := by
  rfl

end SymPlGH.Problem.CaiChen
