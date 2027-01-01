module

public import SymPlGH.Problem.CaiChenPaper.CaiChenPaperBOSourcePaidAdaptiveBuiltCompleteTable
public import SymPlGH.Problem.CaiChenSource.CaiChenSourcePaidAdaptiveFixedReset

/-!
# Fixed-reset successor table under paper BO

The overflow payload is the empty checked CSP and packet stack. The
source-paid cap prevents this branch on every certified BO source.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Statement
open SymPlGH.Complexity.Structured

/-- The adaptive successor fold with a fixed reset under the paper's purified BO hypothesis. -/
noncomputable def paperBOBuiltSourcePaidAdaptiveSourceCappedFoldProgramFixedReset
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (hBO : HasPaperPurifiedBO P L)
    (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (hmalTsev : IsMalTsev operation)
    (defaultRecord : OriginalMarginalPacketRecord P L)
    (default : Fin d) :
    Program
      (PaperBOBuiltSourcePaidSuccessorSource P L hBO fallback
        operation hmalTsev)
      (ℕ × SourcePaidAdaptivePhysicalFullState P L fallback
        operation)
      (paperBOBuiltSourcePaidSuccessorSourceEncoding P L hBO
        fallback operation hmalTsev)
      (cappedThreadStateEncoding
        (sourcePaidAdaptiveControllerStateEncoding P L fallback
          operation)) :=
  paperBOBuiltSourcePaidAdaptiveSourceCappedFoldProgram P L hBO
    fallback operation hmalTsev defaultRecord default
    (sourcePaidAdaptiveFixedRowCapConstant P L fallback operation)
    (sourcePaidAdaptiveFixedRowCapExponent P L fallback operation)
    (sourcePaidAdaptiveFixedReset P L fallback operation)

/-- Under block orthogonality, the capped fold with a fixed reset produces a complete table. -/
theorem paperBOBuiltSourcePaidAdaptiveSourceCappedFoldProgram_fixedReset_completeTable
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
      fallback operation hmalTsev) :
    IsCompleteRayClassTable P
      (sourcePaidSuccessorPrefixArity P L fallback operation)
      (SourcePaidSuccessorRowSupported P L fallback operation)
      (sourcePaidSuccessorRowValue P L fallback operation)
      (source.val,
        ((paperBOBuiltSourcePaidAdaptiveSourceCappedFoldProgramFixedReset
          P L hBO fallback operation hmalTsev defaultRecord
          default).run source).2.2.1) := by
  exact paperBOBuiltSourcePaidAdaptiveSourceCappedFoldProgram_completeTable
    P L hBO fallback operation hmalTsev hcommon defaultRecord
    default (sourcePaidAdaptiveFixedReset P L fallback operation)
    source

end SymPlGH.Problem.CaiChen
