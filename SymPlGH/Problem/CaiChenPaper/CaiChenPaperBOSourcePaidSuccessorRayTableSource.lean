module

public import SymPlGH.Problem.CaiChenPaper.CaiChenPaperBOSourcePaidAdaptiveFixedReset
public import SymPlGH.Problem.CaiChen.CaiChenCertifiedSuccessorRayTableSource

/-!
# Complete successor ray table as a paper-BO program output

The runtime input contains the checked CSP and its source-built
packet stack. Complete weighted-ray coverage is proof erased in the
output type consumed by the class-frame program.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Statement
open SymPlGH.Complexity.Structured

/-- The program printing the complete successor ray table under the paper's purified BO hypothesis. -/
noncomputable def paperBOBuiltSourcePaidSuccessorRayTableProgram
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
    (default : Fin d) :
    Program
      (PaperBOBuiltSourcePaidSuccessorSource P L hBO
        fallback operation hmalTsev)
      (SourcePaidSuccessorCompleteRayTable P L fallback
        operation)
      (paperBOBuiltSourcePaidSuccessorSourceEncoding P L hBO
        fallback operation hmalTsev)
      (sourcePaidSuccessorCompleteRayTableEncoding P L fallback
        operation) := by
  let In := paperBOBuiltSourcePaidSuccessorSourceEncoding P L
    hBO fallback operation hmalTsev
  let Source := sourcePaidPacketStackSourceEncoding P L fallback
    operation
  let Registry := listBitEncoding (listBitEncoding P.bitEncoding)
  let State := sourcePaidAdaptiveControllerStateEncoding P L
    fallback operation
  let Static := prodBitEncoding Source
    (splitLocalClassStateEncoding d)
  let Physical := adaptivePhysicalSearchStateEncoding P
  let source : Program _
      (SourcePaidPacketStackSource P L fallback operation)
      In Source :=
    Program.eraseSubtype Source
      (IsPaperBOBuiltSourcePaidSuccessorSource P L hBO
        fallback operation hmalTsev)
  let folded : Program _
      (ℕ × SourcePaidAdaptivePhysicalFullState P L fallback
        operation) In (cappedThreadStateEncoding State) :=
    paperBOBuiltSourcePaidAdaptiveSourceCappedFoldProgramFixedReset
      P L hBO fallback operation hmalTsev defaultRecord default
  let state : Program _
      (SourcePaidAdaptivePhysicalFullState P L fallback
        operation) In State :=
    (projectSecond unaryNatBitEncoding State).comp folded
  let mutable : Program _ (AdaptivePhysicalSearchState P)
      In Physical :=
    (projectSecond Static Physical).comp state
  let registry : Program _ (List (List P.K)) In Registry :=
    (projectFirst Registry
      (physicalTypeSearchStateEncoding d)).comp mutable
  let raw := source.fanout registry
  exact raw.certifyOutput
    (predicate := IsCompleteRayClassTable P
      (sourcePaidSuccessorPrefixArity P L fallback operation)
      (SourcePaidSuccessorRowSupported P L fallback operation)
      (sourcePaidSuccessorRowValue P L fallback operation)) (by
        intro input
        exact paperBOBuiltSourcePaidAdaptiveSourceCappedFoldProgram_fixedReset_completeTable
          P L hBO fallback operation hmalTsev hcommon
          defaultRecord default input)

/-- Under block orthogonality the successor ray table program computes the ray table. -/
@[simp] theorem paperBOBuiltSourcePaidSuccessorRayTableProgram_run_val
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
    ((paperBOBuiltSourcePaidSuccessorRayTableProgram P L hBO
      fallback operation hmalTsev hcommon defaultRecord default).run
        source).val =
      (source.val,
        ((paperBOBuiltSourcePaidAdaptiveSourceCappedFoldProgramFixedReset
          P L hBO fallback operation hmalTsev defaultRecord
            default).run source).2.2.1) := by
  rfl

end SymPlGH.Problem.CaiChen
