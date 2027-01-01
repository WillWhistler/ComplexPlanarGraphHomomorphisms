module

public import SymPlGH.Problem.CaiChen.CaiChenCertifiedSuccessorRayTableSource
public import SymPlGH.Problem.CaiChenPaper.CaiChenPaperBOCertifiedSuccessorCompleteTable

/-!
# Semantic BO successor ray table as a costed output

The lower-frame certificate and complete-table proof contribute no
encoded payload. The program carries the checked CSP and packet stack.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Statement
open SymPlGH.Complexity.Structured

/-- The program printing the successor ray table under the paper's purified BO hypothesis. -/
noncomputable def certifiedSourcePaidSuccessorRayTableProgramOfPaperBO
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
      (CertifiedSourcePaidSuccessorSource P L fallback
        operation defaultRecord)
      (SourcePaidSuccessorCompleteRayTable P L fallback
        operation)
      (certifiedSourcePaidSuccessorSourceEncoding P L fallback
        operation defaultRecord)
      (sourcePaidSuccessorCompleteRayTableEncoding P L fallback
        operation) := by
  let In := certifiedSourcePaidSuccessorSourceEncoding P L
    fallback operation defaultRecord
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
      (IsCertifiedSourcePaidSuccessorLowerFrame P L fallback
        operation defaultRecord)
  let folded : Program _
      (ℕ × SourcePaidAdaptivePhysicalFullState P L fallback
        operation) In (cappedThreadStateEncoding State) :=
    certifiedSourcePaidAdaptiveCappedFoldProgramFixed P L
      fallback operation defaultRecord default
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
        exact certifiedSourcePaidAdaptiveCappedFoldProgram_fixed_completeTable_of_paperBO
          P L hBO fallback operation hmalTsev hcommon
          defaultRecord default input)

/-- Under the paper's Block Orthogonality, the successor ray table program returns the certified
    successor ray table. -/
@[simp] theorem certifiedSourcePaidSuccessorRayTableProgram_of_paperBO_run_val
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
    (source : CertifiedSourcePaidSuccessorSource P L fallback
      operation defaultRecord) :
    ((certifiedSourcePaidSuccessorRayTableProgramOfPaperBO P L hBO
      fallback operation hmalTsev hcommon defaultRecord default).run
        source).val =
      (source.val,
        ((certifiedSourcePaidAdaptiveCappedFoldProgramFixed P L
          fallback operation defaultRecord default).run
            source).2.2.1) := by
  rfl


end SymPlGH.Problem.CaiChen
