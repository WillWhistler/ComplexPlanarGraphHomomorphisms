module

public import SymPlGH.Problem.CaiChen.CaiChenCertifiedSuccessorCompleteTable
public import SymPlGH.Problem.CaiChenSource.CaiChenSourcePaidSuccessorClassFrame

/-!
# Certified successor ray table as a physical program output

The semantic lower-frame source carries only checked CSP and packet
stack bytes. Running the fixed capped search prints a ray registry;
its complete-table proof is erased when the result is passed to the
class-frame printer.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Statement
open SymPlGH.Complexity.Structured

/-- The fixed semantic-frame search returns a proof-erased complete
ray table accepted by the class-frame machine. -/
noncomputable def certifiedSourcePaidSuccessorRayTableProgram
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (hfinite : L.FiniteFrameAt (d * d))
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
        exact certifiedSourcePaidAdaptiveCappedFoldProgram_fixed_completeTable
          P L hfinite fallback operation hmalTsev hcommon
          defaultRecord default input)

/-- The successor ray table program returns the certified successor ray table. -/
@[simp] theorem certifiedSourcePaidSuccessorRayTableProgram_run_val
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (hfinite : L.FiniteFrameAt (d * d))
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
    ((certifiedSourcePaidSuccessorRayTableProgram P L hfinite
      fallback operation hmalTsev hcommon defaultRecord default).run
        source).val =
      (source.val,
        ((certifiedSourcePaidAdaptiveCappedFoldProgramFixed P L
          fallback operation defaultRecord default).run
            source).2.2.1) := by
  rfl

end SymPlGH.Problem.CaiChen
