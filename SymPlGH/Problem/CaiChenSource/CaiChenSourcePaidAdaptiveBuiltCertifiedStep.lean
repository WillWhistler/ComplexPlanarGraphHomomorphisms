module

public import SymPlGH.Problem.CaiChenSource.CaiChenSourcePaidAdaptivePhysicalCertified
public import SymPlGH.Problem.CaiChen.CaiChenBuiltSourcePaidSuccessorSource
public import SymPlGH.Problem.CaiChenSource.CaiChenSourcePaidSuccessorRow

/-!
# Certified source-built successor step

The packet-derived lower frame and common Mal'tsev operation supply
the resources for the concrete source-paid physical controller. Its
entered branch is independent of the dummy scalar program used to
invoke the old physical-only proof.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Core
open SymPlGH.Statement
open SymPlGH.Complexity.Structured

/-- The fixed source-paid controller preserves certified state for
the frame printed from an actual packet stack. -/
theorem builtSourcePaidAdaptivePhysicalStep_certified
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
    (defaultRecord : OriginalMarginalPacketRecord P L)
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
    (source : BuiltSourcePaidSuccessorSource P L hfinite
      fallback operation hmalTsev)
    (state : SourcePaidAdaptivePhysicalFullState P L fallback
      operation)
    (hstate : let frame :=
        (builtSourcePaidSuccessorFrameProgram P L hfinite
          fallback operation hmalTsev defaultRecord).run source
      IsCertifiedSourcePaidAdaptiveFoldState P L fallback
        operation source.val
        (builtSourcePaidSuccessorSource_count P L hfinite
          fallback operation hmalTsev source)
        frame.2.1 frame.2.2 default state) :
    let frame :=
      (builtSourcePaidSuccessorFrameProgram P L hfinite
        fallback operation hmalTsev defaultRecord).run source
    IsCertifiedSourcePaidAdaptiveFoldState P L fallback
      operation source.val
      (builtSourcePaidSuccessorSource_count P L hfinite
        fallback operation hmalTsev source)
      frame.2.1 frame.2.2 default
      ((sourcePaidAdaptivePhysicalStepProgram P L fallback
        operation default capConstant capExponent).run state) := by
  let frame := (builtSourcePaidSuccessorFrameProgram P L hfinite
    fallback operation hmalTsev defaultRecord).run source
  let scalar : Program
      (OriginalMarginalRowContext P L × Fin d) P.K
      (prodBitEncoding
        (originalMarginalRowContextEncoding P L)
        (finBitEncoding d)) P.bitEncoding :=
    constant _ P.bitEncoding 0
  exact sourcePaidAdaptivePhysicalStepProgram_certified
    P L hfinite fallback operation default hmalTsev scalar
    capConstant capExponent hexactRow source.val
    (builtSourcePaidSuccessorSource_count P L hfinite fallback
      operation hmalTsev source)
    (builtSourcePaidSuccessorSource_preserves P L hfinite
      fallback operation hmalTsev hcommon source)
    frame.2.1
    (builtSourcePaidSuccessorFrameProgram_markers P L hfinite
      fallback operation hmalTsev defaultRecord source)
    frame.2.2
    (builtSourcePaidSuccessorFrameProgram_rows_width P L
      certificate hfinite fallback operation hmalTsev hcommon
      defaultRecord source)
    (builtSourcePaidSuccessorFrameProgram_frame P L certificate
      hfinite fallback operation hmalTsev hcommon defaultRecord
      source) state hstate

end SymPlGH.Problem.CaiChen
