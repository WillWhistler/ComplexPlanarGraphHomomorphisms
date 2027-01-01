module

public import SymPlGH.Problem.CaiChenSource.CaiChenSourcePaidAdaptiveBuiltTable
public import SymPlGH.Problem.CaiChenSource.CaiChenSourcePaidAdaptiveRootPreservation

/-!
# Complete successor ray table from a source-built packet stack

The packet stack determines the lower frame and current split. A
single fixed pair of scalar cap coefficients serves every stack
depth. The physical search terminates with the exact weighted root,
so its printed registry covers all nonzero successor rays.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Core
open SymPlGH.Statement
open SymPlGH.Complexity.Structured

/-- The fixed source-paid capped search prints the complete ray
table for every source-built successor split. -/
theorem builtSourcePaidAdaptiveSourceCappedFoldProgram_completeTable_exact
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
    (reset : SourcePaidAdaptivePhysicalFullState P L fallback
      operation)
    (source : BuiltSourcePaidSuccessorSource P L hfinite
      fallback operation hmalTsev) :
    IsCompleteRayClassTable P
      (sourcePaidSuccessorPrefixArity P L fallback operation)
      (SourcePaidSuccessorRowSupported P L fallback operation)
      (sourcePaidSuccessorRowValue P L fallback operation)
      (source.val,
        ((sourcePaidAdaptiveSourceCappedFoldProgram P L hfinite
          fallback operation hmalTsev defaultRecord default
          (sourcePaidAdaptiveFixedRowCapConstant P L fallback
            operation)
          (sourcePaidAdaptiveFixedRowCapExponent P L fallback
            operation) reset).run source).2.2.1) := by
  apply builtSourcePaidAdaptiveSourceCappedFoldProgram_completeTable_fixedCaps
    P L certificate hfinite fallback operation hmalTsev hcommon
    defaultRecord default reset source
  intro state
  dsimp only
  intro hstate hroot
  let frame := (builtSourcePaidSuccessorFrameProgram P L hfinite
    fallback operation hmalTsev defaultRecord).run source
  let scalar : Program
      (OriginalMarginalRowContext P L × Fin d) P.K
      (prodBitEncoding
        (originalMarginalRowContextEncoding P L)
        (finBitEncoding d)) P.bitEncoding :=
    constant _ P.bitEncoding 0
  exact sourcePaidAdaptivePhysicalStepProgram_preserves_rootExact
    P L hfinite fallback operation default hmalTsev scalar
    (sourcePaidAdaptiveFixedRowCapConstant P L fallback
      operation)
    (sourcePaidAdaptiveFixedRowCapExponent P L fallback
      operation)
    (fun source pre hcount =>
      sourcePaidAdaptiveFixedRowCaps_exact P L fallback
        operation source pre hcount)
    source.val
    (builtSourcePaidSuccessorSource_count P L hfinite
      fallback operation hmalTsev source)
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
      source) state hstate hroot

end SymPlGH.Problem.CaiChen
