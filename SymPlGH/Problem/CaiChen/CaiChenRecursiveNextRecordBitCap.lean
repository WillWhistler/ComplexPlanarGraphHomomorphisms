module

public import SymPlGH.Problem.CaiChen.CaiChenCompletedPacketStackBitCap
public import SymPlGH.Problem.CaiChenSource.CaiChenSourceBuiltPacketRecord

/-!
# One recursive packet-record byte invariant

The projected lower physical source is printed from the completed
higher record. The next ray table, cache and tagged class family are
then printed from that lower source. This theorem carries the same
original-CSP record budget across that one step.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Core
open SymPlGH.Statement
open SymPlGH.Complexity.Structured

/-- The standard-TM2 one-child constructor: print the lower support
source from the completed record, then print its complete packet
record using the lower exact scalar. -/
noncomputable def completedRecordNextPacketRecordProgram
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (certificate : FiniteTypeStructuralCertificate P L)
    (hfinite : L.FiniteFrameAt (d * d))
    (higherScalar lowerScalar : Program
      (OriginalMarginalRowContext P L × Fin d) P.K
      (prodBitEncoding
        (originalMarginalRowContextEncoding P L)
        (finBitEncoding d)) P.bitEncoding)
    (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (hmalTsev : IsMalTsev operation)
    (higherReset : PhysicalTypeSearchFullState
      (NumericSwapSequenceContext
        (ExactOriginalRaySource P L higherScalar)) d)
    (scalarConstant exponent : ℕ)
    (houtput : ∀ query :
      OriginalMarginalRowContext P L × Fin d,
      P.bitEncoding.size (lowerScalar.run query) ≤
        scalarConstant *
          ((prodBitEncoding
            (originalMarginalRowContextEncoding P L)
            (finBitEncoding d)).size query + 1) ^
          exponent)
    (rayReset : PublicAdaptivePhysicalFullState P L)
    (cacheReset : PhysicalTypeSearchFullState
      (ExactOriginalRaySource P L lowerScalar) d)
    (classReset : PhysicalTypeSearchFullState
      (NumericSwapSequenceContext
        (ExactOriginalRaySource P L lowerScalar)) d) :
    Program
      {retained : SplitLocalClassRetained P L higherScalar //
        IsValidCompletedRecordDescentAt P L
          higherScalar lowerScalar fallback operation
            retained}
      (OriginalMarginalPacketRecord P L)
      (completedRecordDescentSourceEncoding P L
        higherScalar lowerScalar fallback operation)
      (originalMarginalPacketRecordEncoding P L) :=
  (sourceBuiltCompletedPacketRecordProgramAt P L hfinite
    fallback operation hmalTsev lowerScalar scalarConstant
      exponent houtput rayReset cacheReset classReset).comp
    (completedRecordLowerPhysicalSourceProgram P L
      certificate higherScalar lowerScalar fallback
        operation hmalTsev higherReset)

end SymPlGH.Problem.CaiChen
