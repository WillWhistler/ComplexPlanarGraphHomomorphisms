module

public import SymPlGH.Problem.CaiChenSource.CaiChenSourceBuiltPhysicalRecordValid
public import SymPlGH.Problem.CaiChenSplit.CaiChenSplitLocalPriorStatesPackets

/-!
# Physical record from preceding class states

The previous class states print the current ambient support frame.
Ray discovery and fresh type search then print one complete physical
record at that same split. The fixed-split scalar client and its bit
cap remain explicit resources.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Core
open SymPlGH.Statement
open SymPlGH.Complexity.Structured

section

variable {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (hfinite : L.FiniteFrameAt (d * d))
    (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (hmalTsev : IsMalTsev operation)
    (scalar : Program
      (OriginalMarginalRowContext P L × Fin d) P.K
      (prodBitEncoding
        (originalMarginalRowContextEncoding P L)
        (finBitEncoding d)) P.bitEncoding)
    (scalarConstant exponent : ℕ)
    (houtput : ∀ input :
      OriginalMarginalRowContext P L × Fin d,
      P.bitEncoding.size (scalar.run input) ≤
        scalarConstant *
          ((prodBitEncoding
            (originalMarginalRowContextEncoding P L)
            (finBitEncoding d)).size input + 1) ^
          exponent)
    (rayReset : PublicAdaptivePhysicalFullState P L)
    (cacheReset : PhysicalTypeSearchFullState
      (ExactOriginalRaySource P L scalar) d)

/-- One source-paid physical record transition from preceding class
states, with no supplied current support frame, ray table, or cache. -/
noncomputable def priorClassPhysicalRecordProgramAt :
    Program
      (SplitLocalPriorClassSource P L operation scalar)
      (OriginalMarginalPhysicalRecord P L)
      (splitLocalPriorClassSourceEncoding P L
        operation scalar)
      (originalMarginalPhysicalRecordEncoding P L) :=
  (sourceBuiltOriginalMarginalPhysicalRecordProgramAt
    P L hfinite default operation hmalTsev scalar
      scalarConstant exponent houtput rayReset cacheReset).comp
    (higherClassStatesPhysicalSourceProgram P L default
      operation hmalTsev scalar)

/-- The prior class record program computes the prior class physical record. -/
@[simp] theorem priorClassPhysicalRecordProgram_at_run
    (source : SplitLocalPriorClassSource P L
      operation scalar) :
    (priorClassPhysicalRecordProgramAt P L hfinite default
      operation hmalTsev scalar scalarConstant exponent
      houtput rayReset cacheReset).run source =
    (sourceBuiltOriginalMarginalPhysicalRecordProgramAt
      P L hfinite default operation hmalTsev scalar
      scalarConstant exponent houtput rayReset cacheReset).run
        ((higherClassStatesPhysicalSourceProgram P L default
          operation hmalTsev scalar).run source) := by
  rfl

end

end SymPlGH.Problem.CaiChen
