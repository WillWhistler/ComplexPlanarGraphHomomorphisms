module

public import SymPlGH.Problem.CaiChen.CaiChenBasePacketStackSourcePaid
public import SymPlGH.Problem.CaiChen.CaiChenRecursiveStackStage

/-!
# The public root packet as stage one

The source-built suffix-zero packet is the first stage of the
level-indexed physical stack. The checked guarded scalar recursion
can then answer coordinates at suffix one using that stack.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Statement
open SymPlGH.Complexity.Structured
open SymPlGH.Problem.CSP

section

variable {d : ℕ} (P : Presentation d)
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
    (tables : MalTsevPaletteTables L operation)
    (scalarConstant exponent : ℕ)
    (houtput : ∀ query :
      OriginalMarginalRowContext P L × Fin d,
      P.bitEncoding.size
        ((terminalMarginalScalarProgram P L fallback).run
          query) ≤
        scalarConstant *
          ((prodBitEncoding
            (originalMarginalRowContextEncoding P L)
            (finBitEncoding d)).size query + 1) ^ exponent)
    (rayReset : PublicAdaptivePhysicalFullState P L)
    (cacheReset : PhysicalTypeSearchFullState
      (ExactOriginalRaySource P L
        (terminalMarginalScalarProgram P L fallback)) d)
    (classReset : PhysicalTypeSearchFullState
      (NumericSwapSequenceContext
        (ExactOriginalRaySource P L
          (terminalMarginalScalarProgram P L fallback))) d)

include certificate hcommon

/-- The costed singleton printer moves the empty stage to the first
indexed physical stage. -/
theorem basePacketStackProgram_stage_one
    (input : BasePacketInput L) :
    IsSourcePaidPacketStage P L fallback operation
      input.val 1
      ((basePacketStackProgram P L hfinite fallback
        operation hmalTsev tables scalarConstant exponent
          houtput rayReset cacheReset classReset).run
            input) := by
  refine ⟨basePacketStackProgram_sourcePaid_of_commonOperation
    P L certificate hfinite fallback operation hmalTsev
      hcommon tables scalarConstant exponent houtput
        rayReset cacheReset classReset input, ?_⟩
  rw [basePacketStackProgram_run]
  simp

end

end SymPlGH.Problem.CaiChen
