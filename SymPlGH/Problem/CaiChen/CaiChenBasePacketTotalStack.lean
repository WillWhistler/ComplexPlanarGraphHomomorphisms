module

public import SymPlGH.Problem.CaiChen.CaiChenBasePacketTotalInput

/-!
# Total source-built suffix-zero packet stack

The public checked CSP is the sole runtime input. For at least two
variables, the totalizer passes the original code to the certified
root printer, yielding a source-paid stage-one stack. Smaller codes
are handled by the separate terminal evaluator.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Statement
open SymPlGH.Complexity.Structured
open SymPlGH.Problem.CSP

/-- The program printing the suffix-zero packet stack of every checked source. -/
noncomputable def basePacketTotalStackProgram
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (hfinite : L.FiniteFrameAt (d * d))
    (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (hmalTsev : IsMalTsev operation)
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
          (terminalMarginalScalarProgram P L fallback))) d) :
    Program (CheckedRawCSP L)
      (OriginalMarginalPacketStack P L)
      (checkedRawCSPBitEncoding L)
      (originalMarginalPacketStackEncoding P L) :=
  (basePacketStackProgram P L hfinite fallback operation
    hmalTsev tables scalarConstant exponent houtput
      rayReset cacheReset classReset).comp
        (basePacketInputTotalizerProgram L)

/-- The total stack program computes the base packet stack. -/
@[simp] theorem basePacketTotalStackProgram_run
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (hfinite : L.FiniteFrameAt (d * d))
    (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (hmalTsev : IsMalTsev operation)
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
    (input : CheckedRawCSP L) :
    (basePacketTotalStackProgram P L hfinite fallback
      operation hmalTsev tables scalarConstant exponent
        houtput rayReset cacheReset classReset).run input =
      (basePacketStackProgram P L hfinite fallback
        operation hmalTsev tables scalarConstant exponent
          houtput rayReset cacheReset classReset).run
            ((basePacketInputTotalizerProgram L).run input) := by
  rfl

/-- The total program yields an exact stage-one packet stack on
every public input that reaches the packet branch. -/
theorem basePacketTotalStackProgram_stage_one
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
    (input : CheckedRawCSP L)
    (hcount : 2 ≤ input.val.variableCount) :
    IsSourcePaidPacketStage P L fallback operation input 1
      ((basePacketTotalStackProgram P L hfinite fallback
        operation hmalTsev tables scalarConstant exponent
          houtput rayReset cacheReset classReset).run
            input) := by
  let root := (basePacketInputTotalizerProgram L).run input
  have hroot := basePacketStackProgram_stage_one P L
    certificate hfinite fallback operation hmalTsev
    hcommon tables scalarConstant exponent houtput
    rayReset cacheReset classReset root
  have hcode : root.val = input :=
    basePacketInputTotalizerProgram_of_two_le L input
      hcount
  simpa only [basePacketTotalStackProgram_run, hcode]
    using hroot

end SymPlGH.Problem.CaiChen
