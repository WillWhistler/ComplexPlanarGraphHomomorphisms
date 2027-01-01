module

public import SymPlGH.Problem.CaiChen.CaiChenBasePacketRecordProgram
public import SymPlGH.Problem.CaiChen.CaiChenBaseFrameRowCap
public import SymPlGH.Problem.CaiChen.CaiChenRecursivePacketStackIndexedTransition
public import SymPlGH.Problem.CaiChen.CaiChenBasePacketClassPreservation

/-!
# Original-input budget for the public suffix-zero packet

The root packet is printed from the checked CSP with fixed palette
tables and a terminal scalar. The class-fiber preservation premise is
explicit. The support-frame row allowance is proved from the physical
fixed-palette frame construction.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Statement
open SymPlGH.Complexity.Structured
open SymPlGH.Problem.CSP

/-- The base packet record is bounded by the source size. -/
theorem basePacketRecordProgram_size_le_source
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (certificate : FiniteTypeStructuralCertificate P L)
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
    (input : BasePacketInput L)
    (hpreservesClass : BasePacketRayClassPreserved P L
      hfinite fallback operation hmalTsev tables
      scalarConstant exponent houtput rayReset input) :
    (originalMarginalPacketRecordEncoding P L).size
      ((basePacketRecordProgram P L hfinite fallback
        operation hmalTsev tables scalarConstant exponent
          houtput rayReset cacheReset classReset).run input) ≤
      completedPacketRecordSourceBudget P L
        ((checkedRawCSPBitEncoding L).size input.val) := by
  let source := (basePhysicalSourceProgram P L operation
    hmalTsev tables fallback).run input
  have hpositive : 0 <
      originalMarginalPrefixArity P L source.val.1 := by
    simpa only [source, basePhysicalSourceProgram_run_val]
      using basePacketInput_positive P L input
  have hambient :=
    basePhysicalSourceProgram_ambientRows_le_source
      P L operation hmalTsev tables fallback input
  have hsize :=
    sourceBuiltCompletedPacketRecordProgram_at_size_le_source
      P L certificate hfinite fallback operation hmalTsev
      (terminalMarginalScalarProgram P L fallback)
      scalarConstant exponent houtput rayReset cacheReset
      classReset source hpositive hpreservesClass
      (expandedAmbientFrameRowBudget d
        ((checkedRawCSPBitEncoding L).size input.val))
      hambient
  simpa only [source, basePacketRecordProgram,
    Program.comp_run, basePhysicalSourceProgram_run_val,
    completedPacketRecordSourceBudget] using hsize

/-- The costed root printer advances the empty stage to one exact,
source-paid suffix-zero packet. The runtime input is only the checked
CSP word; class preservation is an erased local hypothesis. -/
theorem basePacketStackProgram_sourcePaid
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (certificate : FiniteTypeStructuralCertificate P L)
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
    (input : BasePacketInput L)
    (hpreservesClass : BasePacketRayClassPreserved P L
      hfinite fallback operation hmalTsev tables
      scalarConstant exponent houtput rayReset input) :
    IsSourcePaidOriginalMarginalPacketStack P L fallback
      operation input.val
      ((basePacketStackProgram P L hfinite fallback
        operation hmalTsev tables scalarConstant exponent
          houtput rayReset cacheReset classReset).run
            input) := by
  let record :=
    (basePacketRecordProgram P L hfinite fallback
      operation hmalTsev tables scalarConstant exponent
        houtput rayReset cacheReset classReset).run input
  have hrecord := basePacketRecordProgram_hasExactRows
    P L certificate hfinite fallback operation hmalTsev
      tables scalarConstant exponent houtput rayReset
      cacheReset classReset input hpreservesClass
  have hsize := basePacketRecordProgram_size_le_source
    P L certificate hfinite fallback operation hmalTsev
      tables scalarConstant exponent houtput rayReset
      cacheReset classReset input hpreservesClass
  rw [basePacketStackProgram_run]
  refine ⟨?_, ?_, ?_⟩
  · simpa only [List.nil_append] using
      (validOriginalMarginalPacketStack_snoc P L fallback
        operation input.val [] record .nil hrecord)
  · have h := input.property
    dsimp [IsBasePacketInput] at h
    simpa using (show 1 ≤ input.val.val.variableCount by omega)
  · intro selected hselected
    have heq : selected = record := by
      simpa only [List.mem_singleton] using hselected
    subst selected
    exact hsize

/-- The common primitive-positive closure resource supplies the
class-preservation premise of the source-paid root printer. -/
theorem basePacketStackProgram_sourcePaid_of_commonOperation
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
    (input : BasePacketInput L) :
    IsSourcePaidOriginalMarginalPacketStack P L fallback
      operation input.val
      ((basePacketStackProgram P L hfinite fallback
        operation hmalTsev tables scalarConstant exponent
          houtput rayReset cacheReset classReset).run
            input) := by
  exact basePacketStackProgram_sourcePaid P L certificate
    hfinite fallback operation hmalTsev tables
    scalarConstant exponent houtput rayReset cacheReset
    classReset input
      (basePacketRayClassPreserved_of_commonOperation
        P L hfinite fallback operation hmalTsev hcommon
          tables scalarConstant exponent houtput rayReset
            input)

end SymPlGH.Problem.CaiChen
