module

public import SymPlGH.Problem.CaiChen.CaiChenBasePacketStackSourcePaid
public import SymPlGH.Problem.CaiChenPaper.CaiChenPaperBOBasePacketRecord
public import SymPlGH.Problem.CaiChenPaper.CaiChenPaperBOSourceBuiltPacketBitCap
public import SymPlGH.Problem.CaiChenPaper.CaiChenPaperBOPacketProvenanceSemantic

/-!
# Source-paid suffix-zero packet under paper BO

The base support frame and actual ray table have direct original-CSP
bounds. A common Mal'tsev operation supplies class closure, giving
an exact, source-paid initial packet stack.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Complexity.Structured
open SymPlGH.Problem.CSP

/-- Under block orthogonality the base packet record is bounded by the source size. -/
theorem basePacketRecordProgram_size_le_source_of_paperBO
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (hBO : HasPaperPurifiedBO P L)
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
    (hpreservesClass : ∀ classId : Fin d,
      PreservesRelation operation
        (OriginalMarginalRayClassFiber P L
          (terminalMarginalScalarProgram P L fallback)
          fallback
          ((certifiedPhysicalRayTableSourceProgramAtOfPaperBO
            P L hBO fallback operation hmalTsev
            (terminalMarginalScalarProgram P L fallback)
            scalarConstant exponent houtput rayReset).run
              ((basePhysicalSourceProgram P L operation
                hmalTsev tables fallback).run input)).val
                  classId)) :
    (originalMarginalPacketRecordEncoding P L).size
      ((basePacketRecordProgramOfPaperBO P L hBO fallback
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
    sourceBuiltCompletedPacketRecordProgram_at_size_le_source_of_paperBO
      P L hBO fallback operation hmalTsev
      (terminalMarginalScalarProgram P L fallback)
      scalarConstant exponent houtput rayReset cacheReset
      classReset source hpositive hpreservesClass
      (expandedAmbientFrameRowBudget d
        ((checkedRawCSPBitEncoding L).size input.val))
      hambient
  simpa only [source, basePacketRecordProgramOfPaperBO,
    Program.comp_run, basePhysicalSourceProgram_run_val,
    completedPacketRecordSourceBudget] using hsize

/-- Under block orthogonality, the base packet stack is bounded by the source. -/
theorem basePacketStackProgram_sourcePaid_of_paperBO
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
      ((basePacketStackProgramOfPaperBO P L hBO fallback
        operation hmalTsev tables scalarConstant exponent
          houtput rayReset cacheReset classReset).run input) := by
  let scalar := terminalMarginalScalarProgram P L fallback
  let source := (basePhysicalSourceProgram P L operation
    hmalTsev tables fallback).run input
  let table :=
    (certifiedPhysicalRayTableSourceProgramAtOfPaperBO P L
      hBO fallback operation hmalTsev scalar scalarConstant
      exponent houtput rayReset).run source
  have hclass : ∀ classId : Fin d,
      PreservesRelation operation
        (OriginalMarginalRayClassFiber P L scalar fallback
          table.val classId) := by
    intro classId
    exact originalMarginalRayClassFiber_preserves_of_commonOperation_of_paperBO
      P L hBO scalar fallback table.val
        table.property.1 table.property.2 operation
        hmalTsev hcommon classId
  let record := (basePacketRecordProgramOfPaperBO P L
    hBO fallback operation hmalTsev tables scalarConstant
      exponent houtput rayReset cacheReset classReset).run
        input
  have hrecord : HasExactOriginalMarginalPacketRecordAt
      P L fallback operation input.val 0 record := by
    apply isPaperBOSourceBuiltPacketRecordAt_hasExactRows
      P L hBO fallback operation hmalTsev hcommon
      input.val 0 record
    · exact basePacketRecordProgram_of_paperBO_sourceBuiltAt
        P L hBO fallback operation hmalTsev tables
          scalarConstant exponent houtput rayReset
          cacheReset classReset input
    · exact basePacketInput_positive P L input
  have hsize : (originalMarginalPacketRecordEncoding P L).size
      record ≤ completedPacketRecordSourceBudget P L
        ((checkedRawCSPBitEncoding L).size input.val) := by
    exact basePacketRecordProgram_size_le_source_of_paperBO
      P L hBO fallback operation hmalTsev tables
        scalarConstant exponent houtput rayReset cacheReset
        classReset input hclass
  rw [basePacketStackProgram_of_paperBO_run]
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


end SymPlGH.Problem.CaiChen
