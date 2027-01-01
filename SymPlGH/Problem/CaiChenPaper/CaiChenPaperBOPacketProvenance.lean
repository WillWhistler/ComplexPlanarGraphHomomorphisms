module

public import SymPlGH.Problem.CaiChenPaper.CaiChenPaperBOBasePacketRecord
public import SymPlGH.Problem.CaiChenPaper.CaiChenPaperBOPacketLowerSourceProgram
public import SymPlGH.Problem.CaiChenPaper.CaiChenPaperBOSourceBuiltPacketRecord
public import SymPlGH.Problem.CaiChen.CaiChenStackIndexedPacket
/-!
# Paper-BO provenance of stored packets

Each record is identified with the checked constructor that printed
its physical bytes at the stated source and suffix. The provenance
witnesses are erased from the runtime stack.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Statement
open SymPlGH.Complexity.Structured
open SymPlGH.Problem.CSP

set_option maxRecDepth 4096

/-- The packet record at a split is source-built under the paper's purified BO hypothesis. -/
def IsPaperBOSourceBuiltPacketRecordAt
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (hBO : HasPaperPurifiedBO P L)
    (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (hmalTsev : IsMalTsev operation)
    (input : CheckedRawCSP L) (index : ℕ)
    (record : OriginalMarginalPacketRecord P L) : Prop :=
  ∃ (scalar : Program
      (OriginalMarginalRowContext P L × Fin d) P.K
      (prodBitEncoding
        (originalMarginalRowContextEncoding P L)
        (finBitEncoding d)) P.bitEncoding),
    ∃ (scalarConstant exponent : ℕ),
      ∃ (houtput : ∀ query :
        OriginalMarginalRowContext P L × Fin d,
        P.bitEncoding.size (scalar.run query) ≤
          scalarConstant *
            ((prodBitEncoding
              (originalMarginalRowContextEncoding P L)
              (finBitEncoding d)).size query + 1) ^
                exponent),
      ∃ (rayReset : PublicAdaptivePhysicalFullState P L),
      ∃ (cacheReset : PhysicalTypeSearchFullState
        (ExactOriginalRaySource P L scalar) d),
      ∃ (classReset : PhysicalTypeSearchFullState
        (NumericSwapSequenceContext
          (ExactOriginalRaySource P L scalar)) d),
      ∃ (source : SplitLocalPhysicalSource P L operation
        scalar),
        source.val.1 = (input, index) ∧
        record =
          (sourceBuiltCompletedPacketRecordProgramAtOfPaperBO P L
            hBO fallback operation hmalTsev scalar
            scalarConstant exponent houtput rayReset
            cacheReset classReset).run source

/-- Every direct source-built packet has literal provenance. -/
theorem isPaperBOSourceBuiltPacketRecordAt_of_source
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (hBO : HasPaperPurifiedBO P L)
    (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (hmalTsev : IsMalTsev operation)
    (scalar : Program
      (OriginalMarginalRowContext P L × Fin d) P.K
      (prodBitEncoding
        (originalMarginalRowContextEncoding P L)
        (finBitEncoding d)) P.bitEncoding)
    (scalarConstant exponent : ℕ)
    (houtput : ∀ query :
      OriginalMarginalRowContext P L × Fin d,
      P.bitEncoding.size (scalar.run query) ≤
        scalarConstant *
          ((prodBitEncoding
            (originalMarginalRowContextEncoding P L)
            (finBitEncoding d)).size query + 1) ^
              exponent)
    (rayReset : PublicAdaptivePhysicalFullState P L)
    (cacheReset : PhysicalTypeSearchFullState
      (ExactOriginalRaySource P L scalar) d)
    (classReset : PhysicalTypeSearchFullState
      (NumericSwapSequenceContext
        (ExactOriginalRaySource P L scalar)) d)
    (source : SplitLocalPhysicalSource P L operation scalar)
    (input : CheckedRawCSP L) (index : ℕ)
    (hbase : source.val.1 = (input, index)) :
    IsPaperBOSourceBuiltPacketRecordAt P L hBO fallback
      operation hmalTsev input index
      ((sourceBuiltCompletedPacketRecordProgramAtOfPaperBO P L
        hBO fallback operation hmalTsev scalar
        scalarConstant exponent houtput rayReset cacheReset
        classReset).run source) := by
  exact ⟨scalar, scalarConstant, exponent, houtput,
    rayReset, cacheReset, classReset, source, hbase, rfl⟩

/-- Literal source-built provenance fixes the checked CSP and
suffix physically stored in the packet table. -/
theorem isPaperBOSourceBuiltPacketRecordAt_base
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (hBO : HasPaperPurifiedBO P L)
    (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (hmalTsev : IsMalTsev operation)
    (input : CheckedRawCSP L) (index : ℕ)
    (record : OriginalMarginalPacketRecord P L)
    (hrecord : IsPaperBOSourceBuiltPacketRecordAt P L hBO
      fallback operation hmalTsev input index record) :
    record.1.1.val.1 = (input, index) := by
  obtain ⟨scalar, scalarConstant, exponent, houtput,
    rayReset, cacheReset, classReset, source, hbase,
    rfl⟩ := hrecord
  rw [sourceBuiltCompletedPacketRecordProgram_at_of_paperBO_run,
    completedHigherPacketRecordProgram_run]
  rw [certifiedPhysicalRayTableSourceProgram_at_run_val_of_paperBO]
  exact (certifiedPhysicalRayTableSourceProgram_base_of_paperBO P L
    hBO fallback operation hmalTsev scalar
    scalarConstant exponent houtput rayReset source).trans
      hbase

/-- The public suffix-zero packet printer establishes provenance
for its literal record. -/
theorem basePacketRecordProgram_of_paperBO_sourceBuiltAt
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
              (finBitEncoding d)).size query + 1) ^
                exponent)
    (rayReset : PublicAdaptivePhysicalFullState P L)
    (cacheReset : PhysicalTypeSearchFullState
      (ExactOriginalRaySource P L
        (terminalMarginalScalarProgram P L fallback)) d)
    (classReset : PhysicalTypeSearchFullState
      (NumericSwapSequenceContext
        (ExactOriginalRaySource P L
          (terminalMarginalScalarProgram P L fallback))) d)
    (input : BasePacketInput L) :
    IsPaperBOSourceBuiltPacketRecordAt P L hBO fallback
      operation hmalTsev input.val 0
      ((basePacketRecordProgramOfPaperBO P L hBO fallback
        operation hmalTsev tables scalarConstant exponent
        houtput rayReset cacheReset classReset).run input) := by
  let source := (basePhysicalSourceProgram P L operation
    hmalTsev tables fallback).run input
  have hbase : source.val.1 = (input.val, 0) := by
    rw [basePhysicalSourceProgram_run_val]
  change IsPaperBOSourceBuiltPacketRecordAt P L hBO fallback
    operation hmalTsev input.val 0
    ((sourceBuiltCompletedPacketRecordProgramAtOfPaperBO P L
      hBO fallback operation hmalTsev
      (terminalMarginalScalarProgram P L fallback)
      scalarConstant exponent houtput rayReset cacheReset
      classReset).run source)
  exact isPaperBOSourceBuiltPacketRecordAt_of_source P L hBO
    fallback operation hmalTsev _ scalarConstant exponent
    houtput rayReset cacheReset classReset source input.val
    0 hbase

/-- Every record of the packet stack is source-built under the paper's purified BO hypothesis. -/
def IsPaperBOSourceBuiltPacketStack
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (hBO : HasPaperPurifiedBO P L)
    (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (hmalTsev : IsMalTsev operation)
    (input : CheckedRawCSP L)
    (stack : OriginalMarginalPacketStack P L) : Prop :=
  ∀ (index : ℕ) (record : OriginalMarginalPacketRecord P L),
    stack[index]? = some record →
      IsPaperBOSourceBuiltPacketRecordAt P L hBO fallback
        operation hmalTsev input index record

/-- The empty stack is source-built. -/
theorem isPaperBOSourceBuiltPacketStack_nil
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (hBO : HasPaperPurifiedBO P L)
    (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (hmalTsev : IsMalTsev operation)
    (input : CheckedRawCSP L) :
    IsPaperBOSourceBuiltPacketStack P L hBO fallback operation
      hmalTsev input [] := by
  intro index record hselected
  simp at hselected

/-- Appending a source-built record keeps a stack source-built. -/
theorem isPaperBOSourceBuiltPacketStack_snoc
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (hBO : HasPaperPurifiedBO P L)
    (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (hmalTsev : IsMalTsev operation)
    (input : CheckedRawCSP L)
    (stack : OriginalMarginalPacketStack P L)
    (record : OriginalMarginalPacketRecord P L)
    (hstack : IsPaperBOSourceBuiltPacketStack P L hBO fallback
      operation hmalTsev input stack)
    (hrecord : IsPaperBOSourceBuiltPacketRecordAt P L hBO
      fallback operation hmalTsev input stack.length record) :
    IsPaperBOSourceBuiltPacketStack P L hBO fallback operation
      hmalTsev input (stack ++ [record]) := by
  intro index selected hselected
  by_cases hbefore : index < stack.length
  · rw [List.getElem?_append_left hbefore] at hselected
    exact hstack index selected hselected
  · have hbound : index < (stack ++ [record]).length :=
      (List.getElem?_eq_some_iff.mp hselected).1
    have hindex : index = stack.length := by
      simp only [List.length_append, List.length_singleton]
        at hbound
      omega
    subst index
    rw [List.getElem?_append_right (by omega)] at hselected
    have heq : selected = record := by simpa using hselected.symm
    subst selected
    exact hrecord

/-- The root stack's only stored record has literal constructor
provenance. -/
theorem basePacketStackProgram_of_paperBO_sourceBuilt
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
              (finBitEncoding d)).size query + 1) ^
                exponent)
    (rayReset : PublicAdaptivePhysicalFullState P L)
    (cacheReset : PhysicalTypeSearchFullState
      (ExactOriginalRaySource P L
        (terminalMarginalScalarProgram P L fallback)) d)
    (classReset : PhysicalTypeSearchFullState
      (NumericSwapSequenceContext
        (ExactOriginalRaySource P L
          (terminalMarginalScalarProgram P L fallback))) d)
    (input : BasePacketInput L) :
    IsPaperBOSourceBuiltPacketStack P L hBO fallback operation
      hmalTsev input.val
      ((basePacketStackProgramOfPaperBO P L hBO fallback
        operation hmalTsev tables scalarConstant exponent
        houtput rayReset cacheReset classReset).run input) := by
  rw [basePacketStackProgram_of_paperBO_run]
  apply isPaperBOSourceBuiltPacketStack_snoc P L hBO fallback
    operation hmalTsev input.val [] _
  · exact isPaperBOSourceBuiltPacketStack_nil P L hBO fallback
      operation hmalTsev input.val
  · exact basePacketRecordProgram_of_paperBO_sourceBuiltAt P L hBO
      fallback operation hmalTsev tables scalarConstant
      exponent houtput rayReset cacheReset classReset input

end SymPlGH.Problem.CaiChen
