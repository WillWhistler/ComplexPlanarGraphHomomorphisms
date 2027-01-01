module

public import SymPlGH.Problem.CaiChen.CaiChenBasePacketRecordProgram
public import SymPlGH.Problem.CaiChen.CaiChenRecursiveNextRecordBitCap
public import SymPlGH.Problem.CaiChen.CaiChenRecursivePacketStackIndexedTransition
public import SymPlGH.Problem.CaiChen.CaiChenUniformDescentEntryProgram

/-!
# Proof-erased provenance of stored physical packets

An exact packet equation alone does not certify its physical table,
type cache, and tagged class sweep. This predicate records that the
literal stored bytes were printed by the checked source-built packet
constructor at their indexed split. The witness lives in `Prop` and
adds no bytes to the runtime checked CSP or packet stack.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Statement
open SymPlGH.Complexity.Structured
open SymPlGH.Problem.CSP

set_option maxRecDepth 4096

/-- The stored record is the actual output of a certified physical
packet constructor at this source and suffix. The exact scalar
client may differ between suffix levels; the runtime record itself
contains no client Program or proof object. -/
def IsSourceBuiltPacketRecordAt
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (hfinite : L.FiniteFrameAt (d * d))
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
          (sourceBuiltCompletedPacketRecordProgramAt P L
            hfinite fallback operation hmalTsev scalar
            scalarConstant exponent houtput rayReset
            cacheReset classReset).run source

/-- Every direct source-built packet has literal provenance. -/
theorem isSourceBuiltPacketRecordAt_of_source
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (hfinite : L.FiniteFrameAt (d * d))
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
    IsSourceBuiltPacketRecordAt P L hfinite fallback
      operation hmalTsev input index
      ((sourceBuiltCompletedPacketRecordProgramAt P L
        hfinite fallback operation hmalTsev scalar
        scalarConstant exponent houtput rayReset cacheReset
        classReset).run source) := by
  exact ⟨scalar, scalarConstant, exponent, houtput,
    rayReset, cacheReset, classReset, source, hbase, rfl⟩

/-- Literal source-built provenance fixes the checked CSP and
suffix physically stored in the packet table. -/
theorem isSourceBuiltPacketRecordAt_base
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (hfinite : L.FiniteFrameAt (d * d))
    (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (hmalTsev : IsMalTsev operation)
    (input : CheckedRawCSP L) (index : ℕ)
    (record : OriginalMarginalPacketRecord P L)
    (hrecord : IsSourceBuiltPacketRecordAt P L hfinite
      fallback operation hmalTsev input index record) :
    record.1.1.val.1 = (input, index) := by
  obtain ⟨scalar, scalarConstant, exponent, houtput,
    rayReset, cacheReset, classReset, source, hbase,
    rfl⟩ := hrecord
  rw [sourceBuiltCompletedPacketRecordProgram_at_run,
    completedHigherPacketRecordProgram_run]
  exact (certifiedPhysicalRayTableSourceProgram_base P L
    hfinite fallback operation hmalTsev scalar
    scalarConstant exponent houtput rayReset source).trans
      hbase

/-- The public suffix-zero packet printer establishes provenance
for its literal record. -/
theorem basePacketRecordProgram_sourceBuiltAt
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
    IsSourceBuiltPacketRecordAt P L hfinite fallback
      operation hmalTsev input.val 0
      ((basePacketRecordProgram P L hfinite fallback
        operation hmalTsev tables scalarConstant exponent
        houtput rayReset cacheReset classReset).run input) := by
  let source := (basePhysicalSourceProgram P L operation
    hmalTsev tables fallback).run input
  have hbase : source.val.1 = (input.val, 0) := by
    rw [basePhysicalSourceProgram_run_val]
  change IsSourceBuiltPacketRecordAt P L hfinite fallback
    operation hmalTsev input.val 0
    ((sourceBuiltCompletedPacketRecordProgramAt P L
      hfinite fallback operation hmalTsev
      (terminalMarginalScalarProgram P L fallback)
      scalarConstant exponent houtput rayReset cacheReset
      classReset).run source)
  exact isSourceBuiltPacketRecordAt_of_source P L hfinite
    fallback operation hmalTsev _ scalarConstant exponent
    houtput rayReset cacheReset classReset source input.val
    0 hbase

/-- Every selected stored packet has literal source-built
provenance at its own stack index. -/
def IsSourceBuiltPacketStack
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (hfinite : L.FiniteFrameAt (d * d))
    (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (hmalTsev : IsMalTsev operation)
    (input : CheckedRawCSP L)
    (stack : OriginalMarginalPacketStack P L) : Prop :=
  ∀ (index : ℕ) (record : OriginalMarginalPacketRecord P L),
    stack[index]? = some record →
      IsSourceBuiltPacketRecordAt P L hfinite fallback
        operation hmalTsev input index record

/-- The empty stack is source-built. -/
theorem isSourceBuiltPacketStack_nil
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (hfinite : L.FiniteFrameAt (d * d))
    (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (hmalTsev : IsMalTsev operation)
    (input : CheckedRawCSP L) :
    IsSourceBuiltPacketStack P L hfinite fallback operation
      hmalTsev input [] := by
  intro index record hselected
  simp at hselected

/-- Appending a source-built record keeps a stack source-built. -/
theorem isSourceBuiltPacketStack_snoc
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (hfinite : L.FiniteFrameAt (d * d))
    (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (hmalTsev : IsMalTsev operation)
    (input : CheckedRawCSP L)
    (stack : OriginalMarginalPacketStack P L)
    (record : OriginalMarginalPacketRecord P L)
    (hstack : IsSourceBuiltPacketStack P L hfinite fallback
      operation hmalTsev input stack)
    (hrecord : IsSourceBuiltPacketRecordAt P L hfinite
      fallback operation hmalTsev input stack.length record) :
    IsSourceBuiltPacketStack P L hfinite fallback operation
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
theorem basePacketStackProgram_sourceBuilt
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
    IsSourceBuiltPacketStack P L hfinite fallback operation
      hmalTsev input.val
      ((basePacketStackProgram P L hfinite fallback
        operation hmalTsev tables scalarConstant exponent
        houtput rayReset cacheReset classReset).run input) := by
  rw [basePacketStackProgram_run]
  apply isSourceBuiltPacketStack_snoc P L hfinite fallback
    operation hmalTsev input.val [] _
  · exact isSourceBuiltPacketStack_nil P L hfinite fallback
      operation hmalTsev input.val
  · exact basePacketRecordProgram_sourceBuiltAt P L hfinite
      fallback operation hmalTsev tables scalarConstant
      exponent houtput rayReset cacheReset classReset input

end SymPlGH.Problem.CaiChen
