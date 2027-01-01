module

public import SymPlGH.Problem.CaiChenPaper.CaiChenPaperBOPacketRecordBitCap
public import SymPlGH.Problem.CaiChenPaper.CaiChenPaperBORayTableSourceBitCap
public import SymPlGH.Problem.CaiChenPaper.CaiChenPaperBOSourceBuiltPacketValid

/-!
# Source-paid completed packet bound under paper BO

The printed ray table has a bound in the original checked CSP word.
Together with a source-paid ambient frame row count, this bounds the
whole packet independently of the descent depth.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Statement
open SymPlGH.Complexity.Structured

/-- Under block orthogonality, the source-built packet record is bounded by the source. -/
theorem sourceBuiltCompletedPacketRecordProgram_at_size_le_source_of_paperBO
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
    (classReset : PhysicalTypeSearchFullState
      (NumericSwapSequenceContext
        (ExactOriginalRaySource P L scalar)) d)
    (source : SplitLocalPhysicalSource P L operation scalar)
    (hpositive : 0 <
      originalMarginalPrefixArity P L source.val.1)
    (hpreservesClass : ∀ classId : Fin d,
      PreservesRelation operation
        (OriginalMarginalRayClassFiber P L scalar fallback
          ((certifiedPhysicalRayTableSourceProgramAtOfPaperBO P L
            hBO fallback operation hmalTsev scalar
            scalarConstant exponent houtput rayReset).run
              source).val classId))
    (ambientRowsBound : ℕ)
    (hambientCount : source.val.2.2.length ≤
      ambientRowsBound) :
    (originalMarginalPacketRecordEncoding P L).size
      ((sourceBuiltCompletedPacketRecordProgramAtOfPaperBO P L
        hBO fallback operation hmalTsev scalar
        scalarConstant exponent houtput rayReset
        cacheReset classReset).run source) ≤
    completedPhysicalPacketRecordBitBudget P L
      ((checkedRawCSPBitEncoding L).size
        source.val.1.1)
      (adaptiveRegistryBitBudget d
        (originalMarginalFieldSourceBitBudget P L
          ((checkedRawCSPBitEncoding L).size
            source.val.1.1)))
      ambientRowsBound := by
  let table :=
    (certifiedPhysicalRayTableSourceProgramAtOfPaperBO P L
      hBO fallback operation hmalTsev scalar
      scalarConstant exponent houtput rayReset).run source
  let cache :=
    (originalMarginalFreshTypeCacheProgramAt P L scalar
      fallback operation cacheReset).run
        (table, source.val.2)
  let retained : SplitLocalClassRetained P L scalar :=
    (table, (source.val.2, cache))
  have hbase : table.val.val.1 = source.val.1 := by
    dsimp only [table]
    rw [certifiedPhysicalRayTableSourceProgram_at_run_val_of_paperBO]
    exact certifiedPhysicalRayTableSourceProgram_base_of_paperBO
      P L hBO fallback operation hmalTsev scalar
        scalarConstant exponent houtput rayReset source
  have hpositive' : 0 <
      originalMarginalPrefixArity P L
        retained.1.val.val.1 := by
    change 0 < originalMarginalPrefixArity P L
      table.val.val.1
    rw [hbase]
    exact hpositive
  have hvalid : IsValidOriginalMarginalPhysicalRecordAt
      P L operation scalar fallback
        (retained.1.val, retained.2) := by
    have h := sourceBuiltCompletedPacketRecordProgram_at_valid_of_paperBO
      P L hBO fallback operation hmalTsev scalar
      scalarConstant exponent houtput rayReset cacheReset
      classReset source
    rw [sourceBuiltCompletedPacketRecordProgram_at_of_paperBO_run,
      completedHigherPacketRecordProgram_run] at h
    exact h
  have htable :
      (listBitEncoding
        (listBitEncoding P.bitEncoding)).size
          retained.1.val.val.2 ≤
      adaptiveRegistryBitBudget d
        (originalMarginalFieldSourceBitBudget P L
          ((checkedRawCSPBitEncoding L).size
            source.val.1.1)) := by
    exact certifiedPhysicalRayTableSourceProgram_at_tableSize_of_paperBO
      P L hBO fallback operation hmalTsev scalar
        scalarConstant exponent houtput rayReset source
  rw [sourceBuiltCompletedPacketRecordProgram_at_of_paperBO_run]
  have hrecord := completedHigherPacketRecordProgram_size_le_source_of_paperBO
    P L hBO scalar fallback operation hmalTsev
      classReset retained hpositive' hvalid hpreservesClass
      ambientRowsBound hambientCount
      (adaptiveRegistryBitBudget d
        (originalMarginalFieldSourceBitBudget P L
          ((checkedRawCSPBitEncoding L).size
            source.val.1.1))) htable
  simpa only [retained, table, cache, hbase]
    using hrecord


end SymPlGH.Problem.CaiChen
