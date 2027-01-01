module

public import SymPlGH.Problem.CaiChen.CaiChenCompletedPacketRecordBitCap
public import SymPlGH.Problem.CaiChen.CaiChenPriorClassAmbientRowCap
public import SymPlGH.Problem.CaiChenSource.CaiChenSourceBuiltPhysicalRecordValid

/-!
# One completed packet record from a source-built table and cache

The printer runs physical ray discovery, then the fresh type cache
on exactly that table, then the tagged class sweep. Its runtime
input is a checked split and ambient support frame.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Statement
open SymPlGH.Complexity.Structured


/-- Print the full packet record from one valid physical split. -/
noncomputable def sourceBuiltCompletedPacketRecordProgramAt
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
        (ExactOriginalRaySource P L scalar)) d) :
    Program (SplitLocalPhysicalSource P L operation scalar)
      (OriginalMarginalPacketRecord P L)
      (splitLocalPhysicalSourceEncoding P L
        operation scalar)
      (originalMarginalPacketRecordEncoding P L) := by
  let Base := prodBitEncoding
    (checkedRawCSPBitEncoding L) natBitEncoding
  let Frame := physicalTypeSearchSourceEncoding d
  let Raw := prodBitEncoding Base Frame
  let In := splitLocalPhysicalSourceEncoding P L
    operation scalar
  let raw : Program _ _ In Raw :=
    Program.eraseSubtype Raw
      (IsValidPhysicalRayTableSource P L operation scalar)
  let frame : Program _ (SplitLocalClassState d) In Frame :=
    (projectSecond Base Frame).comp raw
  let table := certifiedPhysicalRayTableSourceProgramAt
    P L hfinite fallback operation hmalTsev scalar
      scalarConstant exponent houtput rayReset
  let tableFrame := table.fanout frame
  let cache := (originalMarginalFreshTypeCacheProgramAt
    P L scalar fallback operation cacheReset).comp
      tableFrame
  let retained : Program _
      (SplitLocalClassRetained P L scalar) In
      (splitLocalClassRetainedEncoding P L scalar) :=
    table.fanout (frame.fanout cache)
  exact (completedHigherPacketRecordProgram P L scalar
    fallback operation classReset).comp retained

/-- The packet record program computes the completed packet record from the source-built table and
    cache. -/
@[simp] theorem sourceBuiltCompletedPacketRecordProgram_at_run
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
    (source : SplitLocalPhysicalSource P L operation scalar) :
    let table :=
      (certifiedPhysicalRayTableSourceProgramAt P L
        hfinite fallback operation hmalTsev scalar
        scalarConstant exponent houtput rayReset).run source
    let cache :=
      (originalMarginalFreshTypeCacheProgramAt P L scalar
        fallback operation cacheReset).run
          (table, source.val.2)
    let retained : SplitLocalClassRetained P L scalar :=
      (table, (source.val.2, cache))
    (sourceBuiltCompletedPacketRecordProgramAt P L hfinite
      fallback operation hmalTsev scalar scalarConstant
      exponent houtput rayReset cacheReset classReset).run
        source =
      (completedHigherPacketRecordProgram P L scalar
        fallback operation classReset).run retained := by
  rfl

/-- The complete source-built packet record has an original-CSP
bit cap once the supplied ambient frame has a source-paid row-count
bound. The actual ray table and fresh cache are constructed inside
the program; their bounds are discharged by the checked controllers. -/
theorem sourceBuiltCompletedPacketRecordProgram_at_size_le_source
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (certificate : FiniteTypeStructuralCertificate P L)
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
          ((certifiedPhysicalRayTableSourceProgramAt P L
            hfinite fallback operation hmalTsev scalar
            scalarConstant exponent houtput rayReset).run
              source).val classId))
    (ambientRowsBound : ℕ)
    (hambientCount : source.val.2.2.length ≤
      ambientRowsBound) :
    (originalMarginalPacketRecordEncoding P L).size
      ((sourceBuiltCompletedPacketRecordProgramAt P L
        hfinite fallback operation hmalTsev scalar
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
    (certifiedPhysicalRayTableSourceProgramAt P L
      hfinite fallback operation hmalTsev scalar
      scalarConstant exponent houtput rayReset).run source
  let cache :=
    (originalMarginalFreshTypeCacheProgramAt P L scalar
      fallback operation cacheReset).run
        (table, source.val.2)
  let retained : SplitLocalClassRetained P L scalar :=
    (table, (source.val.2, cache))
  have hbase : table.val.val.1 = source.val.1 := by
    dsimp only [table]
    rw [certifiedPhysicalRayTableSourceProgram_at_run_val]
    exact certifiedPhysicalRayTableSourceProgram_base
      P L hfinite fallback operation hmalTsev scalar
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
    have h :=
      sourceBuiltOriginalMarginalPhysicalRecordProgram_at_valid
        P L certificate hfinite fallback operation
        hmalTsev scalar scalarConstant exponent houtput
        rayReset cacheReset source
    rw [sourceBuiltOriginalMarginalPhysicalRecordProgram_at_run]
      at h
    exact h
  have htable :
      (listBitEncoding
        (listBitEncoding P.bitEncoding)).size
          retained.1.val.val.2 ≤
      adaptiveRegistryBitBudget d
        (originalMarginalFieldSourceBitBudget P L
          ((checkedRawCSPBitEncoding L).size
            source.val.1.1)) := by
    exact certifiedPhysicalRayTableSourceProgram_at_tableSize
      P L hfinite fallback operation hmalTsev scalar
        scalarConstant exponent houtput rayReset source
  rw [sourceBuiltCompletedPacketRecordProgram_at_run]
  have hrecord := completedHigherPacketRecordProgram_size_le_source
    P L certificate scalar fallback operation hmalTsev
      classReset retained hpositive' hvalid hpreservesClass
      ambientRowsBound hambientCount
      (adaptiveRegistryBitBudget d
        (originalMarginalFieldSourceBitBudget P L
          ((checkedRawCSPBitEncoding L).size
            source.val.1.1))) htable
  simpa only [retained, table, cache, hbase]
    using hrecord

end SymPlGH.Problem.CaiChen
