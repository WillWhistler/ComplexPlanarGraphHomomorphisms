module

public import SymPlGH.Problem.CaiChenSource.CaiChenSourceBuiltPacketRecord
public import SymPlGH.Problem.CaiChen.CaiChenValidPacketRecord
public import SymPlGH.Problem.CaiChen.CaiChenHigherClassPacketFromSweep

/-!
# Exact packet rows from a source-built complete record

The finite-type ray table, fresh cache and tagged class sweep print
the packet equations of the original marginal at the represented
split. The scalar program is exact at that split by the physical
source certificate.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Core
open SymPlGH.Statement
open SymPlGH.Complexity.Structured

/-- The source-built completed packet record has exact rows. -/
theorem sourceBuiltCompletedPacketRecordProgram_at_hasExactRows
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
    (hpositive : 0 <
      originalMarginalPrefixArity P L source.val.1)
    (hpreservesClass : ∀ classId : Fin d,
      PreservesRelation operation
        (OriginalMarginalRayClassFiber P L scalar fallback
          ((certifiedPhysicalRayTableSourceProgramAt P L
            hfinite fallback operation hmalTsev scalar
            scalarConstant exponent houtput rayReset).run
              source).val classId))
    (input : CheckedRawCSP L) (index : ℕ)
    (hbase : source.val.1 = (input, index)) :
    HasExactOriginalMarginalPacketRecordAt P L fallback
      operation input index
        ((sourceBuiltCompletedPacketRecordProgramAt P L
          hfinite fallback operation hmalTsev scalar
            scalarConstant exponent houtput rayReset
              cacheReset classReset).run source) := by
  let table :=
    (certifiedPhysicalRayTableSourceProgramAt P L hfinite
      fallback operation hmalTsev scalar scalarConstant
      exponent houtput rayReset).run source
  let cache :=
    (originalMarginalFreshTypeCacheProgramAt P L scalar
      fallback operation cacheReset).run
        (table, source.val.2)
  have htableBase : table.val.val.1 = source.val.1 := by
    dsimp only [table]
    rw [certifiedPhysicalRayTableSourceProgram_at_run_val]
    exact certifiedPhysicalRayTableSourceProgram_base
      P L hfinite fallback operation hmalTsev scalar
        scalarConstant exponent houtput rayReset source
  have hvalid :=
    sourceBuiltOriginalMarginalPhysicalRecordProgram_at_valid
      P L certificate hfinite fallback operation hmalTsev
      scalar scalarConstant exponent houtput rayReset
        cacheReset source
  rw [sourceBuiltOriginalMarginalPhysicalRecordProgram_at_run]
    at hvalid
  change IsValidOriginalMarginalPhysicalRecordAt P L
    operation scalar fallback
      (table, (source.val.2, cache)) at hvalid
  obtain ⟨hsource, hcache, hclosed, hroot⟩ := hvalid
  obtain ⟨_, _, hpreservesSupport, hlen, hrows,
    hframe⟩ := hsource
  have hpositive' : 0 <
      originalMarginalPrefixArity P L table.val.val.1 := by
    rw [htableBase]
    exact hpositive
  have hfamily :=
    originalMarginalHigherClassSweepProgram_at_isPhysicalFamily
      P L certificate scalar fallback operation hmalTsev
        classReset table hpositive' hpreservesSupport
        source.val.2.1 hlen source.val.2.2 hrows hframe
        cache hcache hclosed hroot hpreservesClass
  rw [sourceBuiltCompletedPacketRecordProgram_at_run]
  exact completedHigherPacketRecordProgram_hasExactRows
    P L scalar fallback operation hmalTsev classReset
      table source.val.2.1 source.val.2.2 cache input index
      (htableBase.trans hbase) hfamily

end SymPlGH.Problem.CaiChen
