module

public import SymPlGH.Problem.CaiChenPaper.CaiChenPaperBOSourceBuiltPacketRecord
public import SymPlGH.Problem.CaiChenPaper.CaiChenPaperBOSplitLocalCache
public import SymPlGH.Problem.CaiChenSource.CaiChenSourceBuiltPhysicalRecordValid

/-!
# Physical validity of source-built paper-BO packets

The printed packet contains a complete ray table, the supplied
support frame, and a fresh faithful cache. These are the same
physical resources consumed by the stack-indexed descent.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Statement
open SymPlGH.Complexity.Structured

/-- Under the paper's Block Orthogonality, the source-built packet record is physically valid. -/
theorem sourceBuiltCompletedPacketRecordProgram_at_valid_of_paperBO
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
    (source : SplitLocalPhysicalSource P L operation scalar) :
    IsValidOriginalMarginalPhysicalRecordAt P L operation
      scalar fallback
      ((sourceBuiltCompletedPacketRecordProgramAtOfPaperBO
        P L hBO fallback operation hmalTsev scalar
        scalarConstant exponent houtput rayReset cacheReset
        classReset).run source).1 := by
  let table :=
    (certifiedPhysicalRayTableSourceProgramAtOfPaperBO P L
      hBO fallback operation hmalTsev scalar
      scalarConstant exponent houtput rayReset).run source
  have hbase : table.val.val.1 = source.val.1 := by
    change ((certifiedPhysicalRayTableSourceProgramAtOfPaperBO
      P L hBO fallback operation hmalTsev scalar
      scalarConstant exponent houtput rayReset).run source).val.val.1 =
        source.val.1
    rw [certifiedPhysicalRayTableSourceProgram_at_run_val_of_paperBO]
    exact certifiedPhysicalRayTableSourceProgram_base_of_paperBO
      P L hBO fallback operation hmalTsev scalar
      scalarConstant exponent houtput rayReset source
  obtain ⟨hcount, hscalar, hpreserves, hlen,
    hrows, hframe⟩ := source.property
  have hsource : IsValidPhysicalRayTableSource P L operation
      scalar (table.val.val.1, source.val.2) := by
    rw [hbase]
    exact ⟨hcount, hscalar, hpreserves, hlen,
      hrows, hframe⟩
  have hcache := originalMarginalFreshTypeCacheProgram_at_valid_of_paperBO
    P L hBO scalar fallback operation hmalTsev cacheReset
      table hsource.2.2.1 source.val.2.1
      hsource.2.2.2.1 source.val.2.2
      hsource.2.2.2.2.1 hsource.2.2.2.2.2
  rw [sourceBuiltCompletedPacketRecordProgram_at_of_paperBO_run,
    completedHigherPacketRecordProgram_run]
  exact ⟨hsource, hcache.1, hcache.2.1, hcache.2.2⟩

end SymPlGH.Problem.CaiChen
