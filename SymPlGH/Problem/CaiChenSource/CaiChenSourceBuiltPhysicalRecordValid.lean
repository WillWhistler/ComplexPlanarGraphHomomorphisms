module

public import SymPlGH.Problem.CaiChenSource.CaiChenSourceBuiltPhysicalRecord

/-!
# Validity of a source-built physical marginal record

The record type is independent of the scalar program. Its semantic
validity predicate names the scalar client at this one split and
retains the support-frame and fresh-cache obligations.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Core
open SymPlGH.Statement
open SymPlGH.Complexity.Structured

/-- One raw record is valid for a specified scalar client at its
own split. The table completeness proof is part of the record's
proof-erased source; the frame and cache facts live here. -/
def IsValidOriginalMarginalPhysicalRecordAt
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (scalar : Program
      (OriginalMarginalRowContext P L × Fin d) P.K
      (prodBitEncoding
        (originalMarginalRowContextEncoding P L)
        (finBitEncoding d)) P.bitEncoding)
    (default : Fin d)
    (record : OriginalMarginalPhysicalRecord P L) : Prop :=
  let table := record.1
  let base := table.val.1
  let markers := record.2.1.1
  let rows := record.2.1.2
  let cache := record.2.2
  let support := OriginalMarginalRowSupported P L base
  let label := suppliedRayClassLabel P
    (prodBitEncoding (checkedRawCSPBitEncoding L)
      natBitEncoding)
    (originalMarginalCoordinateRowProgram P L scalar)
    default table
  IsValidPhysicalRayTableSource P L operation scalar
    (base, (markers, rows)) ∧
  IsFaithfulPhysicalTypeCache support label cache ∧
  IsSuccessorClosedTypeList support label
    (physicalKnownTypes cache) ∧
  physicalKnownTypes cache
    ⟨0, Nat.zero_lt_succ
      (originalMarginalPrefixArity P L base)⟩ =
    levelTypes support label 0

/-- The two controllers print a valid physical record under the
finite-type certificate and the input's split-local support frame. -/
theorem sourceBuiltOriginalMarginalPhysicalRecordProgram_at_valid
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (certificate : FiniteTypeStructuralCertificate P L)
    (hfinite : L.FiniteFrameAt (d * d))
    (default : Fin d)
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
    (source : SplitLocalPhysicalSource P L operation scalar) :
    IsValidOriginalMarginalPhysicalRecordAt
      P L operation scalar default
      ((sourceBuiltOriginalMarginalPhysicalRecordProgramAt
        P L hfinite default operation hmalTsev scalar
          scalarConstant exponent houtput rayReset
          cacheReset).run source) := by
  let table :=
    (certifiedPhysicalRayTableSourceProgramAt P L hfinite
      default operation hmalTsev scalar scalarConstant
      exponent houtput rayReset).run source
  have hbase : table.val.val.1 = source.val.1 := by
    change ((certifiedPhysicalRayTableSourceProgramAt P L
      hfinite default operation hmalTsev scalar scalarConstant
      exponent houtput rayReset).run source).val.val.1 =
        source.val.1
    rw [certifiedPhysicalRayTableSourceProgram_at_run_val]
    exact certifiedPhysicalRayTableSourceProgram_base
      P L hfinite default operation hmalTsev scalar
        scalarConstant exponent houtput rayReset source
  obtain ⟨hcount, hscalar, hpreserves, hlen,
    hrows, hframe⟩ := source.property
  have hsource : IsValidPhysicalRayTableSource P L operation
      scalar (table.val.val.1, source.val.2) := by
    rw [hbase]
    exact ⟨hcount, hscalar, hpreserves, hlen,
      hrows, hframe⟩
  have hcache := originalMarginalFreshTypeCacheProgram_at_valid
    P L certificate scalar default operation hmalTsev
      cacheReset table hsource.2.2.1
      source.val.2.1 hsource.2.2.2.1
      source.val.2.2 hsource.2.2.2.2.1
      hsource.2.2.2.2.2
  rw [sourceBuiltOriginalMarginalPhysicalRecordProgram_at_run]
  exact ⟨hsource, hcache.1, hcache.2.1, hcache.2.2⟩

end SymPlGH.Problem.CaiChen
