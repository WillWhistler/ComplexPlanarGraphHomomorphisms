module

public import SymPlGH.Problem.CaiChenSplit.CaiChenSplitLocalRayLabelOracle
public import SymPlGH.Problem.CaiChenSource.CaiChenSourceBuiltHigherPacketsSemantic

/-!
# Split-certified output of physical ray discovery

The adaptive ray-table program assumes scalar
exactness only at its input split. Its output retains that split, so
the proof can be attached to the printed table without adding bits
or changing the standard-TM2 machine.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Statement
open SymPlGH.Complexity.Structured

/-- Print a complete physical table carrying a proof-erased
certificate of scalar exactness at its own split. The fixed
presentation and scalar output-bit cap remain explicit. -/
noncomputable def certifiedPhysicalRayTableSourceProgramAt
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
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
    (reset : PublicAdaptivePhysicalFullState P L) :
    Program
      {source : (CheckedRawCSP L × ℕ) ×
          (List Unit × List (List (Fin d))) //
        IsValidPhysicalRayTableSource P L
          operation scalar source}
      (ExactOriginalRaySource P L scalar)
      (BitEncoding.restrict
        (prodBitEncoding
          (prodBitEncoding
            (checkedRawCSPBitEncoding L) natBitEncoding)
          (physicalTypeSearchSourceEncoding d))
        (IsValidPhysicalRayTableSource P L
          operation scalar))
      (exactOriginalRaySourceEncoding P L scalar) := by
  let raw := certifiedPhysicalRayTableSourceProgram
    P L hfinite default operation hmalTsev scalar
    scalarConstant exponent houtput reset
  apply raw.certifyOutput
  intro source
  obtain ⟨hcount, hscalar, _, _, _, _⟩ :=
    source.property
  have hbase := certifiedPhysicalRayTableSourceProgram_base
    P L hfinite default operation hmalTsev scalar
    scalarConstant exponent houtput reset source
  change ((originalMarginalPrefixArity P L
      (raw.run source).val.1 + 1) +
        (raw.run source).val.1.2 =
          (raw.run source).val.1.1.val.variableCount) ∧
    IsExactOriginalMarginalScalarAt P L scalar
      (raw.run source).val.1
  rw [hbase]
  exact ⟨hcount, hscalar⟩

/-- The ray table source program returns the certified ray table at a marginal split. -/
@[simp] theorem certifiedPhysicalRayTableSourceProgram_at_run_val
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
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
    (reset : PublicAdaptivePhysicalFullState P L)
    (source : {source : (CheckedRawCSP L × ℕ) ×
        (List Unit × List (List (Fin d))) //
      IsValidPhysicalRayTableSource P L operation scalar
        source}) :
    ((certifiedPhysicalRayTableSourceProgramAt P L
      hfinite default operation hmalTsev scalar
      scalarConstant exponent houtput reset).run
        source).val =
      (certifiedPhysicalRayTableSourceProgram P L
        hfinite default operation hmalTsev scalar
        scalarConstant exponent houtput reset).run
          source := by
  rfl

end SymPlGH.Problem.CaiChen
