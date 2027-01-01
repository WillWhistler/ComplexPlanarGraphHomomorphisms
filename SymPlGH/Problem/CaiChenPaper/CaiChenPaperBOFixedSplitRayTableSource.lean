module

public import SymPlGH.Problem.CaiChenPaper.CaiChenPaperBOFixedSplitCappedRoot
public import SymPlGH.Problem.CaiChenPaper.CaiChenPaperBORegistryCapacity
public import SymPlGH.Problem.CaiChenSplit.CaiChenSplitLocalRayTableSource
public import SymPlGH.Problem.CaiChenSource.CaiChenSourceBuiltHigherPacketsSemantic

/-!
# Costed split-local ray-table source under paper BO

The physical controller prints a complete ray table from one valid
frame and a scalar client exact at that split. Output certificates
are erased from the encoded program.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Core
open SymPlGH.Statement
open SymPlGH.Complexity.Structured

/-- Under block orthogonality the physical ray table is complete. -/
theorem publicAdaptivePhysicalRayTableProgram_complete_at_of_paperBO
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (hBO : HasPaperPurifiedBO P L)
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
    (base : CheckedRawCSP L × ℕ)
    (hcount :
      (originalMarginalPrefixArity P L base + 1) +
        base.2 = base.1.val.variableCount)
    (hscalar : IsExactOriginalMarginalScalarAt
      P L scalar base)
    (hpreserves : PreservesRelation operation
      (OriginalMarginalRowSupported P L base))
    (markers : List Unit)
    (hlen : markers.length =
      originalMarginalPrefixArity P L base)
    (rows : List (List (Fin d)))
    (hrows : ∀ row ∈ rows,
      row.length = originalMarginalPrefixArity P L base)
    (hframe : MalTsevFrame
      (OriginalMarginalRowSupported P L base)
      (fun tuple => List.ofFn tuple ∈ rows)) :
    IsCompleteRayClassTable P
      (originalMarginalPrefixArity P L)
      (OriginalMarginalRowSupported P L)
      (originalMarginalRowValue P L)
      ((publicAdaptivePhysicalRayTableProgram P L default
        operation scalar scalarConstant exponent reset).run
          (base, (markers, rows))) := by
  rw [publicAdaptivePhysicalRayTableProgram_run]
  obtain ⟨registry, hprinted, hroot⟩ :=
    publicAdaptivePhysicalSourceCappedFoldProgram_exact_root_at_of_paperBO
      P L hBO default operation hmalTsev scalar
      scalarConstant exponent houtput reset
      base hcount hscalar hpreserves markers hlen rows
      hrows hframe
  rw [hprinted]
  exact originalMarginalRegistry_completeTable_of_exactRoot_paperBO
    P L hBO base hcount registry _ hroot

/-- The split-local ray-table source program under the paper's purified BO hypothesis. -/
noncomputable def certifiedPhysicalRayTableSourceProgramOfPaperBO
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (hBO : HasPaperPurifiedBO P L)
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
          IsValidPhysicalRayTableSource
            P L operation scalar source}
      (OriginalRaySource P L)
      (BitEncoding.restrict
        (prodBitEncoding
          (prodBitEncoding
            (checkedRawCSPBitEncoding L) natBitEncoding)
          (physicalTypeSearchSourceEncoding d))
        (IsValidPhysicalRayTableSource
          P L operation scalar))
      (originalRaySourceEncoding P L) := by
  let raw := publicAdaptivePhysicalRayTableProgram
    P L default operation scalar scalarConstant exponent reset
  let restricted := raw.restrictInput
    (predicate := IsValidPhysicalRayTableSource
      P L operation scalar)
  apply restricted.certifyOutput
  intro source
  obtain ⟨hcount, hscalar, hpreserves,
    hlen, hrows, hframe⟩ := source.property
  exact publicAdaptivePhysicalRayTableProgram_complete_at_of_paperBO
    P L hBO default operation hmalTsev scalar
    scalarConstant exponent houtput reset
    source.val.1 hcount hscalar hpreserves
    source.val.2.1 hlen source.val.2.2 hrows hframe

/-- Under block orthogonality, the certified ray table source program computes the public adaptive
    physical ray table of the source. -/
theorem certifiedPhysicalRayTableSourceProgram_run_val_of_paperBO
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (hBO : HasPaperPurifiedBO P L)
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
    ((certifiedPhysicalRayTableSourceProgramOfPaperBO P L hBO
      default operation hmalTsev scalar scalarConstant
      exponent houtput reset).run source).val =
      (publicAdaptivePhysicalRayTableProgram P L default
        operation scalar scalarConstant exponent reset).run
          source.val := by
  rfl

/-- Under the paper's Block Orthogonality, the certified ray-table source program keeps the base
    split and frame of its source. -/
theorem certifiedPhysicalRayTableSourceProgram_base_of_paperBO
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (hBO : HasPaperPurifiedBO P L)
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
    ((certifiedPhysicalRayTableSourceProgramOfPaperBO P L
      hBO default operation hmalTsev scalar
      scalarConstant exponent houtput reset).run
        source).val.1 = source.val.1 := by
  rw [certifiedPhysicalRayTableSourceProgram_run_val_of_paperBO]
  rw [publicAdaptivePhysicalRayTableProgram_run]

/-- The split-local ray-table source program at a fixed split under the paper's purified BO
    hypothesis. -/
noncomputable def certifiedPhysicalRayTableSourceProgramAtOfPaperBO
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (hBO : HasPaperPurifiedBO P L)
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
  let raw := certifiedPhysicalRayTableSourceProgramOfPaperBO
    P L hBO default operation hmalTsev scalar
    scalarConstant exponent houtput reset
  apply raw.certifyOutput
  intro source
  obtain ⟨hcount, hscalar, _, _, _, _⟩ :=
    source.property
  have hbase := certifiedPhysicalRayTableSourceProgram_base_of_paperBO
    P L hBO default operation hmalTsev scalar
    scalarConstant exponent houtput reset source
  change ((originalMarginalPrefixArity P L
      (raw.run source).val.1 + 1) +
        (raw.run source).val.1.2 =
          (raw.run source).val.1.1.val.variableCount) ∧
    IsExactOriginalMarginalScalarAt P L scalar
      (raw.run source).val.1
  rw [hbase]
  exact ⟨hcount, hscalar⟩

/-- Under the paper's Block Orthogonality, the ray-table source program returns the certified ray
    table at each split. -/
theorem certifiedPhysicalRayTableSourceProgram_at_run_val_of_paperBO
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (hBO : HasPaperPurifiedBO P L)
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
    ((certifiedPhysicalRayTableSourceProgramAtOfPaperBO P L
      hBO default operation hmalTsev scalar
      scalarConstant exponent houtput reset).run
        source).val =
      (certifiedPhysicalRayTableSourceProgramOfPaperBO P L
        hBO default operation hmalTsev scalar
        scalarConstant exponent houtput reset).run
          source := by
  rfl

end SymPlGH.Problem.CaiChen
