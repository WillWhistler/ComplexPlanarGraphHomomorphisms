module

public import SymPlGH.Problem.CaiChen.CaiChenOriginalRayTableSourceBitCap
public import SymPlGH.Problem.CaiChenPaper.CaiChenPaperBORegistryCapacity
public import SymPlGH.Problem.CaiChenPaper.CaiChenPaperBOFixedSplitRayTableSource
public import SymPlGH.Problem.CaiChenPaper.CaiChenPaperBOFixedSplitCappedRoot

/-!
# Original-source word bound for paper-BO ray tables

A printed registry contains actual marginal rows. Their coordinate
heights are bounded by the checked CSP input, and paper BO bounds
the number of distinct rays by the domain size.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Statement
open SymPlGH.Complexity.Structured

/-- Under block orthogonality, the certified ray table has encoded size at most the adaptive
    registry bit budget of the source size. -/
theorem certifiedPhysicalRayTableSourceProgram_at_tableSize_of_paperBO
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
    (source : SplitLocalPhysicalSource P L operation scalar) :
    (listBitEncoding
      (listBitEncoding P.bitEncoding)).size
        ((certifiedPhysicalRayTableSourceProgramAtOfPaperBO P L
          hBO default operation hmalTsev scalar
          scalarConstant exponent houtput reset).run
            source).val.val.2 ≤
      adaptiveRegistryBitBudget d
        (originalMarginalFieldSourceBitBudget P L
          ((checkedRawCSPBitEncoding L).size
            source.val.1.1)) := by
  obtain ⟨hcount, hscalar, hpreserves, hlen,
    hrows, hframe⟩ := source.property
  obtain ⟨registry, hprinted, _⟩ :=
    publicAdaptivePhysicalSourceCappedFoldProgram_exact_root_at_of_paperBO
      P L hBO default operation hmalTsev scalar
      scalarConstant exponent houtput reset
      source.val.1 hcount hscalar hpreserves
      source.val.2.1 hlen source.val.2.2 hrows hframe
  have hlength : registry.rows.length ≤ d :=
    registry.length_le_domain_of_paperBO P L hBO
      (originalSplitMarginal P L source.val.1 hcount)
      (originalSplitMarginal_realizable P L
        source.val.1 hcount)
  have htable :
      ((certifiedPhysicalRayTableSourceProgramAtOfPaperBO P L
        hBO default operation hmalTsev scalar
        scalarConstant exponent houtput reset).run
          source).val.val.2 =
        registry.rows.map List.ofFn := by
    rw [certifiedPhysicalRayTableSourceProgram_at_run_val_of_paperBO,
      certifiedPhysicalRayTableSourceProgram_run_val_of_paperBO,
      publicAdaptivePhysicalRayTableProgram_run]
    exact hprinted
  rw [htable]
  exact actualOriginalMarginalRayTable_size_le_source
    P L source.val.1 hcount registry hlength


end SymPlGH.Problem.CaiChen
