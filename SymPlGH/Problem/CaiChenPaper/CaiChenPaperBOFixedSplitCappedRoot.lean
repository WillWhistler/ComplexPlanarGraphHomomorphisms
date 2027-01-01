module

public import SymPlGH.Problem.CaiChenPaper.CaiChenPaperBOFixedSplitCappedFold
public import SymPlGH.Problem.CaiChenPaper.CaiChenPaperBOFixedSplitRootFold
public import SymPlGH.Problem.CaiChenFixed.CaiChenFixedSplitCappedRoot

/-!
The source-capped fold program returns the exact root row under the paper's purified BO hypothesis,
in general and at suffix zero.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Core
open SymPlGH.Statement
open SymPlGH.Complexity.Structured
open SymPlGH.Complexity.TM2ThreadedListFold

/-- Under block orthogonality, the capped fold is exact at the root. -/
theorem publicAdaptivePhysicalSourceCappedFoldProgram_exact_root_at_of_paperBO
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
    (hscalar : IsExactOriginalMarginalScalarAt P L scalar base)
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
    let output :=
      (publicAdaptivePhysicalSourceCappedFoldProgram
        P L default operation scalar scalarConstant
          exponent reset).run
            (base, (markers, rows))
    ∃ registry : ActualMarginalRayRegistry P
        (originalSplitMarginal P L base hcount),
      output.2.2.1 = registry.rows.map List.ofFn ∧
      IsExactAdaptiveTypeRow P
        (originalSplitMarginal P L base hcount)
        registry [] output.2.2.2.2 := by
  rw [publicAdaptivePhysicalSourceCappedFoldProgram_exact_at_of_paperBO
    P L hBO default operation hmalTsev scalar
    scalarConstant exponent houtput reset
    base hcount hscalar hpreserves markers hlen rows hrows
    hframe]
  exact publicAdaptivePhysicalStepClientProgram_exact_root_at_of_paperBO
    P L hBO default operation hmalTsev scalar
    base hcount hscalar hpreserves markers hlen
    rows hrows hframe

end SymPlGH.Problem.CaiChen
