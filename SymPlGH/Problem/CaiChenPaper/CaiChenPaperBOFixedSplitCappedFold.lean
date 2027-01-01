module

public import SymPlGH.Problem.CaiChenPaper.CaiChenPaperBOFixedSplitCappedFoldBase
public import SymPlGH.Problem.CaiChenPaper.CaiChenPaperBOFixedSplitCertifiedController
public import SymPlGH.Problem.CaiChenFixed.CaiChenFixedSplitCappedFold

/-!
Exactness of the source-capped fold program of the fixed-split scheduler under the paper's purified
BO hypothesis.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Core
open SymPlGH.Statement
open SymPlGH.Complexity.Structured
open SymPlGH.Complexity.TM2ThreadedListFold

/-- Under block orthogonality, the capped adaptive fold is exact for a fixed split. -/
theorem publicAdaptivePhysicalSourceCappedFoldProgram_exact_at_of_paperBO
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
    let source := (base, (markers, rows))
    (publicAdaptivePhysicalSourceCappedFoldProgram
      P L default operation scalar scalarConstant
        exponent reset).run source =
      ((publicAdaptivePhysicalFullSourceCapProgram
        P L scalarConstant exponent).run source,
        foldWords
          (publicAdaptivePhysicalStepClientProgram
            P L default operation scalar).run
          ((publicAdaptivePhysicalInitialStateProgram
            P L).run source,
            (adaptivePhysicalSearchMarkersProgram
              (prodBitEncoding
                (checkedRawCSPBitEncoding L)
                natBitEncoding) d).run source)) := by
  exact publicAdaptivePhysicalSourceCappedFoldProgram_exact_of_certified_at_of_paperBO
    P L hBO default operation scalar
      scalarConstant exponent houtput reset base hcount
      hscalar markers hlen rows
      (fun state hstate =>
        publicAdaptivePhysicalStepProgram_certified_at_of_paperBO
          P L hBO default operation hmalTsev
          scalar base hcount hscalar hpreserves
          markers hlen rows hrows hframe state hstate)

end SymPlGH.Problem.CaiChen
