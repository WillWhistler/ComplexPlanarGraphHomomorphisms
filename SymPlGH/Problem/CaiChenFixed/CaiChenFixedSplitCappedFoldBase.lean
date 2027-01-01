module

public import SymPlGH.Problem.CaiChenFixed.CaiChenFixedSplitCertifiedStateCap
public import SymPlGH.Problem.CaiChenAdaptive.CaiChenAdaptivePhysicalCertifiedFold

/-!
The base case of exactness for the source-capped fold program of the public adaptive physical
scheduler: exactness follows from a certified fold state.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Core
open SymPlGH.Statement
open SymPlGH.Complexity.Structured
open SymPlGH.Complexity.TM2ThreadedListFold

/-- From a certified state, the capped adaptive fold is exact for a fixed split. -/
theorem publicAdaptivePhysicalSourceCappedFoldProgram_exact_of_certified_at
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (hfinite : L.FiniteFrameAt (d * d))
    (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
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
    (markers : List Unit)
    (hlen : markers.length =
      originalMarginalPrefixArity P L base)
    (rows : List (List (Fin d)))
    (hstep : ∀ state :
      PublicAdaptivePhysicalFullState P L,
      IsCertifiedAdaptivePhysicalFoldState
        P L base hcount markers rows default
          operation state →
      IsCertifiedAdaptivePhysicalFoldState
        P L base hcount markers rows default
          operation
        ((publicAdaptivePhysicalStepProgram
          P L default operation scalar).run state)) :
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
  let source := (base, (markers, rows))
  let cap :=
    (publicAdaptivePhysicalFullSourceCapProgram
      P L scalarConstant exponent).run source
  have hprefix : ∀ consumed remaining,
      (adaptivePhysicalSearchMarkersProgram
        (prodBitEncoding
          (checkedRawCSPBitEncoding L)
          natBitEncoding) d).run source =
        consumed ++ remaining →
      (publicAdaptivePhysicalFullStateEncoding
        P L).size
        (stateAfter
          (publicAdaptivePhysicalStepClientProgram
            P L default operation scalar).run
          ((publicAdaptivePhysicalInitialStateProgram
            P L).run source) consumed) ≤ cap := by
    intro consumed remaining _
    have hcertified :=
      publicAdaptivePhysicalStepClientProgram_certified_prefix
        P L default operation scalar base hcount
        markers hlen rows hstep consumed
    exact hcertified.size_le_sourceCap_at
      P L hfinite scalar scalarConstant
      exponent houtput base hcount hscalar markers hlen
      rows default operation _
  dsimp only
  rw [publicAdaptivePhysicalSourceCappedFoldProgram_run]
  exact publicAdaptivePhysicalPreparedFoldProgram_exact_of_prefixBound
    P L default operation scalar reset cap source hprefix

end SymPlGH.Problem.CaiChen
