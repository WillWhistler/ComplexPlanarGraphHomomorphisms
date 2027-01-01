module

public import SymPlGH.Problem.CaiChenPaper.CaiChenPaperBOFixedSplitRootExact
public import SymPlGH.Problem.CaiChenPaper.CaiChenPaperBOFixedSplitCertifiedCompletion
public import SymPlGH.Problem.CaiChenFixed.CaiChenFixedSplitRootFold

/-!
Under the paper's purified BO hypothesis the physical step client keeps exact root prefixes and
returns the exact root row.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Core
open SymPlGH.Statement
open SymPlGH.Complexity.Structured
open SymPlGH.Complexity.TM2ThreadedListFold

/-- Under block orthogonality every prefix of the fold has exact root output. -/
theorem publicAdaptivePhysicalStepClientProgram_rootExact_prefix_at_of_paperBO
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
      (fun tuple => List.ofFn tuple ∈ rows))
    (consumed : List Unit) :
    IsExactAdaptivePhysicalRootOutput P L base hcount
      (stateAfter
        (publicAdaptivePhysicalStepClientProgram
          P L default operation scalar).run
        ((publicAdaptivePhysicalInitialStateProgram
          P L).run (base, (markers, rows)))
        consumed) := by
  induction consumed using List.reverseRecOn with
  | nil =>
      simpa only [stateAfter_nil] using
        publicAdaptivePhysicalInitialStateProgram_rootExact
          P L base hcount markers rows hframe
  | append_singleton consumed marker ih =>
      rw [stateAfter_append_singleton,
        publicAdaptivePhysicalStepClientProgram_run]
      let current :=
        stateAfter
          (publicAdaptivePhysicalStepClientProgram
            P L default operation scalar).run
          ((publicAdaptivePhysicalInitialStateProgram
            P L).run (base, (markers, rows)))
          consumed
      have hcertified :
          IsCertifiedAdaptivePhysicalFoldState
            P L base hcount markers rows default
              operation current :=
        publicAdaptivePhysicalStepClientProgram_certified_prefix
          P L default operation scalar base hcount
          markers hlen rows
          (fun state hstate =>
            publicAdaptivePhysicalStepProgram_certified_at_of_paperBO
              P L hBO default operation hmalTsev
              scalar base hcount hscalar hpreserves
              markers hlen rows hrows hframe state hstate)
          consumed
      exact publicAdaptivePhysicalStepProgram_preserves_rootExact_at_of_paperBO
        P L hBO default operation hmalTsev scalar
        base hcount hscalar hpreserves markers hlen
        rows hrows hframe current hcertified ih

/-- Under block orthogonality, the adaptive steps are exact at the root. -/
theorem publicAdaptivePhysicalStepClientProgram_exact_root_at_of_paperBO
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
    let final := foldWords
      (publicAdaptivePhysicalStepClientProgram
        P L default operation scalar).run
      ((publicAdaptivePhysicalInitialStateProgram
        P L).run source,
        (adaptivePhysicalSearchMarkersProgram
          (prodBitEncoding
            (checkedRawCSPBitEncoding L)
            natBitEncoding) d).run source)
    ∃ registry : ActualMarginalRayRegistry P
        (originalSplitMarginal P L base hcount),
      final.2.1 = registry.rows.map List.ofFn ∧
      IsExactAdaptiveTypeRow P
        (originalSplitMarginal P L base hcount)
        registry [] final.2.2.2 := by
  let source := (base, (markers, rows))
  let initial :=
    (publicAdaptivePhysicalInitialStateProgram
      P L).run source
  let actions :=
    (adaptivePhysicalSearchMarkersProgram
      (prodBitEncoding
        (checkedRawCSPBitEncoding L)
        natBitEncoding) d).run source
  let final := foldWords
    (publicAdaptivePhysicalStepClientProgram
      P L default operation scalar).run
      (initial, actions)
  have hroot : IsExactAdaptivePhysicalRootOutput
      P L base hcount final := by
    simpa only [final, initial, actions,
      foldWords_eq_stateAfter] using
      (publicAdaptivePhysicalStepClientProgram_rootExact_prefix_at_of_paperBO
        P L hBO default operation hmalTsev
        scalar base hcount hscalar hpreserves
        markers hlen rows hrows hframe actions)
  have hdone : final.2.2.1.1 = [] :=
    publicAdaptivePhysicalStepClientProgram_certified_complete_at_of_paperBO
      P L hBO default operation hmalTsev
      scalar base hcount hscalar hpreserves
      markers hlen rows hrows hframe
  exact hroot hdone

end SymPlGH.Problem.CaiChen
