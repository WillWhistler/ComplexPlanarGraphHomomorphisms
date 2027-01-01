module

public import SymPlGH.Problem.CaiChenFixed.CaiChenFixedSplitRootPreservation
public import SymPlGH.Problem.CaiChenFixed.CaiChenFixedSplitCertifiedCompletion
public import SymPlGH.Problem.CaiChenAdaptive.CaiChenAdaptivePhysicalCertifiedRootOutput
/-!
The completed source-paid physical scheduler of the fixed-split argument returns the exact root
row, through exact root prefixes; at suffix zero the assignment-weight scalar supplies it.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Core
open SymPlGH.Statement
open SymPlGH.Complexity.Structured
open SymPlGH.Complexity.TM2ThreadedListFold

/-- Every prefix of the fixed-split fold has exact root output. -/
theorem publicAdaptivePhysicalStepClientProgram_rootExact_prefix_at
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
            publicAdaptivePhysicalStepProgram_certified_at
              P L hfinite default operation hmalTsev
              scalar base hcount hscalar hpreserves
              markers hlen rows hrows hframe state hstate)
          consumed
      exact publicAdaptivePhysicalStepProgram_preserves_rootExact_at
        P L hfinite default operation hmalTsev scalar
        base hcount hscalar hpreserves markers hlen
        rows hrows hframe current hcertified ih

/-- The completed source-paid physical scheduler returns a real
registry whose last row is the full weighted root type. -/
theorem publicAdaptivePhysicalStepClientProgram_exact_root_at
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
      (publicAdaptivePhysicalStepClientProgram_rootExact_prefix_at
        P L hfinite default operation hmalTsev
        scalar base hcount hscalar hpreserves
        markers hlen rows hrows hframe actions)
  have hdone : final.2.2.1.1 = [] :=
    publicAdaptivePhysicalStepClientProgram_certified_complete_at
      P L hfinite default operation hmalTsev
      scalar base hcount hscalar hpreserves
      markers hlen rows hrows hframe
  exact hroot hdone

end SymPlGH.Problem.CaiChen
