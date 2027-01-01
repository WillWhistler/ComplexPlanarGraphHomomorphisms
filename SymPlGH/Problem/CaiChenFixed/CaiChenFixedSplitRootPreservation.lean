module

public import SymPlGH.Problem.CaiChenFixed.CaiChenFixedSplitRootTerminal
public import SymPlGH.Problem.CaiChenFixed.CaiChenFixedSplitRootNonterminal
public import SymPlGH.Problem.CaiChenFixed.CaiChenFixedSplitCertifiedAction
public import SymPlGH.Problem.CaiChenAdaptive.CaiChenAdaptivePhysicalCertifiedRootOutput
/-!
Every step of the public adaptive physical scheduler preserves exactness of the root row.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Core
open SymPlGH.Statement
open SymPlGH.Complexity.Structured

/-- An adaptive step keeps the root exact for a fixed split. -/
theorem publicAdaptivePhysicalStepProgram_preserves_rootExact_at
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
    (state : PublicAdaptivePhysicalFullState P L)
    (hstate : IsCertifiedAdaptivePhysicalFoldState
      P L base hcount markers rows default operation
        state)
    (hroot : IsExactAdaptivePhysicalRootOutput
      P L base hcount state) :
    IsExactAdaptivePhysicalRootOutput P L base hcount
      ((publicAdaptivePhysicalStepProgram
        P L default operation scalar).run state) := by
  rcases state with
    ⟨source, ⟨printed,
      ⟨⟨stack, cache⟩, lastRow⟩⟩⟩
  have hsource : source =
      (base, (markers, rows)) := hstate.1
  subst source
  intro hempty
  cases stack with
  | nil =>
      rw [publicAdaptivePhysicalStepProgram_run_empty]
        at hempty ⊢
      exact hroot rfl
  | cons frame rest =>
      cases rest with
      | nil =>
          cases hflag : frame.1 with
          | true =>
              exact
                (publicAdaptivePhysicalStepProgram_entered_singleton_rootExact
                  P L default operation hmalTsev scalar
                  base hcount hpreserves markers hlen
                  rows hrows hframe printed frame cache
                  lastRow hstate hflag hempty) hempty
          | false =>
              by_cases hterminal :
                  frame.2.1.length = markers.length
              · exact
                  (publicAdaptivePhysicalStepProgram_terminal_singleton_rootExact_at
                    P L hfinite default operation hmalTsev
                    scalar base hcount hscalar hpreserves
                    markers hlen rows hrows hframe printed
                    frame cache lastRow hstate hflag
                    hterminal) hempty
              · exact
                  (publicAdaptivePhysicalStepProgram_nonterminal_singleton_rootExact_at
                    P L hfinite default operation hmalTsev
                    scalar base hcount hscalar hpreserves
                    markers hlen rows hrows hframe printed
                    frame cache lastRow hstate hflag
                    hterminal hempty) hempty
      | cons parent tail =>
          obtain ⟨calls, misses, haction⟩ :=
            publicAdaptivePhysicalStepProgram_certified_action_at
              P L hfinite default operation hmalTsev
              scalar base hcount hscalar hpreserves
              markers hlen rows hrows hframe
              ((base, (markers, rows)),
                (printed,
                  ((frame :: parent :: tail, cache),
                    lastRow))) hstate (by simp)
          exact False.elim
            ((haction.parent_remains frame parent tail
              cache lastRow _ calls misses) hempty)

end SymPlGH.Problem.CaiChen
