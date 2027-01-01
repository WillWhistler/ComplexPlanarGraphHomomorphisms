module

public import SymPlGH.Problem.CaiChenPaper.CaiChenPaperBOFixedSplitSourceCap
public import SymPlGH.Problem.CaiChenPaper.CaiChenPaperBOFixedSplitCertifiedAction
public import SymPlGH.Problem.CaiChenAdaptive.CaiChenAdaptivePhysicalCertifiedTerminalAction
public import SymPlGH.Problem.CaiChenAdaptive.CaiChenAdaptivePhysicalFold
public import SymPlGH.Problem.CaiChenAdaptive.CaiChenAdaptivePhysicalActionTrace
public import SymPlGH.Problem.CaiChenFixed.CaiChenFixedSplitCertifiedAction
/-!
Size bounds under the paper's purified BO hypothesis: certified fold states are bounded by the
source cap, and the step client's root rows satisfy the certified bounds.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Core
open SymPlGH.Statement
open SymPlGH.Complexity.Structured
open SymPlGH.Complexity.TM2ThreadedListFold

/-- Under block orthogonality, a certified fold state is bounded by the source cap. -/
theorem IsCertifiedAdaptivePhysicalFoldState.size_le_sourceCap_at_of_paperBO
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (hBO : HasPaperPurifiedBO P L)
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
    (base : CheckedRawCSP L × ℕ)
    (hcount :
      (originalMarginalPrefixArity P L base + 1) +
        base.2 = base.1.val.variableCount)
    (hscalar : IsExactOriginalMarginalScalarAt P L scalar base)
    (markers : List Unit)
    (hlen : markers.length =
      originalMarginalPrefixArity P L base)
    (rows : List (List (Fin d)))
    (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (state : PublicAdaptivePhysicalFullState P L)
    (hstate : IsCertifiedAdaptivePhysicalFoldState
      P L base hcount markers rows default operation
        state) :
    (publicAdaptivePhysicalFullStateEncoding P L).size
      state ≤
      (publicAdaptivePhysicalFullSourceCapProgram
        P L scalarConstant exponent).run
          (base, (markers, rows)) := by
  obtain ⟨hsource, registry, hexact,
    _, _, _, _, hlast⟩ := hstate
  rcases state with
    ⟨source, ⟨printed,
      ⟨⟨stack, cache⟩, lastRow⟩⟩⟩
  simp only at hsource
  subst source
  have hprinted : printed =
      registry.rows.map List.ofFn := hexact.1
  subst printed
  exact publicAdaptivePhysicalFullState_size_le_sourceCap_at_of_paperBO
    P L hBO scalar scalarConstant
      exponent houtput base hcount hscalar markers hlen
      rows registry stack hexact.2.2 cache
      hexact.2.1 lastRow hlast

end SymPlGH.Problem.CaiChen
