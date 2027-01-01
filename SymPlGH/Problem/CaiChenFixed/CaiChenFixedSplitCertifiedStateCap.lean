module

public import SymPlGH.Problem.CaiChenFixed.CaiChenFixedSplitSourceCap
public import SymPlGH.Problem.CaiChenAdaptive.CaiChenAdaptivePhysicalCertifiedFold

/-!
The size of a certified adaptive physical fold state is bounded by the source cap.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Core
open SymPlGH.Statement
open SymPlGH.Complexity.Structured

/-- A certified fold state is bounded by the source cap. -/
theorem IsCertifiedAdaptivePhysicalFoldState.size_le_sourceCap_at
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (hfinite : L.FiniteFrameAt (d * d))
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
  exact publicAdaptivePhysicalFullState_size_le_sourceCap_at
    P L hfinite scalar scalarConstant
      exponent houtput base hcount hscalar markers hlen
      rows registry stack hexact.2.2 cache
      hexact.2.1 lastRow hlast


end SymPlGH.Problem.CaiChen
