module

public import SymPlGH.Problem.CaiChenSource.CaiChenSourceBuiltHigherPacketsProgram
public import SymPlGH.Problem.CaiChen.CaiChenOriginalMarginalHigherClassSweep
public import SymPlGH.Problem.CaiChen.CaiChenTaggedClassPacketErasure
/-!
# Semantics of source-built higher class packets

The program prints its complete physical ray table before sweeping
class frames. The completed cache and preservation of every ray
fiber are independent resources for the sweep.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Core
open SymPlGH.Statement
open SymPlGH.Complexity.Structured

abbrev CaiChenSourceBuiltHigherPacketsSemantic.ValidSource
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (scalar : Program
      (OriginalMarginalRowContext P L × Fin d) P.K
      (prodBitEncoding
        (originalMarginalRowContextEncoding P L)
        (finBitEncoding d)) P.bitEncoding) :=
  {source : (CheckedRawCSP L × ℕ) ×
      (List Unit × List (List (Fin d))) //
    IsValidPhysicalRayTableSource P L operation scalar source}
open CaiChenSourceBuiltHigherPacketsSemantic

private abbrev Cache (d : ℕ) :=
  List (List (List (Fin d)))

/-- The complete ray table printed from the physical source keeps
the original marginal split. -/
theorem certifiedPhysicalRayTableSourceProgram_base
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
    (source : ValidSource P L operation scalar) :
    ((certifiedPhysicalRayTableSourceProgram P L
      hfinite default operation hmalTsev scalar
      scalarConstant exponent houtput reset).run
        source).val.1 = source.val.1 := by
  rw [certifiedPhysicalRayTableSourceProgram_run_val]
  rw [publicAdaptivePhysicalRayTableProgram_run]

end SymPlGH.Problem.CaiChen
