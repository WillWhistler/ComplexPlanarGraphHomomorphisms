module

public import SymPlGH.Problem.CaiChen.CaiChenHigherClassPacketAt

/-!
# Packet selector with a completed higher split as runtime state

The retained source contains the checked CSP, suffix, physical ray
table, ambient support frame, and type cache. The tagged class sweep
is recomputed from this encoded state and then scanned for the query
prefix. The current successor split supplies no table or cache.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Statement
open SymPlGH.Complexity.Structured

/-- Print the normalized packet for one prefix from a completed
higher split's physically encoded source and class resources. -/
noncomputable def higherClassPacketFromCompletedSourceProgram
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (scalar : Program
      (OriginalMarginalRowContext P L × Fin d) P.K
      (prodBitEncoding
        (originalMarginalRowContextEncoding P L)
        (finBitEncoding d)) P.bitEncoding)
    (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (reset : PhysicalTypeSearchFullState
      (NumericSwapSequenceContext
        (ExactOriginalRaySource P L scalar)) d) :
    Program
      (SplitLocalClassRetained P L scalar × List (Fin d))
      (Option (Fin d × List P.K))
      (prodBitEncoding
        (splitLocalClassRetainedEncoding P L scalar)
        (listBitEncoding (finBitEncoding d)))
      (optionBitEncoding
        (prodBitEncoding (finBitEncoding d)
          (listBitEncoding P.bitEncoding))) := by
  let R := splitLocalClassRetainedEncoding P L scalar
  let A := listBitEncoding (finBitEncoding d)
  let In := prodBitEncoding R A
  let retained : Program _ _ In R := projectFirst R A
  let pre : Program _ _ In A := projectSecond R A
  let entries :=
    (originalMarginalHigherClassSweepProgramAt
      P L scalar fallback operation reset).comp retained
  exact (higherClassNormalizedPacketSelectorProgram
    P fallback operation).comp (pre.fanout entries)

/-- The packet program computes the higher class packet from the completed source. -/
@[simp] theorem higherClassPacketFromCompletedSourceProgram_run
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (scalar : Program
      (OriginalMarginalRowContext P L × Fin d) P.K
      (prodBitEncoding
        (originalMarginalRowContextEncoding P L)
        (finBitEncoding d)) P.bitEncoding)
    (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (reset : PhysicalTypeSearchFullState
      (NumericSwapSequenceContext
        (ExactOriginalRaySource P L scalar)) d)
    (retained : SplitLocalClassRetained P L scalar)
    (pre : List (Fin d)) :
    (higherClassPacketFromCompletedSourceProgram
      P L scalar fallback operation reset).run
        (retained, pre) =
      (higherClassNormalizedPacketSelectorProgram
        P fallback operation).run
          (pre,
            (originalMarginalHigherClassSweepProgramAt
              P L scalar fallback operation reset).run
                retained) := by
  rfl

end SymPlGH.Problem.CaiChen
