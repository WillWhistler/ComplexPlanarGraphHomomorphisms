module

public import SymPlGH.Problem.CaiChenSplit.CaiChenSplitLocalSourceBuiltPackets
public import SymPlGH.Problem.CaiChen.CaiChenHigherClassStatesRayTableSource

/-!
# Split-local packets from prior physical class states

The previous class states print a current ambient support frame.
The ray-table, fresh-cache, and occupied-packet programs then run
on that frame. Every stage is a standard structured program over
the fixed exact presentation.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Statement
open SymPlGH.Complexity.Structured

/-- The source of split-local packets from prior class states. -/
abbrev SplitLocalPriorClassSource
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (scalar : Program
      (OriginalMarginalRowContext P L × Fin d) P.K
      (prodBitEncoding
        (originalMarginalRowContextEncoding P L)
        (finBitEncoding d)) P.bitEncoding) :=
  {source : (CheckedRawCSP L × ℕ) ×
      (List Unit × List (SplitLocalClassState d)) //
    IsValidHigherClassStatesRaySource P L operation
      scalar source}

/-- The bit encoding of prior class sources. -/
noncomputable abbrev splitLocalPriorClassSourceEncoding
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (scalar : Program
      (OriginalMarginalRowContext P L × Fin d) P.K
      (prodBitEncoding
        (originalMarginalRowContextEncoding P L)
        (finBitEncoding d)) P.bitEncoding) :=
  BitEncoding.restrict
    (prodBitEncoding
      (prodBitEncoding
        (checkedRawCSPBitEncoding L) natBitEncoding)
      (prodBitEncoding
        (listBitEncoding unitBitEncoding)
        (listBitEncoding (splitLocalClassStateEncoding d))))
    (IsValidHigherClassStatesRaySource P L operation scalar)

/-- Print occupied higher packets from the previous class states;
the current support frame, ray table, and cache are all constructed
inside this costed program. -/
noncomputable def higherClassStatesFreshPacketsProgramAt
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
    (rayReset : PublicAdaptivePhysicalFullState P L)
    (cacheReset : PhysicalTypeSearchFullState
      (ExactOriginalRaySource P L scalar) d)
    (classReset : PhysicalTypeSearchFullState
      (NumericSwapSequenceContext
        (ExactOriginalRaySource P L scalar)) d) :
    Program
      (SplitLocalPriorClassSource P L operation scalar)
      (List (List P.K × SplitLocalClassState d))
      (splitLocalPriorClassSourceEncoding P L operation scalar)
      (listBitEncoding
        (prodBitEncoding (listBitEncoding P.bitEncoding)
          (splitLocalClassStateEncoding d))) :=
  (sourceBuiltFreshPacketsProgramAt P L hfinite default
    operation hmalTsev scalar scalarConstant exponent
    houtput rayReset cacheReset classReset).comp
      (higherClassStatesPhysicalSourceProgram P L default
        operation hmalTsev scalar)

section

variable {d : ℕ} (P : Presentation d)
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
    (rayReset : PublicAdaptivePhysicalFullState P L)
    (cacheReset : PhysicalTypeSearchFullState
      (ExactOriginalRaySource P L scalar) d)
    (classReset : PhysicalTypeSearchFullState
      (NumericSwapSequenceContext
        (ExactOriginalRaySource P L scalar)) d)

/-- The fresh packets of a prior class source are the source-built fresh packets of its higher
    class states physical source. -/
@[simp] theorem higherClassStatesFreshPacketsProgram_at_run
    (source : SplitLocalPriorClassSource P L operation scalar) :
    (higherClassStatesFreshPacketsProgramAt P L hfinite
      default operation hmalTsev scalar scalarConstant
      exponent houtput rayReset cacheReset classReset).run
        source =
      (sourceBuiltFreshPacketsProgramAt P L hfinite
        default operation hmalTsev scalar scalarConstant
        exponent houtput rayReset cacheReset classReset).run
          ((higherClassStatesPhysicalSourceProgram P L
            default operation hmalTsev scalar).run source) :=
  rfl

end

end SymPlGH.Problem.CaiChen
