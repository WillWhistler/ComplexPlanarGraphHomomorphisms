module

public import SymPlGH.Problem.CaiChenFixed.CaiChenFixedSplitPhysicalRayTableSource
public import SymPlGH.Problem.CaiChen.CaiChenOriginalMarginalHigherClassSweep

/-!
# Source-built higher class packets

One structured program first prints the certified ray table from a
physical support frame, then runs the class-frame sweep against that
printed table and an explicit completed type cache. The table is not
an input. The scalar program and its exactness remain resources.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Statement
open SymPlGH.Complexity.Structured

abbrev PhysicalSource
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d) :=
  (CheckedRawCSP L × ℕ) ×
    (List Unit × List (List (Fin d)))
abbrev CaiChenSourceBuiltHigherPacketsProgram.Cache (d : ℕ) :=
  List (List (List (Fin d)))
open CaiChenSourceBuiltHigherPacketsProgram
noncomputable abbrev PhysicalSourceEncoding
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d) :=
  prodBitEncoding
    (prodBitEncoding
      (checkedRawCSPBitEncoding L) natBitEncoding)
    (physicalTypeSearchSourceEncoding d)
abbrev CaiChenSourceBuiltHigherPacketsProgram.CacheEncoding (d : ℕ) :=
  listBitEncoding
    (listBitEncoding
      (listBitEncoding (finBitEncoding d)))
abbrev CaiChenSourceBuiltHigherPacketsProgram.ValidSource
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (scalar : Program
      (OriginalMarginalRowContext P L × Fin d) P.K
      (prodBitEncoding
        (originalMarginalRowContextEncoding P L)
        (finBitEncoding d)) P.bitEncoding) :=
  {source : PhysicalSource P L //
    IsValidPhysicalRayTableSource P L operation scalar source}
noncomputable abbrev ValidSourceEncoding
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (scalar : Program
      (OriginalMarginalRowContext P L × Fin d) P.K
      (prodBitEncoding
        (originalMarginalRowContextEncoding P L)
        (finBitEncoding d)) P.bitEncoding) :=
  BitEncoding.restrict (PhysicalSourceEncoding P L)
    (IsValidPhysicalRayTableSource P L operation scalar)

/-- The ray table and all occupied higher class packets are printed
from the encoded support-frame source and an encoded cache. Every
component uses a checked standard-TM2 program, so the composite is
polynomial in this entire physical input. -/
noncomputable def sourceBuiltHigherPacketsProgram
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
    (hscalar : ∀ (input : CheckedRawCSP L)
        (rowArity suffix : ℕ)
        (_hcount : (rowArity + 1) + suffix =
          input.val.variableCount)
        (pre : Fin rowArity → Fin d)
        (colour : Fin d),
      scalar.run
        ((((input, suffix), List.ofFn pre), colour)) =
          suffixMarginal (rawListWeight L input) suffix
            (List.ofFn pre ++ [colour]))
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
    (classReset : PhysicalTypeSearchFullState
      (NumericSwapSequenceContext (OriginalRaySource P L)) d) :
    Program
      (ValidSource P L operation scalar × Cache d)
      (List (List P.K ×
        (List Unit × List (List (Fin d)))))
      (prodBitEncoding
        (ValidSourceEncoding P L operation scalar)
        (CacheEncoding d))
      (listBitEncoding
        (prodBitEncoding (listBitEncoding P.bitEncoding)
          (prodBitEncoding
            (listBitEncoding unitBitEncoding)
            (listBitEncoding
              (listBitEncoding (finBitEncoding d)))))) := by
  let Base := prodBitEncoding
    (checkedRawCSPBitEncoding L) natBitEncoding
  let Frame := physicalTypeSearchSourceEncoding d
  let Raw := PhysicalSourceEncoding P L
  let Certified := ValidSourceEncoding P L operation scalar
  let CacheEnc := CacheEncoding d
  let In := prodBitEncoding Certified CacheEnc
  let source : Program _ (ValidSource P L operation scalar)
      In Certified := projectFirst Certified CacheEnc
  let table : Program _ (OriginalRaySource P L)
      In (originalRaySourceEncoding P L) :=
    (certifiedPhysicalRayTableSourceProgram P L hfinite
      default operation hmalTsev scalar scalarConstant
      exponent houtput reset).comp source
  let rawSource : Program _ (PhysicalSource P L)
      In Raw :=
    (Program.eraseSubtype Raw
      (IsValidPhysicalRayTableSource
        P L operation scalar)).comp source
  let frame : Program _ (List Unit × List (List (Fin d)))
      In Frame :=
    (projectSecond Base Frame).comp rawSource
  let cache : Program _ (Cache d) In CacheEnc :=
    projectSecond Certified CacheEnc
  exact (originalMarginalHigherNonemptyPacketsProgram
    P L scalar hscalar default operation classReset).comp
      (table.fanout (frame.fanout cache))

/-- If the scalar program computes suffix marginals within its size bound, the source-built higher
    packets program runs the higher nonempty packets program on the certified ray table source and
    the cache. -/
@[simp] theorem sourceBuiltHigherPacketsProgram_run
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
    (hscalar : ∀ (input : CheckedRawCSP L)
        (rowArity suffix : ℕ)
        (_hcount : (rowArity + 1) + suffix =
          input.val.variableCount)
        (pre : Fin rowArity → Fin d)
        (colour : Fin d),
      scalar.run
        ((((input, suffix), List.ofFn pre), colour)) =
          suffixMarginal (rawListWeight L input) suffix
            (List.ofFn pre ++ [colour]))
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
    (classReset : PhysicalTypeSearchFullState
      (NumericSwapSequenceContext (OriginalRaySource P L)) d)
    (source : ValidSource P L operation scalar)
    (cache : Cache d) :
    (sourceBuiltHigherPacketsProgram P L hfinite default
      operation hmalTsev scalar hscalar scalarConstant
      exponent houtput reset classReset).run
        (source, cache) =
      (originalMarginalHigherNonemptyPacketsProgram
        P L scalar hscalar default operation classReset).run
          ((certifiedPhysicalRayTableSourceProgram P L
            hfinite default operation hmalTsev scalar
            scalarConstant exponent houtput reset).run source,
            (source.val.2, cache)) := by
  simp [sourceBuiltHigherPacketsProgram,
    Program.comp_run, Program.fanout_run,
    projectFirst_run, projectSecond_run,
    Program.eraseSubtype_run]

end SymPlGH.Problem.CaiChen
