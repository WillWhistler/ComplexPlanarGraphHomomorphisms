module

public import SymPlGH.Problem.CaiChenSplit.CaiChenSplitLocalFreshTypeCache

/-!
# Occupied packets with a fresh cache at one scalar split

The physical ray table and support frame are source inputs. A cache
is built from them, then the occupied class-packet printer runs on
the same encoded table and frame.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Statement
open SymPlGH.Complexity.Structured

/-- Build the cache and occupied higher packets in one standard-TM2
composition. The input carries no type cache. -/
noncomputable def originalMarginalFreshPacketsProgramAt
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (scalar : Program
      (OriginalMarginalRowContext P L × Fin d) P.K
      (prodBitEncoding
        (originalMarginalRowContextEncoding P L)
        (finBitEncoding d)) P.bitEncoding)
    (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (cacheReset : PhysicalTypeSearchFullState
      (ExactOriginalRaySource P L scalar) d)
    (classReset : PhysicalTypeSearchFullState
      (NumericSwapSequenceContext
        (ExactOriginalRaySource P L scalar)) d) :
    Program
      (ExactOriginalRaySource P L scalar ×
        SplitLocalClassState d)
      (List (List P.K × SplitLocalClassState d))
      (prodBitEncoding
        (exactOriginalRaySourceEncoding P L scalar)
        (physicalTypeSearchSourceEncoding d))
      (listBitEncoding
        (prodBitEncoding (listBitEncoding P.bitEncoding)
          (splitLocalClassStateEncoding d))) := by
  let C := exactOriginalRaySourceEncoding P L scalar
  let S := physicalTypeSearchSourceEncoding d
  let In := prodBitEncoding C S
  let source : Program _ (ExactOriginalRaySource P L scalar)
      In C := projectFirst C S
  let frame : Program _ (SplitLocalClassState d) In S :=
    projectSecond C S
  let cache : Program _ (SplitLocalClassCache d) In
      (splitLocalClassCacheEncoding d) :=
    originalMarginalFreshTypeCacheProgramAt P L scalar
      default operation cacheReset
  let retained : Program _ (SplitLocalClassRetained P L scalar)
      In (splitLocalClassRetainedEncoding P L scalar) :=
    source.fanout (frame.fanout cache)
  exact (originalMarginalHigherNonemptyPacketsProgramAt
    P L scalar default operation classReset).comp retained

/-- The fresh packets program computes the occupied packets at a scalar split with a fresh cache. -/
@[simp] theorem originalMarginalFreshPacketsProgram_at_run
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (scalar : Program
      (OriginalMarginalRowContext P L × Fin d) P.K
      (prodBitEncoding
        (originalMarginalRowContextEncoding P L)
        (finBitEncoding d)) P.bitEncoding)
    (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (cacheReset : PhysicalTypeSearchFullState
      (ExactOriginalRaySource P L scalar) d)
    (classReset : PhysicalTypeSearchFullState
      (NumericSwapSequenceContext
        (ExactOriginalRaySource P L scalar)) d)
    (source : ExactOriginalRaySource P L scalar)
    (frame : SplitLocalClassState d) :
    (originalMarginalFreshPacketsProgramAt P L scalar
      default operation cacheReset classReset).run
        (source, frame) =
      (originalMarginalHigherNonemptyPacketsProgramAt
        P L scalar default operation classReset).run
          (source, (frame,
            (originalMarginalFreshTypeCacheProgramAt
              P L scalar default operation cacheReset).run
                (source, frame))) := by
  simp [originalMarginalFreshPacketsProgramAt,
    Program.comp_run, Program.fanout_run,
    projectFirst_run, projectSecond_run]

end SymPlGH.Problem.CaiChen
