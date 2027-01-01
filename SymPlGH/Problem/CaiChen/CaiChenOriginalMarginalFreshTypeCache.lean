module

public import SymPlGH.Problem.CaiChen.CaiChenOriginalMarginalUnaryRayFrame
public import SymPlGH.Problem.CaiChenClass.CaiChenClassLabelSwapFreshCache

/-!
# Fresh type cache for a completed original marginal ray table

The ray table is fixed before this search begins. The costed
class-label oracle is defined from that table and an exact scalar
client. The budgeted physical type controller prints a new cache
for those labels from the supplied support frame.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Core
open SymPlGH.Statement
open SymPlGH.Complexity.Structured

abbrev CaiChenOriginalMarginalFreshTypeCache.CacheEncoding (d : ℕ) :=
  listBitEncoding
    (listBitEncoding
      (listBitEncoding (finBitEncoding d)))
open CaiChenOriginalMarginalFreshTypeCache

/-- Print a fresh physical type cache for the labels of one
completed original marginal ray table. The frame and table are
physical inputs; no cache is supplied. -/
noncomputable def originalMarginalFreshTypeCacheProgram
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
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
    (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (reset : PhysicalTypeSearchFullState
      (OriginalRaySource P L) d) :
    Program
      (OriginalRaySource P L ×
        (List Unit × List (List (Fin d))))
      (List (List (List (Fin d))))
      (prodBitEncoding (originalRaySourceEncoding P L)
        (physicalTypeSearchSourceEncoding d))
      (CacheEncoding d) := by
  let C := originalRaySourceEncoding P L
  let F := physicalTypeSearchFullStateEncoding C d
  let In := prodBitEncoding C
    (physicalTypeSearchSourceEncoding d)
  let Result := cappedThreadStateEncoding F
  let State := physicalTypeSearchStateEncoding d
  let Cache := CacheEncoding d
  let Stack := physicalTypeStackEncoding d
  let Row := listBitEncoding (finBitEncoding d)
  let StateFields := prodBitEncoding Stack Cache
  let initial : Program _ _ In F :=
    physicalTypeInitialStateProgram C d
  let searched : Program _ _ In Result :=
    (physicalTypeBudgetedSearchProgram C d default
      operation
      (fun source => originalMarginalPrefixArity P L
        source.val.1)
      (fun source pre => OriginalMarginalRowSupported P L
        source.val.1 pre)
      (suppliedRayClassLabel P
        (prodBitEncoding (checkedRawCSPBitEncoding L)
          natBitEncoding)
        (originalMarginalCoordinateRowProgram P L scalar)
        default)
      (originalMarginalRayLabelOracle P L scalar hscalar
        default) reset).comp initial
  let full : Program _ _ Result F :=
    projectSecond unaryNatBitEncoding F
  let mutable : Program _ _ F State :=
    (projectSecond In State)
  let stackCache : Program _ _ State StateFields :=
    projectFirst StateFields Row
  let cache : Program _ _ StateFields Cache :=
    projectSecond Stack Cache
  exact cache.comp (stackCache.comp
    (mutable.comp (full.comp searched)))

/-- If the scalar program computes suffix marginals, the fresh type cache program returns the cache
    produced by the budgeted type search from the initial state. -/
@[simp] theorem originalMarginalFreshTypeCacheProgram_run
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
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
    (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (reset : PhysicalTypeSearchFullState
      (OriginalRaySource P L) d)
    (source : OriginalRaySource P L)
    (markers : List Unit)
    (rows : List (List (Fin d))) :
    let C := originalRaySourceEncoding P L
    let initial :=
      (physicalTypeInitialStateProgram C d).run
        (source, (markers, rows))
    let result :=
      (physicalTypeBudgetedSearchProgram C d default
        operation
        (fun source => originalMarginalPrefixArity P L
          source.val.1)
        (fun source pre => OriginalMarginalRowSupported P L
          source.val.1 pre)
        (suppliedRayClassLabel P
          (prodBitEncoding (checkedRawCSPBitEncoding L)
            natBitEncoding)
          (originalMarginalCoordinateRowProgram P L scalar)
          default)
        (originalMarginalRayLabelOracle P L scalar hscalar
          default) reset).run initial
    (originalMarginalFreshTypeCacheProgram P L scalar hscalar
      default operation reset).run
        (source, (markers, rows)) = result.2.2.1.2 := by
  rfl

end SymPlGH.Problem.CaiChen
