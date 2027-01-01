module

public import SymPlGH.Problem.CaiChenClass.CaiChenClassLabelSwapOracle
public import SymPlGH.Problem.CaiChenPhysical.CaiChenPhysicalTypeSearchRootCached
public import SymPlGH.Complexity.Structured.MalTsevFrameCompressionTotal

/-!
# A fresh physical type cache after one encoded coordinate swap

The input carries the original context, numeric swap positions, one
arity marker per coordinate, and the full rows of a swapped frame.
The program initializes an empty cache and runs the budgeted physical
type search with the transported class-label oracle. Its correctness
uses Type Partition for the swapped relation and a supplied frame.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Core
open SymPlGH.Complexity.Structured
open SymPlGH.Complexity.TM2ThreadedListFold

/-- The entire source of the fresh type search is encoded. The two
numeric swap positions are part of the context field. -/
abbrev NumericSwapTypeSearchSource
    (Context : Type) (d : ℕ) :=
  NumericSwapContext Context ×
    (List Unit × List (List (Fin d)))

/-- The input encoding pays for the context, numeric positions,
arity markers, and supplied full frame rows. -/
abbrev numericSwapTypeSearchSourceEncoding
    {Context : Type}
    (contextEncoding : BitEncoding Context)
    (d : ℕ) :
    BitEncoding (NumericSwapTypeSearchSource Context d) :=
  prodBitEncoding
    (numericSwapContextEncoding contextEncoding)
    (physicalTypeSearchSourceEncoding d)

/-- Initialize a new empty physical cache, run the checked budgeted
search using the swapped label oracle, and return its cache rows. -/
noncomputable def numericSwapFreshCacheProgram
    {Context : Type}
    (contextEncoding : BitEncoding Context)
    (d : ℕ) (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (arity : Context → ℕ)
    (support : (context : Context) →
      (Fin (arity context) → Fin d) → Prop)
    (label : (context : Context) →
      (Fin (arity context) → Fin d) → Fin d)
    (oracle : CostedClassLabelOracle
      Context contextEncoding d arity support label)
    (reset : PhysicalTypeSearchFullState
      (NumericSwapContext Context) d) :
    Program
      (NumericSwapTypeSearchSource Context d)
      (List (List (List (Fin d))))
      (numericSwapTypeSearchSourceEncoding
        contextEncoding d)
      (listBitEncoding
        (listBitEncoding
          (listBitEncoding (finBitEncoding d)))) := by
  let C := numericSwapContextEncoding contextEncoding
  let F := physicalTypeSearchFullStateEncoding C d
  let Source := numericSwapTypeSearchSourceEncoding
    contextEncoding d
  let Result := cappedThreadStateEncoding F
  let State := physicalTypeSearchStateEncoding d
  let Row := listBitEncoding (finBitEncoding d)
  let Rows := listBitEncoding Row
  let Cache := listBitEncoding Rows
  let Stack := physicalTypeStackEncoding d
  let CS := prodBitEncoding C
    (physicalTypeSearchSourceEncoding d)
  let SC := prodBitEncoding Stack Cache
  let initial : Program _ _ Source F :=
    physicalTypeInitialStateProgram C d
  let searched : Program _ _ Source Result :=
    (physicalTypeBudgetedSearchProgram
      C d default operation
      (numericSwapArity arity)
      (NumericSwapSupport d default arity support)
      (numericSwapLabel d default arity label)
      (numericSwapClassLabelOracle
        contextEncoding d default arity
        support label oracle) reset).comp initial
  let full : Program _ _ Result F :=
    projectSecond unaryNatBitEncoding F
  let mutable : Program _ _ F State :=
    projectSecond CS State
  let stackCache : Program _ _ State SC :=
    projectFirst SC Row
  let cache : Program _ _ SC Cache :=
    projectSecond Stack Cache
  exact cache.comp (stackCache.comp
    (mutable.comp (full.comp searched)))

/-- The fresh cache program returns the cache component of the result of the budgeted type search
    on the swapped context, started from the initial state of `source`. -/
@[simp] theorem numericSwapFreshCacheProgram_run
    {Context : Type}
    (contextEncoding : BitEncoding Context)
    (d : ℕ) (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (arity : Context → ℕ)
    (support : (context : Context) →
      (Fin (arity context) → Fin d) → Prop)
    (label : (context : Context) →
      (Fin (arity context) → Fin d) → Fin d)
    (oracle : CostedClassLabelOracle
      Context contextEncoding d arity support label)
    (reset : PhysicalTypeSearchFullState
      (NumericSwapContext Context) d)
    (source : NumericSwapTypeSearchSource Context d) :
    let result :=
      (physicalTypeBudgetedSearchProgram
        (numericSwapContextEncoding contextEncoding)
        d default operation
        (numericSwapArity arity)
        (NumericSwapSupport d default arity support)
        (numericSwapLabel d default arity label)
        (numericSwapClassLabelOracle
          contextEncoding d default arity
          support label oracle) reset).run
          ((physicalTypeInitialStateProgram
            (numericSwapContextEncoding contextEncoding)
            d).run source)
    (numericSwapFreshCacheProgram contextEncoding d
      default operation arity support label oracle
      reset).run source =
    result.2.2.1.2 := by
  rfl

/-- The checked budgeted search also returns literal faithful cache
rows, rather than merely the correct represented type sets. -/
theorem physicalTypeBudgetedSearchProgram_initial_cache_faithful
    {Context : Type}
    (contextEncoding : BitEncoding Context)
    (d : ℕ) (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (hmalTsev : SymPlGH.IsMalTsev operation)
    (arity : Context → ℕ)
    (support : (context : Context) →
      (Fin (arity context) → Fin d) → Prop)
    (label : (context : Context) →
      (Fin (arity context) → Fin d) → Fin d)
    (oracle : CostedClassLabelOracle
      Context contextEncoding d arity support label)
    (reset : PhysicalTypeSearchFullState Context d)
    (context : Context)
    (hpreserves : SymPlGH.PreservesRelation
      operation (support context))
    (hpartition : IsPrefixTypePartition
      (support context) (label context))
    (markers : List Unit)
    (hlen : markers.length = arity context)
    (rows : List (List (Fin d)))
    (hrows : ∀ row ∈ rows,
      row.length = arity context)
    (hframe : MalTsevFrame
      (support context)
      (fun tuple => List.ofFn tuple ∈ rows)) :
    let initial :=
      (physicalTypeInitialStateProgram
        contextEncoding d).run
          (context, (markers, rows))
    let result :=
      (physicalTypeBudgetedSearchProgram
        contextEncoding d default operation
        arity support label oracle reset).run initial
    IsFaithfulPhysicalTypeCache
      (support context) (label context)
      result.2.2.1.2 := by
  dsimp only
  rw [physicalTypeBudgetedSearchProgram_exact_from_initial
    contextEncoding d default operation hmalTsev
    arity support label oracle reset context hpreserves
    hpartition markers hlen rows hrows hframe]
  let initial :=
    (physicalTypeInitialStateProgram
      contextEncoding d).run
        (context, (markers, rows))
  let actions :=
    (physicalTypeSearchMarkersProgram
      contextEncoding d).run
        (context, (markers, rows))
  let final :=
    foldWords
      (physicalTypeSearchClientProgram
        contextEncoding d default operation
        arity support label oracle).run
      (initial, actions)
  have hvalid : IsValidPhysicalTypeSearchState
      default operation (support context)
      (label context) markers rows final.2 := by
    simpa only [final, initial, actions,
      foldWords_eq_stateAfter] using
      (physicalTypeSearchClient_initial_stateAfter_valid
        contextEncoding d default operation
        hmalTsev arity support label oracle
        context hpreserves hpartition markers
        hlen rows hrows hframe actions)
  exact hvalid.1

end SymPlGH.Problem.CaiChen
