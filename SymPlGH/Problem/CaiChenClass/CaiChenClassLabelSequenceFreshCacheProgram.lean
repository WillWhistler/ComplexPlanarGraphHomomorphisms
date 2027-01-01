module

public import SymPlGH.Problem.CaiChenClass.CaiChenClassLabelSequenceOracle
public import SymPlGH.Problem.CaiChenClass.CaiChenClassLabelSwapFreshCache

/-!
# A costed fresh cache for a supplied swap-sequence context

The source encodes the original context, the complete numeric swap
pair row, arity markers and a moved full frame. The machine starts
with an empty cache and runs the generic budgeted physical type search
using the composite label oracle.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open SymPlGH.Complexity.TM2ThreadedListFold

abbrev Row_caiChenClassLabelSequenceFreshCacheProgram (d : ℕ) := listBitEncoding (finBitEncoding d)
abbrev Rows_caiChenClassLabelSequenceFreshCacheProgram (d : ℕ) := listBitEncoding (Row_caiChenClassLabelSequenceFreshCacheProgram d)
abbrev CaiChenClassLabelSequenceFreshCacheProgram.Cache (d : ℕ) := listBitEncoding (Rows_caiChenClassLabelSequenceFreshCacheProgram d)
open CaiChenClassLabelSequenceFreshCacheProgram

/-- The source of the type search for a swap-sequence context. -/
abbrev NumericSwapSequenceTypeSearchSource
    (Context : Type) (d : ℕ) :=
  NumericSwapSequenceContext Context ×
    (List Unit × List (List (Fin d)))

/-- The bit encoding of `NumericSwapSequenceTypeSearchSource Context d`. -/
abbrev numericSwapSequenceTypeSearchSourceEncoding
    {Context : Type}
    (contextEncoding : BitEncoding Context) (d : ℕ) :
    BitEncoding (NumericSwapSequenceTypeSearchSource Context d) :=
  prodBitEncoding
    (numericSwapSequenceContextEncoding contextEncoding)
    (physicalTypeSearchSourceEncoding d)

/-- One standard-TM2 program computes a new cache from the physically
supplied moved frame and complete swap-list context. -/
noncomputable def numericSwapSequenceFreshCacheProgram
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
      (NumericSwapSequenceContext Context) d) :
    Program
      (NumericSwapSequenceTypeSearchSource Context d)
      (List (List (List (Fin d))))
      (numericSwapSequenceTypeSearchSourceEncoding
        contextEncoding d)
      (Cache d) := by
  let C := numericSwapSequenceContextEncoding contextEncoding
  let F := physicalTypeSearchFullStateEncoding C d
  let Source := numericSwapSequenceTypeSearchSourceEncoding
    contextEncoding d
  let Result := cappedThreadStateEncoding F
  let State := physicalTypeSearchStateEncoding d
  let Stack := physicalTypeStackEncoding d
  let CS := prodBitEncoding C
    (physicalTypeSearchSourceEncoding d)
  let SC := prodBitEncoding Stack (Cache d)
  let initial : Program _ _ Source F :=
    physicalTypeInitialStateProgram C d
  let searched : Program _ _ Source Result :=
    (physicalTypeBudgetedSearchProgram
      C d default operation
      (numericSwapSequenceArity arity)
      (NumericSwapSequenceSupport d default arity support)
      (numericSwapSequenceLabel d default arity label)
      (numericSwapSequenceClassLabelOracle
        contextEncoding d default arity
        support label oracle) reset).comp initial
  let full : Program _ _ Result F :=
    projectSecond unaryNatBitEncoding F
  let mutable : Program _ _ F State :=
    projectSecond CS State
  let stackCache : Program _ _ State SC :=
    projectFirst SC (Row_caiChenClassLabelSequenceFreshCacheProgram d)
  let cache : Program _ _ SC (Cache d) :=
    projectSecond Stack (Cache d)
  exact cache.comp (stackCache.comp
    (mutable.comp (full.comp searched)))

/-- The fresh cache program computes the cache for a swap sequence. -/
@[simp] theorem numericSwapSequenceFreshCacheProgram_run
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
      (NumericSwapSequenceContext Context) d)
    (source : NumericSwapSequenceTypeSearchSource Context d) :
    let result :=
      (physicalTypeBudgetedSearchProgram
        (numericSwapSequenceContextEncoding contextEncoding)
        d default operation
        (numericSwapSequenceArity arity)
        (NumericSwapSequenceSupport d default arity support)
        (numericSwapSequenceLabel d default arity label)
        (numericSwapSequenceClassLabelOracle
          contextEncoding d default arity
          support label oracle) reset).run
            ((physicalTypeInitialStateProgram
              (numericSwapSequenceContextEncoding contextEncoding)
              d).run source)
    (numericSwapSequenceFreshCacheProgram contextEncoding d
      default operation arity support label oracle
      reset).run source = result.2.2.1.2 := by
  rfl

end SymPlGH.Problem.CaiChen
