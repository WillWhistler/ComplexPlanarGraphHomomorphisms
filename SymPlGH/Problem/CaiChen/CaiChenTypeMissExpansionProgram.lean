module

public import SymPlGH.Problem.CaiChen.CaiChenPinnedChildTypes
public import SymPlGH.Problem.CaiChen.CaiChenPrefixCacheQueryProgram
public import SymPlGH.Problem.CaiChen.CaiChenTypeUnionProgram
public import SymPlGH.Complexity.Structured.FramedListLength
public import SymPlGH.Complexity.Structured.RetainedWordRow

/-!
# A costed one-step Cai–Chen type expansion

On a cache miss at a supported prefix, the paper enumerates the
supported next values, obtains each child type, and unions those
types. This module pays for the next-value scanner and for the child
row calls through an explicit standard-TM2 `Program` parameter; its
correctness on unsupported children is not needed.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH.Complexity.Structured
open SymPlGH.Complexity
open SymPlGH.Core

abbrev F_caiChenTypeMissExpansionProgram (d : ℕ) := finBitEncoding d
abbrev Row_caiChenTypeMissExpansionProgram (d : ℕ) :=
  listBitEncoding (F_caiChenTypeMissExpansionProgram d)
abbrev Rows_caiChenTypeMissExpansionProgram (d : ℕ) :=
  listBitEncoding (Row_caiChenTypeMissExpansionProgram d)
abbrev Markers_caiChenTypeMissExpansionProgram :=
  listBitEncoding unitBitEncoding
abbrev State_caiChenTypeMissExpansionProgram (d : ℕ) :=
  prodBitEncoding Markers_caiChenTypeMissExpansionProgram (Rows_caiChenTypeMissExpansionProgram d)
abbrev CaiChenTypeMissExpansionProgram.Request (d : ℕ) :=
  prodBitEncoding (State_caiChenTypeMissExpansionProgram d) (Row_caiChenTypeMissExpansionProgram d)
open CaiChenTypeMissExpansionProgram
abbrev Input_caiChenTypeMissExpansionProgram {Context : Type}
    (contextEncoding : BitEncoding Context)
    (d : ℕ) :=
  prodBitEncoding
    (prodBitEncoding contextEncoding (Request d))
    (Rows_caiChenTypeMissExpansionProgram d)
abbrev Query_caiChenTypeMissExpansionProgram (d : ℕ) :=
  prodBitEncoding
    (optionBitEncoding (Row_caiChenTypeMissExpansionProgram d))
    (optionBitEncoding (Row_caiChenTypeMissExpansionProgram d))
abbrev Output_caiChenTypeMissExpansionProgram (d : ℕ) :=
  prodBitEncoding (Query_caiChenTypeMissExpansionProgram d)
    (prodBitEncoding (Row_caiChenTypeMissExpansionProgram d) (Row_caiChenTypeMissExpansionProgram d))

/-- A source-paid one-step expansion. The supplied child program maps
`(context,prefix,nextValue)` to a physical type row. Its semantic
contract is stated separately, so the program cannot hide recursion
or an uncosted row oracle. -/
noncomputable def typeMissExpansionProgram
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
    (childProgram : Program
      ((Context × List (Fin d)) × Fin d)
      (List (Fin d))
      (prodBitEncoding
        (prodBitEncoding contextEncoding (Row_caiChenTypeMissExpansionProgram d))
        (F_caiChenTypeMissExpansionProgram d)) (Row_caiChenTypeMissExpansionProgram d)) :
    Program
      ((Context ×
          ((List Unit × List (List (Fin d))) ×
            List (Fin d))) ×
        List (List (Fin d)))
      ((Option (List (Fin d)) ×
          Option (List (Fin d))) ×
        (List (Fin d) × List (Fin d)))
      (Input_caiChenTypeMissExpansionProgram contextEncoding d) (Output_caiChenTypeMissExpansionProgram d) := by
  let In := Input_caiChenTypeMissExpansionProgram contextEncoding d
  let contextRequest : Program _
      (Context ×
        ((List Unit × List (List (Fin d))) ×
          List (Fin d)))
      In
      (prodBitEncoding contextEncoding
        (Request d)) :=
    projectFirst
      (prodBitEncoding contextEncoding
        (Request d)) (Rows_caiChenTypeMissExpansionProgram d)
  let context : Program _ Context In
      contextEncoding :=
    (projectFirst contextEncoding
      (Request d)).comp contextRequest
  let request : Program _
      ((List Unit × List (List (Fin d))) ×
        List (Fin d))
      In (Request d) :=
    (projectSecond contextEncoding
      (Request d)).comp contextRequest
  let state : Program _
      (List Unit × List (List (Fin d)))
      In (State_caiChenTypeMissExpansionProgram d) :=
    (projectFirst (State_caiChenTypeMissExpansionProgram d) (Row_caiChenTypeMissExpansionProgram d)).comp
      request
  let pre : Program _ (List (Fin d))
      In (Row_caiChenTypeMissExpansionProgram d) :=
    (projectSecond (State_caiChenTypeMissExpansionProgram d) (Row_caiChenTypeMissExpansionProgram d)).comp
      request
  let query : Program _
      (Option (List (Fin d)) ×
        Option (List (Fin d)))
      In (Query_caiChenTypeMissExpansionProgram d) :=
    prefixCacheQueryProgram contextEncoding d
      default operation arity support label
        oracle
  let extension : Program _
      (Option (List (Fin d))) In
      (optionBitEncoding (Row_caiChenTypeMissExpansionProgram d)) :=
    (projectFirst
      (optionBitEncoding (Row_caiChenTypeMissExpansionProgram d))
      (optionBitEncoding (Row_caiChenTypeMissExpansionProgram d))).comp query
  let physicalRow : Program _
      (List (Fin d)) In (Row_caiChenTypeMissExpansionProgram d) :=
    (optionGetD (Row_caiChenTypeMissExpansionProgram d) []).comp extension
  let length : Program _ ℕ In
      natBitEncoding :=
    (lengthFramedList (F_caiChenTypeMissExpansionProgram d)).comp pre
  let nextValues : Program _
      (List (Fin d)) In (Row_caiChenTypeMissExpansionProgram d) :=
    (pinnedFrameNextValuesProgram d default
      operation).comp
        (state.fanout
          (length.fanout physicalRow))
  let children : Program _
      (List (List (Fin d)))
      In (Rows_caiChenTypeMissExpansionProgram d) :=
    (retainedWordRow childProgram).comp
      ((context.fanout pre).fanout
        nextValues)
  let union : Program _
      (List (Fin d)) In (Row_caiChenTypeMissExpansionProgram d) :=
    (typeUnionProgram d).comp children
  exact query.fanout
    (nextValues.fanout union)

/-- The type miss expansion program returns the cache query, the next values of the pinned frame,
    and the union of the child types over those values. -/
@[simp] theorem typeMissExpansionProgram_run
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
    (childProgram : Program
      ((Context × List (Fin d)) × Fin d)
      (List (Fin d))
      (prodBitEncoding
        (prodBitEncoding contextEncoding (Row_caiChenTypeMissExpansionProgram d))
        (F_caiChenTypeMissExpansionProgram d)) (Row_caiChenTypeMissExpansionProgram d))
    (context : Context)
    (markers : List Unit)
    (rows : List (List (Fin d)))
    (pre : List (Fin d))
    (known : List (List (Fin d))) :
    (typeMissExpansionProgram contextEncoding d
      default operation arity support label
        oracle childProgram).run
          ((context, ((markers, rows), pre)),
            known) =
      let query :=
        (prefixCacheQueryProgram contextEncoding d
          default operation arity support label
            oracle).run
              ((context, ((markers, rows), pre)),
                known)
      let nextValues :=
        (pinnedFrameNextValuesProgram d default
          operation).run
            ((markers, rows),
              (pre.length, query.1.getD []))
      (query,
        (nextValues,
          (typeUnionProgram d).run
            (nextValues.map fun value =>
              childProgram.run
                ((context, pre), value)))) := by
  simp [typeMissExpansionProgram]

end SymPlGH.Problem.CaiChen
