module

public import SymPlGH.Problem.CaiChen.CaiChenCompletedPrefixQueryProgram
public import SymPlGH.Problem.CaiChenPhysical.CaiChenPhysicalTypeCacheUpdate
public import SymPlGH.Complexity.Structured.FramedListLength
public import SymPlGH.Complexity.Structured.FramedListSelect

/-!
# One source-paid nonterminal type-cache miss update

The physical input contains a public context, supplied source frame,
prefix, and entire aligned cache. This program selects the current
level, runs the costed one-step type expansion, and inserts its type
row at that level. It is a branch client: its semantic theorem applies
when the selected cache query genuinely missed. The child type-row
program remains an explicit costed resource.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen


open SymPlGH
open SymPlGH.Complexity.Structured
open SymPlGH.Complexity
open SymPlGH.Core

abbrev F_caiChenPhysicalMissUpdateProgram (d : ℕ) := finBitEncoding d
abbrev Row_caiChenPhysicalMissUpdateProgram (d : ℕ) :=
  listBitEncoding (F_caiChenPhysicalMissUpdateProgram d)
abbrev Rows_caiChenPhysicalMissUpdateProgram (d : ℕ) :=
  listBitEncoding (Row_caiChenPhysicalMissUpdateProgram d)
abbrev CaiChenPhysicalMissUpdateProgram.Cache (d : ℕ) :=
  listBitEncoding (Rows_caiChenPhysicalMissUpdateProgram d)
open CaiChenPhysicalMissUpdateProgram
abbrev Markers_caiChenPhysicalMissUpdateProgram :=
  listBitEncoding unitBitEncoding
abbrev State_caiChenPhysicalMissUpdateProgram (d : ℕ) :=
  prodBitEncoding Markers_caiChenPhysicalMissUpdateProgram (Rows_caiChenPhysicalMissUpdateProgram d)
abbrev CaiChenPhysicalMissUpdateProgram.Request (d : ℕ) :=
  prodBitEncoding (State_caiChenPhysicalMissUpdateProgram d) (Row_caiChenPhysicalMissUpdateProgram d)
abbrev Input_caiChenPhysicalMissUpdateProgram {Context : Type}
    (contextEncoding : BitEncoding Context)
    (d : ℕ) :=
  prodBitEncoding
    (prodBitEncoding contextEncoding (Request d))
    (Cache d)
abbrev Query_caiChenPhysicalMissUpdateProgram (d : ℕ) :=
  prodBitEncoding
    (optionBitEncoding (Row_caiChenPhysicalMissUpdateProgram d))
    (optionBitEncoding (Row_caiChenPhysicalMissUpdateProgram d))
abbrev Expansion (d : ℕ) :=
  prodBitEncoding (Query_caiChenPhysicalMissUpdateProgram d)
    (prodBitEncoding (Row_caiChenPhysicalMissUpdateProgram d) (Row_caiChenPhysicalMissUpdateProgram d))
abbrev Output_caiChenPhysicalMissUpdateProgram (d : ℕ) :=
  prodBitEncoding (Expansion d) (Cache d)

/-- Select the current cache level, expand its missed prefix type,
and insert the printed union row back into the full physical cache.
The machine is total on arbitrary encoded inputs; semantic correctness
uses the explicit miss and child-row hypotheses below. -/
noncomputable def physicalMissUpdateProgram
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
        (prodBitEncoding contextEncoding (Row_caiChenPhysicalMissUpdateProgram d))
        (F_caiChenPhysicalMissUpdateProgram d)) (Row_caiChenPhysicalMissUpdateProgram d)) :
    Program
      ((Context ×
          ((List Unit × List (List (Fin d))) ×
            List (Fin d))) ×
        List (List (List (Fin d))))
      (((Option (List (Fin d)) ×
          Option (List (Fin d))) ×
        (List (Fin d) × List (Fin d))) ×
          List (List (List (Fin d))))
      (Input_caiChenPhysicalMissUpdateProgram contextEncoding d) (Output_caiChenPhysicalMissUpdateProgram d) := by
  let In := Input_caiChenPhysicalMissUpdateProgram contextEncoding d
  let contextRequest : Program _
      (Context ×
        ((List Unit × List (List (Fin d))) ×
          List (Fin d)))
      In
      (prodBitEncoding contextEncoding
        (Request d)) :=
    projectFirst
      (prodBitEncoding contextEncoding
        (Request d)) (Cache d)
  let request : Program _
      ((List Unit × List (List (Fin d))) ×
        List (Fin d))
      In (Request d) :=
    (projectSecond contextEncoding
      (Request d)).comp contextRequest
  let pre : Program _ (List (Fin d))
      In (Row_caiChenPhysicalMissUpdateProgram d) :=
    (projectSecond (State_caiChenPhysicalMissUpdateProgram d) (Row_caiChenPhysicalMissUpdateProgram d)).comp
      request
  let cache : Program _
      (List (List (List (Fin d))))
      In (Cache d) :=
    projectSecond
      (prodBitEncoding contextEncoding
        (Request d)) (Cache d)
  let length : Program _ ℕ In
      natBitEncoding :=
    (lengthFramedList (F_caiChenPhysicalMissUpdateProgram d)).comp pre
  let oldOption : Program _
      (Option (List (List (Fin d))))
      In (optionBitEncoding (Rows_caiChenPhysicalMissUpdateProgram d)) :=
    (selectOptionalFramedList (Rows_caiChenPhysicalMissUpdateProgram d)).comp
      (length.fanout cache)
  let known : Program _
      (List (List (Fin d))) In (Rows_caiChenPhysicalMissUpdateProgram d) :=
    (optionGetD (Rows_caiChenPhysicalMissUpdateProgram d) []).comp oldOption
  let expansion : Program _
      ((Option (List (Fin d)) ×
          Option (List (Fin d))) ×
        (List (Fin d) × List (Fin d)))
      In (Expansion d) :=
    (typeMissExpansionProgram contextEncoding d
      default operation arity support label
        oracle childProgram).comp
          (contextRequest.fanout known)
  let resultPair : Program _
      (List (Fin d) × List (Fin d))
      In (prodBitEncoding (Row_caiChenPhysicalMissUpdateProgram d) (Row_caiChenPhysicalMissUpdateProgram d)) :=
    (projectSecond (Query_caiChenPhysicalMissUpdateProgram d)
      (prodBitEncoding (Row_caiChenPhysicalMissUpdateProgram d) (Row_caiChenPhysicalMissUpdateProgram d))).comp
        expansion
  let typeRow : Program _
      (List (Fin d)) In (Row_caiChenPhysicalMissUpdateProgram d) :=
    (projectSecond (Row_caiChenPhysicalMissUpdateProgram d) (Row_caiChenPhysicalMissUpdateProgram d)).comp
      resultPair
  let updated : Program _
      (List (List (List (Fin d))))
      In (Cache d) :=
    (insertPhysicalTypeProgram d).comp
      ((length.fanout typeRow).fanout cache)
  exact expansion.fanout updated

/-- The miss update program computes the type miss expansion against the cache entry at the prefix
    length and inserts the expanded type into the cache there. -/
@[simp] theorem physicalMissUpdateProgram_run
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
        (prodBitEncoding contextEncoding (Row_caiChenPhysicalMissUpdateProgram d))
        (F_caiChenPhysicalMissUpdateProgram d)) (Row_caiChenPhysicalMissUpdateProgram d))
    (context : Context)
    (markers : List Unit)
    (rows : List (List (Fin d)))
    (pre : List (Fin d))
    (cache : List (List (List (Fin d)))) :
    (physicalMissUpdateProgram contextEncoding d
      default operation arity support label
        oracle childProgram).run
          ((context, ((markers, rows), pre)),
            cache) =
      let known := cache[pre.length]?.getD []
      let expansion :=
        (typeMissExpansionProgram contextEncoding d
          default operation arity support label
            oracle childProgram).run
              ((context, ((markers, rows), pre)),
                known)
      (expansion,
        (insertPhysicalTypeProgram d).run
          ((pre.length, expansion.2.2), cache)) := by
  simp [physicalMissUpdateProgram]

end SymPlGH.Problem.CaiChen
