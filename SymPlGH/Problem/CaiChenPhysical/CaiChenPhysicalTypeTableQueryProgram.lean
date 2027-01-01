module

public import SymPlGH.Problem.CaiChenPhysical.CaiChenPhysicalTypeCacheCompleteness
public import SymPlGH.Problem.CaiChen.CaiChenLabelCacheQueryProgram
public import SymPlGH.Complexity.Structured.FramedListLength
public import SymPlGH.Complexity.Structured.FramedListSelect

/-!
# Source-paid lookup in a completed physical type table

The input contains a public context, a supported complete tuple row,
its requested prefix, and the entire physical cache. The program
selects the prefix-length level from the encoded outer cache, asks
the supplied costed label oracle, and scans that level for the exact
type row. Completeness is conditional on explicit root and closure
hypotheses for the physical cache.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Complexity.Structured
open SymPlGH.Complexity

abbrev F_caiChenPhysicalTypeTableQueryProgram (d : ℕ) := finBitEncoding d
abbrev Row_caiChenPhysicalTypeTableQueryProgram (d : ℕ) :=
  listBitEncoding (F_caiChenPhysicalTypeTableQueryProgram d)
abbrev Rows_caiChenPhysicalTypeTableQueryProgram (d : ℕ) :=
  listBitEncoding (Row_caiChenPhysicalTypeTableQueryProgram d)
abbrev CaiChenPhysicalTypeTableQueryProgram.Cache (d : ℕ) :=
  listBitEncoding (Rows_caiChenPhysicalTypeTableQueryProgram d)
open CaiChenPhysicalTypeTableQueryProgram
abbrev Pair_caiChenPhysicalTypeTableQueryProgram {Context : Type}
    (contextEncoding : BitEncoding Context)
    (d : ℕ) :=
  prodBitEncoding contextEncoding (Row_caiChenPhysicalTypeTableQueryProgram d)
abbrev CaiChenPhysicalTypeTableQueryProgram.Request (d : ℕ) :=
  prodBitEncoding (Row_caiChenPhysicalTypeTableQueryProgram d) (Cache d)
abbrev Input_caiChenPhysicalTypeTableQueryProgram {Context : Type}
    (contextEncoding : BitEncoding Context)
    (d : ℕ) :=
  prodBitEncoding (Pair_caiChenPhysicalTypeTableQueryProgram contextEncoding d)
    (Request d)

/-- Select the physical prefix-length level and query it with the
supplied costed class-label program. The machine is total for
out-of-range levels and unsupported complete tuples. -/
noncomputable def physicalTypeTableQueryProgram
    {Context : Type}
    (contextEncoding : BitEncoding Context)
    (d : ℕ) (default : Fin d)
    (arity : Context → ℕ)
    (support : (context : Context) →
      (Fin (arity context) → Fin d) → Prop)
    (label : (context : Context) →
      (Fin (arity context) → Fin d) → Fin d)
    (oracle : CostedClassLabelOracle
      Context contextEncoding d arity support label) :
    Program
      ((Context × List (Fin d)) ×
        (List (Fin d) ×
          List (List (List (Fin d)))))
      (Option (List (Fin d)))
      (Input_caiChenPhysicalTypeTableQueryProgram contextEncoding d)
      (optionBitEncoding (Row_caiChenPhysicalTypeTableQueryProgram d)) := by
  let In := Input_caiChenPhysicalTypeTableQueryProgram contextEncoding d
  let pair : Program _
      (Context × List (Fin d))
      In (Pair_caiChenPhysicalTypeTableQueryProgram contextEncoding d) :=
    projectFirst (Pair_caiChenPhysicalTypeTableQueryProgram contextEncoding d)
      (Request d)
  let request : Program _
      (List (Fin d) ×
        List (List (List (Fin d))))
      In (Request d) :=
    projectSecond (Pair_caiChenPhysicalTypeTableQueryProgram contextEncoding d)
      (Request d)
  let pre : Program _ (List (Fin d))
      In (Row_caiChenPhysicalTypeTableQueryProgram d) :=
    (projectFirst (Row_caiChenPhysicalTypeTableQueryProgram d) (Cache d)).comp
      request
  let cache : Program _
      (List (List (List (Fin d))))
      In (Cache d) :=
    (projectSecond (Row_caiChenPhysicalTypeTableQueryProgram d) (Cache d)).comp
      request
  let length : Program _ ℕ In
      natBitEncoding :=
    (lengthFramedList (F_caiChenPhysicalTypeTableQueryProgram d)).comp pre
  let levelOption : Program _
      (Option (List (List (Fin d))))
      In (optionBitEncoding (Rows_caiChenPhysicalTypeTableQueryProgram d)) :=
    (selectOptionalFramedList (Rows_caiChenPhysicalTypeTableQueryProgram d)).comp
      (length.fanout cache)
  let level : Program _
      (List (List (Fin d))) In (Rows_caiChenPhysicalTypeTableQueryProgram d) :=
    (optionGetD (Rows_caiChenPhysicalTypeTableQueryProgram d) []).comp levelOption
  exact
    (labelCacheQueryProgram contextEncoding d
      default arity support label oracle).comp
        (pair.fanout level)

/-- The table query program looks up the type of a prefix in a completed type table. -/
@[simp] theorem physicalTypeTableQueryProgram_run
    {Context : Type}
    (contextEncoding : BitEncoding Context)
    (d : ℕ) (default : Fin d)
    (arity : Context → ℕ)
    (support : (context : Context) →
      (Fin (arity context) → Fin d) → Prop)
    (label : (context : Context) →
      (Fin (arity context) → Fin d) → Fin d)
    (oracle : CostedClassLabelOracle
      Context contextEncoding d arity support label)
    (context : Context)
    (tupleRow pre : List (Fin d))
    (cache : List (List (List (Fin d)))) :
    (physicalTypeTableQueryProgram
      contextEncoding d default arity support
        label oracle).run
          ((context, tupleRow), (pre, cache)) =
      (labelCacheQueryProgram contextEncoding d
        default arity support label oracle).run
          ((context, tupleRow),
            cache[pre.length]?.getD []) := by
  simp [physicalTypeTableQueryProgram]

/-- A complete faithful physical cache supplies an exact source-paid
type-table lookup on every supported prefix. The label oracle and
Type Partition remain explicit resources. -/
theorem physicalTypeTableQueryProgram_exact
    {Context : Type}
    (contextEncoding : BitEncoding Context)
    (d : ℕ) (default : Fin d)
    (arity : Context → ℕ)
    (support : (context : Context) →
      (Fin (arity context) → Fin d) → Prop)
    (label : (context : Context) →
      (Fin (arity context) → Fin d) → Fin d)
    (oracle : CostedClassLabelOracle
      Context contextEncoding d arity support label)
    (context : Context)
    (hpartition : IsPrefixTypePartition
      (support context) (label context))
    (cache : List (List (List (Fin d))))
    (hcache : IsFaithfulPhysicalTypeCache
      (support context) (label context) cache)
    (hclosed : IsSuccessorClosedTypeList
      (support context) (label context)
        (physicalKnownTypes cache))
    (hroot :
      physicalKnownTypes cache
        ⟨0, Nat.zero_lt_succ
          (arity context)⟩ =
        levelTypes (support context)
          (label context) 0)
    (pre : List (Fin d))
    (hpreLength : pre.length ≤ arity context)
    (tuple : Fin (arity context) → Fin d)
    (hsupport : support context tuple)
    (hprefix : (List.ofFn tuple).take
      pre.length = pre) :
    ∃ row : List (Fin d),
      (physicalTypeTableQueryProgram
        contextEncoding d default arity support
          label oracle).run
            ((context, List.ofFn tuple),
              (pre, cache)) = some row ∧
      row.toFinset = prefixType
        (support context) (label context)
          pre := by
  obtain ⟨row, hlookup, hrowType⟩ :=
    physicalCache_lookup_prefixType
      (support context) (label context)
      hpartition cache hcache hclosed hroot
      pre hpreLength tuple hsupport hprefix
  refine ⟨row, ?_, hrowType⟩
  rw [physicalTypeTableQueryProgram_run,
    labelCacheQueryProgram_supported
      contextEncoding d default arity support
        label oracle context tuple hsupport
          (cache[pre.length]?.getD [])]
  exact hlookup

end SymPlGH.Problem.CaiChen
