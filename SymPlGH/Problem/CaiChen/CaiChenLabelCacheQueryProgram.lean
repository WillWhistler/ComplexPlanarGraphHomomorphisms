module

public import SymPlGH.Problem.CaiChen.CaiChenBoundedLabelProgram
public import SymPlGH.Problem.CaiChen.CaiChenTypeCacheProgram
public import SymPlGH.Complexity.Structured.Option

/-!
# Costed row-class label query and type-cache lookup

Given a complete physical row, the supplied uniform class-label
program computes its numeric label. A fixed finite table checks the
label against the domain, then the source-paid cache scanner finds a
stored type containing it. An out-of-range answer defaults only on
malformed or unsupported inputs; correctness on supported complete
tuples uses the oracle's explicit contract.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH.Complexity.Structured
open SymPlGH.Complexity

abbrev Row_caiChenLabelCacheQueryProgram (d : ℕ) :=
  listBitEncoding (finBitEncoding d)
abbrev Rows_caiChenLabelCacheQueryProgram (d : ℕ) :=
  listBitEncoding (Row_caiChenLabelCacheQueryProgram d)

/-- Ask the supplied costed label oracle about a complete row and
look for a physical cached type containing the resulting class.
The output is optional; an unknown label is a cache miss. -/
noncomputable def labelCacheQueryProgram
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
        List (List (Fin d)))
      (Option (List (Fin d)))
      (prodBitEncoding
        (prodBitEncoding contextEncoding (Row_caiChenLabelCacheQueryProgram d))
        (Rows_caiChenLabelCacheQueryProgram d))
      (optionBitEncoding (Row_caiChenLabelCacheQueryProgram d)) := by
  let Pair := prodBitEncoding contextEncoding (Row_caiChenLabelCacheQueryProgram d)
  let In := prodBitEncoding Pair (Rows_caiChenLabelCacheQueryProgram d)
  let queryInput : Program _
      (Context × List (Fin d)) In Pair :=
    projectFirst Pair (Rows_caiChenLabelCacheQueryProgram d)
  let known : Program _
      (List (List (Fin d))) In (Rows_caiChenLabelCacheQueryProgram d) :=
    projectSecond Pair (Rows_caiChenLabelCacheQueryProgram d)
  let numeric : Program _ ℕ In natBitEncoding :=
    oracle.program.comp queryInput
  let classId : Program _ (Fin d) In
      (finBitEncoding d) :=
    ((optionGetD (finBitEncoding d) default).comp
      (boundedLabelProgram d)).comp numeric
  exact (firstCachedTypeProgram d).comp
    (classId.fanout known)

/-- The label cache query program looks up among the known types the first match of the bounded
    oracle label of the row, with the default label when the oracle gives none. -/
@[simp] theorem labelCacheQueryProgram_run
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
    (context : Context) (row : List (Fin d))
    (known : List (List (Fin d))) :
    (labelCacheQueryProgram contextEncoding d default
      arity support label oracle).run
        ((context, row), known) =
      (firstCachedTypeProgram d).run
        (((boundedLabelProgram d).run
          (oracle.program.run (context, row))).getD
            default, known) := by
  simp [labelCacheQueryProgram]

/-- For a supported complete tuple, numeric label checking preserves
its semantic class. Every machine call here is charged to the
physical context, tuple row, cache and supplied oracle program. -/
theorem labelCacheQueryProgram_supported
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
    (tuple : Fin (arity context) → Fin d)
    (hsupport : support context tuple)
    (known : List (List (Fin d))) :
    (labelCacheQueryProgram contextEncoding d default
      arity support label oracle).run
        ((context, List.ofFn tuple), known) =
      (firstCachedTypeProgram d).run
        (label context tuple, known) := by
  rw [labelCacheQueryProgram_run,
    oracle.correct context tuple hsupport,
    boundedLabelProgram_of_fin]
  rfl

/-- Under Type Partition and a faithful cache, a returned physical
type row is exactly the queried supported prefix's class set. This
is the cache-hit branch of the costed row-class split. -/
theorem labelCacheQueryProgram_hit_exact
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
    (pre : List (Fin d))
    (tuple : Fin (arity context) → Fin d)
    (hsupport : support context tuple)
    (hprefix :
      (List.ofFn tuple).take pre.length = pre)
    (known : List (List (Fin d)))
    (hfaithful : ∀ cached ∈ known,
      ∃ cachedPre : List (Fin d),
        cachedPre.length = pre.length ∧
          cached.toFinset = prefixType
            (support context) (label context)
              cachedPre)
    (cached : List (Fin d))
    (hquery :
      (labelCacheQueryProgram contextEncoding d
        default arity support label oracle).run
          ((context, List.ofFn tuple), known) =
            some cached) :
    cached.toFinset = prefixType
      (support context) (label context) pre := by
  rw [labelCacheQueryProgram_supported
    contextEncoding d default arity support
      label oracle context tuple hsupport known]
    at hquery
  exact firstCachedTypeProgram_correct_of_partition
    (support context) (label context)
    hpartition pre tuple hsupport hprefix
    known hfaithful cached hquery

end SymPlGH.Problem.CaiChen
