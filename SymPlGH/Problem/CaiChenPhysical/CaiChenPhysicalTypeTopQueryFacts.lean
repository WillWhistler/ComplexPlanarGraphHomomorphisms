module

public import SymPlGH.Problem.CaiChenPhysical.CaiChenPhysicalTypeEnteredSemantics

/-!
# Exact correspondence of physical type-search queries

The completed-cache query and the earlier prefix-cache query read
the same physical extension, label, and selected cache level. This
identity lets the controller's hit/miss tag feed the supplied-frame
exactness and freshness lemmas without changing the oracle interface.
A nonempty semantic prefix also guarantees the extension component
is an actual full row under the supplied Mal'tsev frame.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Core

/-- The completed-cache query is literally the prefix-cache query
on the physically selected cache level. -/
theorem completedPrefixTypeQueryProgram_eq_prefixCacheQueryProgram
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
    (context : Context)
    (markers : List Unit)
    (rows : List (List (Fin d)))
    (pre : List (Fin d))
    (cache : List (List (List (Fin d)))) :
    (completedPrefixTypeQueryProgram
      contextEncoding d default operation
      arity support label oracle).run
        ((context, ((markers, rows), pre)),
          cache) =
      (prefixCacheQueryProgram
        contextEncoding d default operation
        arity support label oracle).run
          ((context, ((markers, rows), pre)),
            cache[pre.length]?.getD []) := by
  simp only [completedPrefixTypeQueryProgram_run,
    physicalTypeTableQueryProgram_run,
    prefixCacheQueryProgram_run]

/-- A nonempty supported prefix obtains a full physical extension
from the supplied Mal'tsev frame, independent of the current cache
contents. -/
theorem completedPrefixTypeQueryProgram_extension_of_nonempty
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
    (context : Context)
    (hpreserves : SymPlGH.PreservesRelation
      operation (support context))
    (markers : List Unit)
    (hlen : markers.length = arity context)
    (rows : List (List (Fin d)))
    (hrows : ∀ row ∈ rows,
      row.length = arity context)
    (hframe : MalTsevFrame
      (support context)
      (fun tuple => List.ofFn tuple ∈ rows))
    (pre : List (Fin d))
    (hnonempty :
      (prefixType (support context)
        (label context) pre).Nonempty)
    (cache : List (List (List (Fin d)))) :
    ∃ fullRow : List (Fin d),
      ((completedPrefixTypeQueryProgram
        contextEncoding d default operation
        arity support label oracle).run
          ((context, ((markers, rows), pre)),
            cache)).1 = some fullRow := by
  obtain ⟨classId, hclass⟩ :=
    hnonempty
  obtain ⟨target, hsupported,
    hpre, _⟩ :=
    (mem_prefixType_iff
      (support context) (label context)
      pre classId).1 hclass
  obtain ⟨fullRow, hfullRow⟩ :=
    prefixExtensionProgram_complete
      default operation hmalTsev
      (support context) hpreserves markers
      hlen rows hrows hframe pre target
      hsupported hpre
  refine ⟨fullRow, ?_⟩
  rw [completedPrefixTypeQueryProgram_run]
  exact hfullRow

/-- If a supported prefix gives a cache hit, the completed query
contains both a full source-frame extension and that hit row. -/
theorem completedPrefixTypeQueryProgram_pair_of_hit_nonempty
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
    (context : Context)
    (hpreserves : SymPlGH.PreservesRelation
      operation (support context))
    (markers : List Unit)
    (hlen : markers.length = arity context)
    (rows : List (List (Fin d)))
    (hrows : ∀ row ∈ rows,
      row.length = arity context)
    (hframe : MalTsevFrame
      (support context)
      (fun tuple => List.ofFn tuple ∈ rows))
    (pre : List (Fin d))
    (hnonempty :
      (prefixType (support context)
        (label context) pre).Nonempty)
    (cache : List (List (List (Fin d))))
    (typeRow : List (Fin d))
    (hquery :
      ((completedPrefixTypeQueryProgram
        contextEncoding d default operation
        arity support label oracle).run
          ((context, ((markers, rows), pre)),
            cache)).2 = some typeRow) :
    ∃ fullRow : List (Fin d),
      (completedPrefixTypeQueryProgram
        contextEncoding d default operation
        arity support label oracle).run
          ((context, ((markers, rows), pre)),
            cache) =
              (some fullRow, some typeRow) := by
  obtain ⟨fullRow, hfullRow⟩ :=
    completedPrefixTypeQueryProgram_extension_of_nonempty
      contextEncoding d default operation
      hmalTsev arity support label oracle
      context hpreserves markers hlen rows
      hrows hframe pre hnonempty cache
  exact ⟨fullRow, Prod.ext hfullRow hquery⟩

/-- A false controller hit tag is exactly a source-paid
prefix-cache miss at the selected physical cache level. -/
theorem physicalTypeStackTopQueryProgram_miss_iff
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
    (context : Context)
    (markers : List Unit)
    (rows : List (List (Fin d)))
    (frame : PhysicalTypeStackFrame d)
    (rest : List (PhysicalTypeStackFrame d))
    (cache : List (List (List (Fin d)))) :
    ((physicalTypeStackTopQueryProgram
      contextEncoding d default operation
      arity support label oracle).run
        ((context,
            ((markers, rows),
              frame :: rest)), cache)).2.1 =
                false ↔
    ((prefixCacheQueryProgram
      contextEncoding d default operation
      arity support label oracle).run
        ((context,
            ((markers, rows), frame.2.1)),
          cache[frame.2.1.length]?.getD [])).2 =
            none := by
  rw [physicalTypeStackTopQueryProgram_run]
  simp only [List.head?_cons, Option.map_some,
    Option.getD_some,
    physicalTypeQueryBranchProgram_run,
    completedPrefixTypeQueryProgram_eq_prefixCacheQueryProgram]
  cases h :
    ((prefixCacheQueryProgram
      contextEncoding d default operation
      arity support label oracle).run
        ((context,
            ((markers, rows), frame.2.1)),
          cache[frame.2.1.length]?.getD [])).2 with
  | none => simp
  | some row => simp

end SymPlGH.Problem.CaiChen
