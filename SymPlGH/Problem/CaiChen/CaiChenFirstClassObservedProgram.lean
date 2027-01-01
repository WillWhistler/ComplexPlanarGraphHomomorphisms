module

public import SymPlGH.Problem.CaiChen.CaiChenFirstClassColourProgram
public import SymPlGH.Complexity.Structured.RetainedFramedFilter
public import SymPlGH.Complexity.Structured.FramedListSingleton

/-!
# Source-paid first-coordinate colours of one class fibre

Enumerate only colours observed in the support frame at coordinate
zero, then test the chosen class in each completed prefix type. The
fixed class identifier, source frame, context and cache are retained
physical inputs to every costed test.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Core
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

abbrev F_caiChenFirstClassObservedProgram (d : ℕ) := finBitEncoding d
abbrev Row_caiChenFirstClassObservedProgram (d : ℕ) := listBitEncoding (F_caiChenFirstClassObservedProgram d)
abbrev Rows_caiChenFirstClassObservedProgram (d : ℕ) := listBitEncoding (Row_caiChenFirstClassObservedProgram d)
abbrev CaiChenFirstClassObservedProgram.Cache (d : ℕ) := listBitEncoding (Rows_caiChenFirstClassObservedProgram d)
open CaiChenFirstClassObservedProgram
abbrev Markers_caiChenFirstClassObservedProgram := listBitEncoding unitBitEncoding
abbrev State_caiChenFirstClassObservedProgram (d : ℕ) :=
  prodBitEncoding Markers_caiChenFirstClassObservedProgram (Rows_caiChenFirstClassObservedProgram d)
abbrev CaiChenFirstClassObservedProgram.StateCache (d : ℕ) :=
  prodBitEncoding (State_caiChenFirstClassObservedProgram d) (Cache d)
abbrev CaiChenFirstClassObservedProgram.ContextState {Context : Type}
    (contextEncoding : BitEncoding Context)
    (d : ℕ) :=
  prodBitEncoding contextEncoding (StateCache d)
abbrev Input_caiChenFirstClassObservedProgram {Context : Type}
    (contextEncoding : BitEncoding Context)
    (d : ℕ) :=
  prodBitEncoding (ContextState contextEncoding d)
    (F_caiChenFirstClassObservedProgram d)
abbrev CaiChenFirstClassObservedProgram.QueryInput {Context : Type}
    (contextEncoding : BitEncoding Context)
    (d : ℕ) :=
  prodBitEncoding
    (prodBitEncoding contextEncoding
      (prodBitEncoding (State_caiChenFirstClassObservedProgram d) (Row_caiChenFirstClassObservedProgram d)))
    (Cache d)

/-- Print exactly the observed first-coordinate support colours
whose completed physical prefix type contains the selected class. -/
noncomputable def firstClassObservedProgram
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
      Context contextEncoding d arity support label) :
    Program
      ((Context ×
          ((List Unit × List (List (Fin d))) ×
            List (List (List (Fin d))))) ×
        Fin d)
      (List (Fin d))
      (Input_caiChenFirstClassObservedProgram contextEncoding d) (Row_caiChenFirstClassObservedProgram d) := by
  let In := Input_caiChenFirstClassObservedProgram contextEncoding d
  let CS := ContextState contextEncoding d
  let S := State_caiChenFirstClassObservedProgram d
  let SC := StateCache d
  let Fd := F_caiChenFirstClassObservedProgram d
  let entry := prodBitEncoding In Fd
  let retained : Program _
      ((Context ×
          ((List Unit × List (List (Fin d))) ×
            List (List (List (Fin d))))) × Fin d)
      entry In := projectFirst In Fd
  let colour : Program _ (Fin d) entry Fd :=
    projectSecond In Fd
  let contextState : Program _
      (Context ×
        ((List Unit × List (List (Fin d))) ×
          List (List (List (Fin d)))))
      In CS := projectFirst CS Fd
  let classId : Program _ (Fin d) In Fd :=
    projectSecond CS Fd
  let context : Program _ Context In
      contextEncoding :=
    (projectFirst contextEncoding SC).comp
      contextState
  let stateCache : Program _
      ((List Unit × List (List (Fin d))) ×
        List (List (List (Fin d))))
      In SC :=
    (projectSecond contextEncoding SC).comp
      contextState
  let state : Program _
      (List Unit × List (List (Fin d)))
      In S :=
    (projectFirst S (Cache d)).comp stateCache
  let cache : Program _
      (List (List (List (Fin d))))
      In (Cache d) :=
    (projectSecond S (Cache d)).comp stateCache
  let rows : Program _
      (List (List (Fin d))) In (Rows_caiChenFirstClassObservedProgram d) :=
    (projectSecond Markers_caiChenFirstClassObservedProgram (Rows_caiChenFirstClassObservedProgram d)).comp state
  let zero : Program _ ℕ In natBitEncoding :=
    constant In natBitEncoding 0
  let observed : Program _ (List (Fin d))
      In (Row_caiChenFirstClassObservedProgram d) :=
    (frameNextValuesProgram d).comp
      (zero.fanout rows)
  let clientContext : Program _ Context entry
      contextEncoding := context.comp retained
  let clientState : Program _
      (List Unit × List (List (Fin d)))
      entry S := state.comp retained
  let clientCache : Program _
      (List (List (List (Fin d))))
      entry (Cache d) := cache.comp retained
  let clientClassId : Program _ (Fin d)
      entry Fd := classId.comp retained
  let singleton : Program _ (List (Fin d))
      entry (Row_caiChenFirstClassObservedProgram d) :=
    (singletonFramedList Fd).comp colour
  let request : Program _
      ((Context ×
          ((List Unit × List (List (Fin d))) ×
            List (Fin d))) ×
        List (List (List (Fin d))))
      entry
      (QueryInput contextEncoding d) :=
    ((clientContext.fanout
      (clientState.fanout singleton)).fanout
        clientCache)
  let predicate : Program _ Bool entry
      boolBitEncoding :=
    (classIdInCompletedPrefixProgram
      contextEncoding d default operation
      arity support label oracle).comp
        (request.fanout clientClassId)
  exact retainedFramedFilter In Fd observed predicate

/-- The first observed class program finds the first observed class. -/
@[simp] theorem firstClassObservedProgram_run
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
    (cache : List (List (List (Fin d))))
    (classId : Fin d) :
    (firstClassObservedProgram contextEncoding d
      default operation arity support label
        oracle).run
          ((context, ((markers, rows), cache)),
            classId) =
      ((frameNextValuesProgram d).run
        (0, rows)).filter fun colour =>
          (classIdInCompletedPrefixProgram
            contextEncoding d default operation
            arity support label oracle).run
              (((context, ((markers, rows),
                [colour])), cache), classId) := by
  simp [firstClassObservedProgram]

/-- The physical observed-colour list is exactly the first-coordinate
projection of the chosen class fibre. All tests use the supplied
costed label oracle and completed faithful cache. -/
theorem firstClassObservedProgram_exact
    {Context : Type}
    (contextEncoding : BitEncoding Context)
    (d : ℕ) (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (hmalTsev : IsMalTsev operation)
    (arity : Context → ℕ)
    (support : (context : Context) →
      (Fin (arity context) → Fin d) → Prop)
    (label : (context : Context) →
      (Fin (arity context) → Fin d) → Fin d)
    (oracle : CostedClassLabelOracle
      Context contextEncoding d arity support label)
    (context : Context)
    (hpositive : 0 < arity context)
    (hpreserves : PreservesRelation operation
      (support context))
    (hpartition : IsPrefixTypePartition
      (support context) (label context))
    (markers : List Unit)
    (hlen : markers.length = arity context)
    (rows : List (List (Fin d)))
    (hrows : ∀ row ∈ rows,
      row.length = arity context)
    (hframe : MalTsevFrame (support context)
      (fun tuple => List.ofFn tuple ∈ rows))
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
    (classId colour : Fin d) :
    colour ∈
      (firstClassObservedProgram contextEncoding d
        default operation arity support label
          oracle).run
            ((context, ((markers, rows), cache)),
              classId) ↔
      ∃ tuple : Fin (arity context) → Fin d,
        LabelledClassFiber (support context)
          (label context) classId tuple ∧
          tuple ⟨0, hpositive⟩ = colour := by
  rw [firstClassObservedProgram_run]
  constructor
  · intro hmember
    obtain ⟨hobserved, hkeep⟩ :=
      List.mem_filter.mp hmember
    obtain ⟨target, htarget, hcolour⟩ :=
      (frameNextValuesProgram_exact_of_rawFrame
        default (support context) rows hrows
        hframe ⟨0, hpositive⟩ colour).1
          hobserved
    exact (classIdInCompletedFirstPrefixProgram_eq_true_iff
      contextEncoding d default operation
      hmalTsev arity support label oracle
      context hpositive hpreserves hpartition
      markers hlen rows hrows hframe cache
      hcache hclosed hroot colour classId
      target htarget hcolour).1 hkeep
  · intro hmember
    obtain ⟨target, ⟨htarget, hlabel⟩,
      hcolour⟩ := hmember
    have hobserved : colour ∈
        (frameNextValuesProgram d).run
          (0, rows) :=
      (frameNextValuesProgram_exact_of_rawFrame
        default (support context) rows hrows
        hframe ⟨0, hpositive⟩ colour).2
          ⟨target, htarget, hcolour⟩
    have hkeep :
        (classIdInCompletedPrefixProgram
          contextEncoding d default operation
          arity support label oracle).run
            (((context, ((markers, rows),
              [colour])), cache), classId) =
                true :=
      (classIdInCompletedFirstPrefixProgram_eq_true_iff
        contextEncoding d default operation
        hmalTsev arity support label oracle
        context hpositive hpreserves hpartition
        markers hlen rows hrows hframe cache
        hcache hclosed hroot colour classId
        target htarget hcolour).2
          ⟨target, ⟨htarget, hlabel⟩,
            hcolour⟩
    exact List.mem_filter.mpr
      ⟨hobserved, hkeep⟩

/-- The physical scan returns at most one copy of each domain colour,
so its output has length at most the fixed domain size. -/
theorem firstClassObservedProgram_bound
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
    (cache : List (List (List (Fin d))))
    (classId : Fin d) :
    let colours :=
      (firstClassObservedProgram contextEncoding d
        default operation arity support label
          oracle).run
            ((context, ((markers, rows), cache)),
              classId)
    colours.Nodup ∧ colours.length ≤ d := by
  have hsource :
      ((frameNextValuesProgram d).run
        (0, rows)).Nodup := by
    exact dedupFramedList_run_nodup
      (finBitEncoding d) _
  rw [firstClassObservedProgram_run]
  have hfiltered := hsource.filter (fun colour =>
    (classIdInCompletedPrefixProgram
      contextEncoding d default operation
      arity support label oracle).run
        (((context, ((markers, rows),
          [colour])), cache), classId))
  exact ⟨hfiltered,
    by simpa using hfiltered.length_le_card⟩

end SymPlGH.Problem.CaiChen
