module

public import SymPlGH.Problem.CaiChenClass.CaiChenClassExtensionStepSemantic
public import SymPlGH.Complexity.Structured.RetainedFramedFilter
public import SymPlGH.Complexity.Structured.FramedListAppend
public import SymPlGH.Complexity.Structured.FramedListLength
public import SymPlGH.Complexity.Structured.FramedListSelect

/-!
# A source-paid next child retaining a selected class

The input carries a supported complete target row, its current
physical prefix, the full source frame, completed type cache and
class identifier. The program scans the pinned frame's next values,
keeps those whose completed child type contains the class, and
returns the first. Its correctness theorem retains all source and
cache hypotheses explicitly.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Core
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

abbrev F_caiChenClassExtensionChildProgram (d : ℕ) := finBitEncoding d
abbrev Row_caiChenClassExtensionChildProgram (d : ℕ) := listBitEncoding (F_caiChenClassExtensionChildProgram d)
abbrev Rows_caiChenClassExtensionChildProgram (d : ℕ) := listBitEncoding (Row_caiChenClassExtensionChildProgram d)
abbrev CaiChenClassExtensionChildProgram.Cache (d : ℕ) := listBitEncoding (Rows_caiChenClassExtensionChildProgram d)
open CaiChenClassExtensionChildProgram
abbrev Markers_caiChenClassExtensionChildProgram := listBitEncoding unitBitEncoding
abbrev State_caiChenClassExtensionChildProgram (d : ℕ) :=
  prodBitEncoding Markers_caiChenClassExtensionChildProgram (Rows_caiChenClassExtensionChildProgram d)
abbrev Base_caiChenClassExtensionChildProgram {Context : Type}
    (contextEncoding : BitEncoding Context)
    (d : ℕ) :=
  prodBitEncoding contextEncoding (State_caiChenClassExtensionChildProgram d)
abbrev CaiChenClassExtensionChildProgram.RowPair (d : ℕ) :=
  prodBitEncoding (Row_caiChenClassExtensionChildProgram d) (Row_caiChenClassExtensionChildProgram d)
abbrev WithRows {Context : Type}
    (contextEncoding : BitEncoding Context)
    (d : ℕ) :=
  prodBitEncoding (Base_caiChenClassExtensionChildProgram contextEncoding d)
    (RowPair d)
abbrev CaiChenClassExtensionChildProgram.WithCache {Context : Type}
    (contextEncoding : BitEncoding Context)
    (d : ℕ) :=
  prodBitEncoding (WithRows contextEncoding d)
    (Cache d)
abbrev Input_caiChenClassExtensionChildProgram {Context : Type}
    (contextEncoding : BitEncoding Context)
    (d : ℕ) :=
  prodBitEncoding (WithCache contextEncoding d)
    (F_caiChenClassExtensionChildProgram d)
abbrev CaiChenClassExtensionChildProgram.QueryInput {Context : Type}
    (contextEncoding : BitEncoding Context)
    (d : ℕ) :=
  prodBitEncoding
    (prodBitEncoding contextEncoding
      (prodBitEncoding (State_caiChenClassExtensionChildProgram d) (Row_caiChenClassExtensionChildProgram d)))
    (Cache d)

private theorem filtered_zero_eq_find?
    {α : Type*} (predicate : α → Bool)
    (entries : List α) :
    (entries.filter predicate)[0]? =
      entries.find? predicate := by
  induction entries with
  | nil => rfl
  | cons entry rest ih =>
      rw [List.filter_cons, List.find?_cons]
      cases h : predicate entry <;>
        simp [ih]

private theorem filteredFirst_of_exists
    {α : Type*} (entries : List α)
    (predicate : α → Bool)
    (good : α → Prop)
    (hexact : ∀ entry ∈ entries,
      predicate entry = true ↔ good entry)
    (hexists : ∃ entry ∈ entries, good entry) :
    ∃ selected : α,
      (entries.filter predicate).head? =
        some selected ∧ selected ∈ entries ∧
          good selected := by
  obtain ⟨entry, hentry, hgood⟩ := hexists
  have hfiltered : entry ∈ entries.filter
      predicate :=
    List.mem_filter.mpr
      ⟨hentry, (hexact entry hentry).2 hgood⟩
  have hnonempty : entries.filter predicate ≠ [] :=
    List.ne_nil_of_mem hfiltered
  cases hselected : (entries.filter predicate).head? with
  | none =>
      exact False.elim
        (hnonempty
          (List.head?_eq_none_iff.mp hselected))
  | some selected =>
      have hselectedMem : selected ∈
          entries.filter predicate :=
        List.mem_of_mem_head?
          (by simpa [Option.mem_def] using
            hselected)
      obtain ⟨hentries, hpredicate⟩ :=
        List.mem_filter.mp hselectedMem
      exact ⟨selected, rfl, hentries,
        (hexact selected hentries).1 hpredicate⟩

/-- Source-paid first child whose exact completed prefix type
contains the chosen class. A malformed input may return none. -/
noncomputable def classExtensionNextChildProgram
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
      (((((Context ×
          (List Unit × List (List (Fin d)))) ×
        (List (Fin d) × List (Fin d))) ×
        List (List (List (Fin d)))) × Fin d))
      (Option (Fin d))
      (Input_caiChenClassExtensionChildProgram contextEncoding d)
      (optionBitEncoding (F_caiChenClassExtensionChildProgram d)) := by
  let In := Input_caiChenClassExtensionChildProgram contextEncoding d
  let WC := WithCache contextEncoding d
  let WR := WithRows contextEncoding d
  let B := Base_caiChenClassExtensionChildProgram contextEncoding d
  let RP := RowPair d
  let S := State_caiChenClassExtensionChildProgram d
  let Fd := F_caiChenClassExtensionChildProgram d
  let Entry := prodBitEncoding In Fd
  let withCache : Program _
      (((Context ×
          (List Unit × List (List (Fin d)))) ×
        (List (Fin d) × List (Fin d))) ×
        List (List (List (Fin d))))
      In WC := projectFirst WC Fd
  let classId : Program _ (Fin d) In Fd :=
    projectSecond WC Fd
  let withRows : Program _
      ((Context ×
          (List Unit × List (List (Fin d)))) ×
        (List (Fin d) × List (Fin d)))
      In WR := (projectFirst WR (Cache d)).comp
        withCache
  let cache : Program _
      (List (List (List (Fin d))))
      In (Cache d) :=
    (projectSecond WR (Cache d)).comp withCache
  let base : Program _
      (Context ×
        (List Unit × List (List (Fin d))))
      In B := (projectFirst B RP).comp withRows
  let rowPair : Program _
      (List (Fin d) × List (Fin d))
      In RP := (projectSecond B RP).comp withRows
  let context : Program _ Context In
      contextEncoding :=
    (projectFirst contextEncoding S).comp base
  let source : Program _
      (List Unit × List (List (Fin d)))
      In S := (projectSecond contextEncoding S).comp
        base
  let target : Program _ (List (Fin d))
      In (Row_caiChenClassExtensionChildProgram d) :=
    (projectFirst (Row_caiChenClassExtensionChildProgram d) (Row_caiChenClassExtensionChildProgram d)).comp rowPair
  let pre : Program _ (List (Fin d))
      In (Row_caiChenClassExtensionChildProgram d) :=
    (projectSecond (Row_caiChenClassExtensionChildProgram d) (Row_caiChenClassExtensionChildProgram d)).comp
      rowPair
  let length : Program _ ℕ In natBitEncoding :=
    (lengthFramedList Fd).comp pre
  let nextValues : Program _ (List (Fin d))
      In (Row_caiChenClassExtensionChildProgram d) :=
    (pinnedFrameNextValuesProgram d default
      operation).comp
        (source.fanout (length.fanout target))
  let retained : Program _
      (((((Context ×
          (List Unit × List (List (Fin d)))) ×
        (List (Fin d) × List (Fin d))) ×
        List (List (List (Fin d)))) × Fin d))
      Entry In := projectFirst In Fd
  let colour : Program _ (Fin d)
      Entry Fd := projectSecond In Fd
  let singleton : Program _ (List (Fin d))
      Entry (Row_caiChenClassExtensionChildProgram d) :=
    (singletonFramedList Fd).comp colour
  let childPrefix : Program _ (List (Fin d))
      Entry (Row_caiChenClassExtensionChildProgram d) :=
    (appendFramedList Fd).comp
      ((pre.comp retained).fanout singleton)
  let request : Program _
      ((Context ×
          ((List Unit × List (List (Fin d))) ×
            List (Fin d))) ×
        List (List (List (Fin d))))
      Entry (QueryInput contextEncoding d) :=
    (((context.comp retained).fanout
      ((source.comp retained).fanout
        childPrefix)).fanout
          (cache.comp retained))
  let predicate : Program _ Bool Entry
      boolBitEncoding :=
    (classIdInCompletedPrefixProgram
      contextEncoding d default operation
      arity support label oracle).comp
        (request.fanout (classId.comp retained))
  let eligible : Program _ (List (Fin d))
      In (Row_caiChenClassExtensionChildProgram d) :=
    retainedFramedFilter In Fd nextValues predicate
  let zero : Program _ ℕ In natBitEncoding :=
    constant In natBitEncoding 0
  exact (selectOptionalFramedList Fd).comp
    (zero.fanout eligible)

/-- The next child is the first next pinned frame value whose extension of `pre` contains the class
    `classId`, if there is one. -/
@[simp] theorem classExtensionNextChildProgram_run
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
    (target pre : List (Fin d))
    (cache : List (List (List (Fin d))))
    (classId : Fin d) :
    (classExtensionNextChildProgram
      contextEncoding d default operation
      arity support label oracle).run
        (((((context, (markers, rows)),
            (target, pre)), cache), classId)) =
      (((pinnedFrameNextValuesProgram d default
        operation).run
          ((markers, rows),
            (pre.length, target))).filter
              (fun colour =>
                (classIdInCompletedPrefixProgram
                  contextEncoding d default operation
                  arity support label oracle).run
                    (((context,
                        ((markers, rows),
                          pre ++ [colour])), cache),
                      classId))).head? := by
  simp [classExtensionNextChildProgram,
    filtered_zero_eq_find?]

/-- The first eligible child exists, is physically listed by the
pinned support-frame scanner, and retains the selected class in its
exact prefix type. The label oracle and completed cache are explicit
resources. -/
theorem classExtensionNextChildProgram_exact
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
    (target : Fin (arity context) → Fin d)
    (index : Fin (arity context))
    (classId : Fin d)
    (hclass : classId ∈ prefixType
      (support context) (label context)
        ((List.ofFn target).take index.val)) :
    let pre := (List.ofFn target).take index.val
    ∃ colour : Fin d,
      (classExtensionNextChildProgram
        contextEncoding d default operation
        arity support label oracle).run
          (((((context, (markers, rows)),
              (List.ofFn target, pre)), cache),
                classId)) = some colour ∧
      colour ∈
        (pinnedFrameNextValuesProgram d default
          operation).run
            ((markers, rows),
              (index.val, List.ofFn target)) ∧
      classId ∈ prefixType
        (support context) (label context)
          (pre ++ [colour]) := by
  let pre := (List.ofFn target).take index.val
  let values :=
    (pinnedFrameNextValuesProgram d default
      operation).run
        ((markers, rows),
          (index.val, List.ofFn target))
  let predicate := fun colour : Fin d =>
    (classIdInCompletedPrefixProgram
      contextEncoding d default operation
      arity support label oracle).run
        (((context, ((markers, rows),
          pre ++ [colour])), cache), classId)
  have hpreLength : pre.length = index.val := by
    simp [pre, index.isLt.le]
  have htest : ∀ colour ∈ values,
      predicate colour = true ↔
        classId ∈ prefixType
          (support context) (label context)
            (pre ++ [colour]) := by
    intro colour hvalue
    obtain ⟨witness, ⟨hwitness, hfixed⟩,
      hcolour⟩ :=
      (pinnedFrameNextValuesProgram_exact
        default operation hmalTsev
        (support context) hpreserves target
        markers hlen rows hrows hframe
        index colour).1 hvalue
    have hchildPrefix :
        (List.ofFn witness).take
          (pre ++ [colour]).length =
            pre ++ [colour] := by
      have hchild := childPrefix_of_pinned
        target witness index colour hfixed hcolour
      simpa [pre, hpreLength] using hchild
    have hquery :=
      classIdInCompletedPrefixProgram_exact
        contextEncoding d default operation
        hmalTsev arity support label oracle
        context hpreserves hpartition markers
        hlen rows hrows hframe cache hcache
        hclosed hroot (pre ++ [colour])
        witness hwitness hchildPrefix classId
    simp only [predicate, hquery,
      decide_eq_true_eq]
  obtain ⟨colour, hlisted, hchild⟩ :=
    pinnedFrameNextValues_has_class_child
      default operation hmalTsev
      (support context) hpreserves
      (label context) target markers hlen
      rows hrows hframe index classId hclass
  obtain ⟨selected, hselected,
    hselectedListed, hselectedClass⟩ :=
      filteredFirst_of_exists values predicate
        (fun colour =>
          classId ∈ prefixType
            (support context) (label context)
              (pre ++ [colour]))
        htest ⟨colour, hlisted, hchild⟩
  refine ⟨selected, ?_, hselectedListed,
    hselectedClass⟩
  rw [classExtensionNextChildProgram_run]
  simpa only [pre, values, predicate,
    hpreLength] using hselected

end SymPlGH.Problem.CaiChen
