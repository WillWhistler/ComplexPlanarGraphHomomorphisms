module

public import SymPlGH.Problem.CaiChenPhysical.CaiChenPhysicalTypeBudgetedSearch
public import SymPlGH.Problem.CaiChenPhysical.CaiChenPhysicalTypeStackNonterminal
public import SymPlGH.Complexity.Structured.FramedListMap

/-!
# Physical initial state for source-paid type discovery

The public source carries one unit marker per variable and a supplied
Mal'tsev frame. The initializer uses the physical marker list to
print `n + 1` empty cache levels. A nonempty frame starts an
unentered root call; an empty frame yields an already finished empty
stack and empty root row. The latter branch covers empty relations,
including arity zero, under the supplied frame invariant.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Complexity.Structured
open SymPlGH.Core

abbrev F_caiChenPhysicalTypeInitialState (d : ℕ) := finBitEncoding d
abbrev Row_caiChenPhysicalTypeInitialState (d : ℕ) := listBitEncoding (F_caiChenPhysicalTypeInitialState d)
abbrev Rows_caiChenPhysicalTypeInitialState (d : ℕ) := listBitEncoding (Row_caiChenPhysicalTypeInitialState d)
abbrev CaiChenPhysicalTypeInitialState.Cache (d : ℕ) := listBitEncoding (Rows_caiChenPhysicalTypeInitialState d)
open CaiChenPhysicalTypeInitialState
abbrev Markers_caiChenPhysicalTypeInitialState := listBitEncoding unitBitEncoding
abbrev CaiChenPhysicalTypeInitialState.Source (d : ℕ) :=
  physicalTypeSearchSourceEncoding d
abbrev Input_caiChenPhysicalTypeInitialState {Context : Type}
    (contextEncoding : BitEncoding Context)
    (d : ℕ) :=
  prodBitEncoding contextEncoding (Source d)
abbrev CaiChenPhysicalTypeInitialState.Stack (d : ℕ) :=
  physicalTypeStackEncoding d

/-- Initial unentered root call, with empty prefix and no child work. -/
def physicalTypeRootFrame (d : ℕ) :
    PhysicalTypeStackFrame d :=
  (false, ([], ([], [])))

/-- One empty physical type-list level per prefix length. -/
def emptyPhysicalTypeCache (d n : ℕ) :
    List (List (List (Fin d))) :=
  List.replicate (n + 1) []

/-- Build the exact initial stack, aligned empty cache, and empty
last-returned row from the literal source fields. -/
noncomputable def physicalTypeInitialStateProgram
    {Context : Type}
    (contextEncoding : BitEncoding Context)
    (d : ℕ) :
    Program
      (Context ×
        (List Unit × List (List (Fin d))))
      (PhysicalTypeSearchFullState Context d)
      (Input_caiChenPhysicalTypeInitialState contextEncoding d)
      (physicalTypeSearchFullStateEncoding
        contextEncoding d) := by
  let In := Input_caiChenPhysicalTypeInitialState contextEncoding d
  let S := Source d
  let M := Markers_caiChenPhysicalTypeInitialState
  let R := Row_caiChenPhysicalTypeInitialState d
  let Rs := Rows_caiChenPhysicalTypeInitialState d
  let T := Stack d
  let C := Cache d
  let contextSource : Program _ _ In In :=
    Program.identity In
  let source : Program _
      (List Unit × List (List (Fin d)))
      In S :=
    projectSecond contextEncoding S
  let markers : Program _ (List Unit)
      In M :=
    (projectFirst M Rs).comp source
  let rows : Program _
      (List (List (Fin d))) In Rs :=
    (projectSecond M Rs).comp source
  let arityUnary : Program _ ℕ In
      unaryNatBitEncoding :=
    (framedListLengthUnary unitBitEncoding).comp
      markers
  let levelsUnary : Program _ ℕ In
      unaryNatBitEncoding :=
    addUnary.comp
      (arityUnary.fanout
        (constant In unaryNatBitEncoding 1))
  let cache : Program _
      (List (List (List (Fin d)))) In C :=
    (mapFramedList
      (constant unitBitEncoding Rs [])).comp
        (unaryMarkers.comp levelsUnary)
  let zero : Program _ ℕ In
      natBitEncoding :=
    constant In natBitEncoding 0
  let topRow : Program _
      (Option (List (Fin d))) In
      (optionBitEncoding R) :=
    (selectOptionalFramedList R).comp
      (zero.fanout rows)
  let hasRow : Program _ Bool In
      boolBitEncoding :=
    (optionIsSome R).comp topRow
  let root : Program _
      (List (PhysicalTypeStackFrame d))
      In T :=
    constant In T [physicalTypeRootFrame d]
  let empty : Program _
      (List (PhysicalTypeStackFrame d))
      In T :=
    constant In T []
  let stack : Program _
      (List (PhysicalTypeStackFrame d))
      In T :=
    (selectByBool T).comp
      (hasRow.fanout (root.fanout empty))
  let last : Program _ (List (Fin d))
      In R :=
    constant In R []
  exact contextSource.fanout
    ((stack.fanout cache).fanout last)

/-- The initial state of type discovery keeps the context and rows, has a stack holding the root
    frame when there is at least one row (and empty otherwise), the empty type cache with one level
    per marker, and an empty last row. -/
@[simp] theorem physicalTypeInitialStateProgram_run
    {Context : Type}
    (contextEncoding : BitEncoding Context)
    (d : ℕ)
    (context : Context)
    (markers : List Unit)
    (rows : List (List (Fin d))) :
    (physicalTypeInitialStateProgram
      contextEncoding d).run
        (context, (markers, rows)) =
      ((context, (markers, rows)),
        (((if rows.head?.isSome then
            [physicalTypeRootFrame d] else []),
          emptyPhysicalTypeCache d markers.length),
          [])) := by
  simp [physicalTypeInitialStateProgram,
    emptyPhysicalTypeCache,
    physicalTypeRootFrame, unaryMarkers,
    List.map_replicate]
  cases rows <;> simp

/-- The physically constructed empty cache has the right number of
levels and is faithful for every relation and class label. -/
theorem emptyPhysicalTypeCache_faithful
    {d n : ℕ}
    (support : (Fin n → Fin d) → Prop)
    (label : (Fin n → Fin d) → Fin d) :
    IsFaithfulPhysicalTypeCache support label
      (emptyPhysicalTypeCache d n) := by
  constructor
  · simp [emptyPhysicalTypeCache]
  · intro level
    have hindex : level.val < n + 1 :=
      level.isLt
    simp [IsFaithfulPhysicalTypeRows,
      emptyPhysicalTypeCache,
      hindex]

/-- Every semantic level of the initial cache is empty. -/
theorem physicalKnownTypes_emptyPhysicalTypeCache
    {d n : ℕ}
    (level : Fin (n + 1)) :
    physicalKnownTypes
      (emptyPhysicalTypeCache d n) level =
        ∅ := by
  classical
  have hindex : level.val < n + 1 :=
    level.isLt
  simp [physicalKnownTypes,
    emptyPhysicalTypeCache,
    hindex]

/-- The initial empty cache satisfies immediate successor closure
vacuously. -/
theorem emptyPhysicalTypeCache_successorClosed
    {d n : ℕ}
    (support : (Fin n → Fin d) → Prop)
    (label : (Fin n → Fin d) → Fin d) :
    IsSuccessorClosedTypeList support label
      (physicalKnownTypes
        (emptyPhysicalTypeCache d n)) := by
  intro level parent hparent
  rw [physicalKnownTypes_emptyPhysicalTypeCache]
    at hparent
  simp at hparent

/-- The unentered root frame is aligned with every scanner. -/
theorem physicalTypeRootFrame_aligned
    {d n : ℕ}
    (support : (Fin n → Fin d) → Prop)
    (label : (Fin n → Fin d) → Fin d)
    (nextValues : List (Fin d) → List (Fin d)) :
    IsAlignedPhysicalTypeStack
      support label nextValues
        [physicalTypeRootFrame d] := by
  simp [IsAlignedPhysicalTypeStack,
    IsAlignedPhysicalTypeStackFrom,
    IsAlignedPhysicalTypeFrame,
    physicalTypeRootFrame]

/-- The single unentered root frame and the empty stack both fit
the declared arity and domain bounds. -/
theorem physicalTypeRootFrame_bounded
    (d n : ℕ) :
    IsBoundedPhysicalTypeStack d n
      [physicalTypeRootFrame d] := by
  simp [IsBoundedPhysicalTypeStack,
    physicalTypeRootFrame]

/-- The root call has exact depth one. -/
theorem physicalTypeRootFrame_depthExact
    (d : ℕ) :
    IsDepthExactPhysicalTypeStack
      [physicalTypeRootFrame d] := by
  simp [IsDepthExactPhysicalTypeStack,
    physicalTypeRootFrame]

/-- A supported complete tuple makes the root prefix type
nonempty. This is the semantic resource needed to start the
nonempty-relation branch of the search invariant. -/
theorem physicalTypeRootFrame_nonempty
    {d n : ℕ}
    (support : (Fin n → Fin d) → Prop)
    (label : (Fin n → Fin d) → Fin d)
    (tuple : Fin n → Fin d)
    (htuple : support tuple) :
    ArePhysicalStackPrefixesNonempty
      support label
        [physicalTypeRootFrame d] := by
  intro frame hframe
  have heq : frame = physicalTypeRootFrame d :=
    by simpa using hframe
  subst frame
  refine ⟨label tuple, ?_⟩
  exact (mem_prefixType_iff support label []
    (label tuple)).2
      ⟨tuple, htuple, by simp, rfl⟩

/-- No child row or entered frame exists in the initial root
stack. -/
theorem physicalTypeRootFrame_vacuous_invariants
    {d n : ℕ}
    (support : (Fin n → Fin d) → Prop)
    (label : (Fin n → Fin d) → Fin d) :
    ArePhysicalReturnedRowsCached
      (n := n) (emptyPhysicalTypeCache d n)
        [physicalTypeRootFrame d] ∧
    ArePhysicalEnteredFramesFresh
      support label
        (emptyPhysicalTypeCache d n)
        [physicalTypeRootFrame d] ∧
    AreEnteredPhysicalFramesNonterminal
      n [physicalTypeRootFrame d] := by
  simp [ArePhysicalReturnedRowsCached,
    ArePhysicalEnteredFramesFresh,
    AreEnteredPhysicalFramesNonterminal,
    physicalTypeRootFrame]

/-- The supplied physical frame has a row exactly when the relation
has a supported tuple. The forward direction uses the declared row
arity and the frame-subset property; the reverse direction uses the
frame's nonempty witness property. -/
theorem physicalFrameRows_ne_nil_iff_relation_nonempty
    {d n : ℕ} (default : Fin d)
    (support : (Fin n → Fin d) → Prop)
    (rows : List (List (Fin d)))
    (hrows : ∀ row ∈ rows,
      row.length = n)
    (hframe : MalTsevFrame support
      (fun tuple => List.ofFn tuple ∈ rows)) :
    rows ≠ [] ↔ ∃ tuple, support tuple := by
  constructor
  · intro hne
    cases rows with
    | nil => contradiction
    | cons row rest =>
        let tuple := malTsevRowTuple
          default n row
        have hrow : List.ofFn tuple = row :=
          malTsevRowTuple_ofFn default row
            (hrows row (by simp))
        exact ⟨tuple, hframe.subset tuple
          (by simp [hrow])⟩
  · rintro ⟨tuple, htuple⟩ heq
    obtain ⟨witness, hwitness⟩ :=
      hframe.nonempty_of_nonempty tuple
        htuple
    simp [heq] at hwitness

/-- Semantic and size invariants carried by the mutable search
state. Source frame validity and the label oracle are external
resources; this predicate records only facts about a concrete
stack/cache/last-row state. -/
def IsValidPhysicalTypeSearchState
    {d n : ℕ}
    (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (support : (Fin n → Fin d) → Prop)
    (label : (Fin n → Fin d) → Fin d)
    (markers : List Unit)
    (rows : List (List (Fin d)))
    (state : PhysicalTypeSearchState d) : Prop :=
  IsFaithfulPhysicalTypeCache
      support label state.1.2 ∧
  IsSuccessorClosedTypeList
      support label
        (physicalKnownTypes state.1.2) ∧
  IsBoundedPhysicalTypeStack
      d n state.1.1 ∧
  IsAlignedPhysicalTypeStack
      support label
        (fun pre =>
          (physicalPinnedNextValuesProgram
            d default operation).run
              ((markers, rows), pre))
        state.1.1 ∧
  ArePhysicalReturnedRowsCached
      (n := n) state.1.2 state.1.1 ∧
  ArePhysicalStackPrefixesNonempty
      support label state.1.1 ∧
  ArePhysicalEnteredFramesFresh
      support label state.1.2
        state.1.1 ∧
  IsDepthExactPhysicalTypeStack
      state.1.1 ∧
  AreEnteredPhysicalFramesNonterminal
      n state.1.1 ∧
  state.2.Nodup

/-- On an empty source frame, the initializer starts in a finished
empty-stack state that satisfies every invariant. -/
theorem physicalTypeInitialState_empty_valid
    {d n : ℕ} (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (support : (Fin n → Fin d) → Prop)
    (label : (Fin n → Fin d) → Fin d)
    (markers : List Unit) :
    IsValidPhysicalTypeSearchState
      default operation support label
        markers []
        (([], emptyPhysicalTypeCache d n),
          []) := by
  simp [IsValidPhysicalTypeSearchState,
    emptyPhysicalTypeCache_faithful,
    emptyPhysicalTypeCache_successorClosed,
    IsBoundedPhysicalTypeStack,
    IsAlignedPhysicalTypeStack,
    IsAlignedPhysicalTypeStackFrom,
    ArePhysicalReturnedRowsCached,
    ArePhysicalStackPrefixesNonempty,
    ArePhysicalEnteredFramesFresh,
    IsDepthExactPhysicalTypeStack,
    AreEnteredPhysicalFramesNonterminal]

/-- A nonempty supplied frame initializes an unentered root call
with all semantic and size invariants. -/
theorem physicalTypeInitialState_root_valid
    {d n : ℕ} (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (support : (Fin n → Fin d) → Prop)
    (label : (Fin n → Fin d) → Fin d)
    (markers : List Unit)
    (rows : List (List (Fin d)))
    (tuple : Fin n → Fin d)
    (htuple : support tuple) :
    IsValidPhysicalTypeSearchState
      default operation support label
        markers rows
        (([physicalTypeRootFrame d],
            emptyPhysicalTypeCache d n),
          []) := by
  let nextValues : List (Fin d) →
      List (Fin d) :=
    fun pre =>
      (physicalPinnedNextValuesProgram
        d default operation).run
          ((markers, rows), pre)
  have hvacuous :=
    physicalTypeRootFrame_vacuous_invariants
      support label
  exact ⟨emptyPhysicalTypeCache_faithful
      support label,
    emptyPhysicalTypeCache_successorClosed
      support label,
    physicalTypeRootFrame_bounded d n,
    physicalTypeRootFrame_aligned
      support label nextValues,
    hvacuous.1,
    physicalTypeRootFrame_nonempty
      support label tuple htuple,
    hvacuous.2.1,
    physicalTypeRootFrame_depthExact d,
    hvacuous.2.2,
    by simp⟩

/-- A supplied semantic Mal'tsev frame makes the actual source-paid
initializer valid, including its empty-relation branch. The
operation laws and label oracle are not needed until the first
controller transition. -/
theorem physicalTypeInitialStateProgram_valid
    {Context : Type}
    (contextEncoding : BitEncoding Context)
    (d : ℕ) (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (arity : Context → ℕ)
    (support : (context : Context) →
      (Fin (arity context) → Fin d) → Prop)
    (label : (context : Context) →
      (Fin (arity context) → Fin d) → Fin d)
    (context : Context)
    (markers : List Unit)
    (hlen : markers.length = arity context)
    (rows : List (List (Fin d)))
    (hrows : ∀ row ∈ rows,
      row.length = arity context)
    (hframe : MalTsevFrame
      (support context)
      (fun tuple => List.ofFn tuple ∈ rows)) :
    IsValidPhysicalTypeSearchState
      default operation (support context)
        (label context) markers rows
        ((physicalTypeInitialStateProgram
          contextEncoding d).run
            (context, (markers, rows))).2 := by
  rw [physicalTypeInitialStateProgram_run]
  cases rows with
  | nil =>
      simpa [hlen] using
        physicalTypeInitialState_empty_valid
          default operation (support context)
            (label context) markers
  | cons row rest =>
      obtain ⟨tuple, htuple⟩ :=
        (physicalFrameRows_ne_nil_iff_relation_nonempty
          default (support context)
          (row :: rest) hrows hframe).mp
            (by simp)
      simpa [hlen] using
        physicalTypeInitialState_root_valid
          default operation (support context)
          (label context) markers
          (row :: rest) tuple htuple

end SymPlGH.Problem.CaiChen
