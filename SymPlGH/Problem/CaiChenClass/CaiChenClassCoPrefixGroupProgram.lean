module

public import SymPlGH.Problem.CaiChenClass.CaiChenClassCoPrefixGroupScan
public import SymPlGH.Complexity.Structured.RetainedFramedFilter
public import SymPlGH.Complexity.Structured.FramedListSplitAt
public import SymPlGH.Complexity.Structured.FramedListAppend
public import SymPlGH.Complexity.Structured.FramedListSingleton

/-!
# A costed anchored class co-prefix group scan

The physical input contains a class anchor row, a coordinate index,
the support frame, the completed type cache, and a class identifier.
The program scans only supported next values and retains those whose
completed child type contains that class.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Core
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

abbrev F_caiChenClassCoPrefixGroupProgram (d : ℕ) := finBitEncoding d
abbrev Row_caiChenClassCoPrefixGroupProgram (d : ℕ) := listBitEncoding (F_caiChenClassCoPrefixGroupProgram d)
abbrev Rows_caiChenClassCoPrefixGroupProgram (d : ℕ) := listBitEncoding (Row_caiChenClassCoPrefixGroupProgram d)
abbrev CaiChenClassCoPrefixGroupProgram.Cache (d : ℕ) := listBitEncoding (Rows_caiChenClassCoPrefixGroupProgram d)
open CaiChenClassCoPrefixGroupProgram
abbrev Markers_caiChenClassCoPrefixGroupProgram := listBitEncoding unitBitEncoding
abbrev State_caiChenClassCoPrefixGroupProgram (d : ℕ) :=
  prodBitEncoding Markers_caiChenClassCoPrefixGroupProgram (Rows_caiChenClassCoPrefixGroupProgram d)
abbrev CaiChenClassCoPrefixGroupProgram.Request (d : ℕ) :=
  prodBitEncoding natBitEncoding (Row_caiChenClassCoPrefixGroupProgram d)
abbrev Base_caiChenClassCoPrefixGroupProgram {Context : Type}
    (contextEncoding : BitEncoding Context)
    (d : ℕ) :=
  prodBitEncoding contextEncoding (State_caiChenClassCoPrefixGroupProgram d)
abbrev WithRequest {Context : Type}
    (contextEncoding : BitEncoding Context)
    (d : ℕ) :=
  prodBitEncoding (Base_caiChenClassCoPrefixGroupProgram contextEncoding d) (Request d)
abbrev CaiChenClassCoPrefixGroupProgram.WithCache {Context : Type}
    (contextEncoding : BitEncoding Context)
    (d : ℕ) :=
  prodBitEncoding (WithRequest contextEncoding d) (Cache d)
abbrev Input_caiChenClassCoPrefixGroupProgram {Context : Type}
    (contextEncoding : BitEncoding Context)
    (d : ℕ) :=
  prodBitEncoding (WithCache contextEncoding d) (F_caiChenClassCoPrefixGroupProgram d)
abbrev CaiChenClassCoPrefixGroupProgram.QueryInput {Context : Type}
    (contextEncoding : BitEncoding Context)
    (d : ℕ) :=
  prodBitEncoding
    (prodBitEncoding contextEncoding
      (prodBitEncoding (State_caiChenClassCoPrefixGroupProgram d) (Row_caiChenClassCoPrefixGroupProgram d)))
    (Cache d)

/-- The source-paid scan and retained class-membership filter.
The costed class-label oracle is an explicit fixed-language resource. -/
noncomputable def classCoPrefixGroupProgram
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
      ((((Context ×
          (List Unit × List (List (Fin d)))) ×
          (ℕ × List (Fin d))) ×
          List (List (List (Fin d)))) × Fin d)
      (List (Fin d))
      (Input_caiChenClassCoPrefixGroupProgram contextEncoding d) (Row_caiChenClassCoPrefixGroupProgram d) := by
  let In := Input_caiChenClassCoPrefixGroupProgram contextEncoding d
  let WC := WithCache contextEncoding d
  let WR := WithRequest contextEncoding d
  let B := Base_caiChenClassCoPrefixGroupProgram contextEncoding d
  let S := State_caiChenClassCoPrefixGroupProgram d
  let Q := Request d
  let Fd := F_caiChenClassCoPrefixGroupProgram d
  let Entry := prodBitEncoding In Fd
  let withCache : Program _
      (((Context ×
          (List Unit × List (List (Fin d)))) ×
          (ℕ × List (Fin d))) ×
          List (List (List (Fin d))))
      In WC := projectFirst WC Fd
  let classId : Program _ (Fin d) In Fd :=
    projectSecond WC Fd
  let withRequest : Program _
      ((Context ×
          (List Unit × List (List (Fin d)))) ×
          (ℕ × List (Fin d)))
      In WR := (projectFirst WR (Cache d)).comp
        withCache
  let cache : Program _
      (List (List (List (Fin d))))
      In (Cache d) :=
    (projectSecond WR (Cache d)).comp withCache
  let base : Program _
      (Context ×
        (List Unit × List (List (Fin d))))
      In B := (projectFirst B Q).comp withRequest
  let request : Program _
      (ℕ × List (Fin d)) In Q :=
    (projectSecond B Q).comp withRequest
  let context : Program _ Context In
      contextEncoding :=
    (projectFirst contextEncoding S).comp base
  let source : Program _
      (List Unit × List (List (Fin d)))
      In S := (projectSecond contextEncoding S).comp
        base
  let index : Program _ ℕ In natBitEncoding :=
    (projectFirst natBitEncoding (Row_caiChenClassCoPrefixGroupProgram d)).comp
      request
  let anchor : Program _ (List (Fin d))
      In (Row_caiChenClassCoPrefixGroupProgram d) :=
    (projectSecond natBitEncoding (Row_caiChenClassCoPrefixGroupProgram d)).comp
      request
  let pre : Program _ (List (Fin d))
      In (Row_caiChenClassCoPrefixGroupProgram d) :=
    (takeFramedList Fd).comp
      (index.fanout anchor)
  let nextValues : Program _ (List (Fin d))
      In (Row_caiChenClassCoPrefixGroupProgram d) :=
    (pinnedFrameNextValuesProgram d default
      operation).comp
        (source.fanout (index.fanout anchor))
  let retained : Program _
      ((((Context ×
          (List Unit × List (List (Fin d)))) ×
          (ℕ × List (Fin d))) ×
          List (List (List (Fin d)))) × Fin d)
      Entry In := projectFirst In Fd
  let colour : Program _ (Fin d)
      Entry Fd := projectSecond In Fd
  let singleton : Program _ (List (Fin d))
      Entry (Row_caiChenClassCoPrefixGroupProgram d) :=
    (singletonFramedList Fd).comp colour
  let childPrefix : Program _ (List (Fin d))
      Entry (Row_caiChenClassCoPrefixGroupProgram d) :=
    (appendFramedList Fd).comp
      ((pre.comp retained).fanout singleton)
  let query : Program _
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
        (query.fanout (classId.comp retained))
  exact retainedFramedFilter In Fd nextValues predicate

/-- The co-prefix group consists of the next pinned frame values `value` for which the completed
    prefix `anchor.take index ++ [value]` contains the class `classId`. -/
@[simp] theorem classCoPrefixGroupProgram_run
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
    (index : ℕ)
    (anchor : List (Fin d))
    (cache : List (List (List (Fin d))))
    (classId : Fin d) :
    (classCoPrefixGroupProgram contextEncoding d default
      operation arity support label oracle).run
        ((((context, (markers, rows)), (index, anchor)),
          cache), classId) =
      ((pinnedFrameNextValuesProgram d default operation).run
        ((markers, rows), (index, anchor))).filter
          (fun value =>
            (classIdInCompletedPrefixProgram contextEncoding d
              default operation arity support label oracle).run
                (((context, ((markers, rows),
                  anchor.take index ++ [value])),
                  cache), classId)) := by
  simp [classCoPrefixGroupProgram]

/-- On a typed anchor and coordinate, the physical program computes
the semantic anchored scan. -/
theorem classCoPrefixGroupProgram_run_anchor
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
    (index : Fin (arity context))
    (anchor : Fin (arity context) → Fin d)
    (cache : List (List (List (Fin d))))
    (classId : Fin d) :
    (classCoPrefixGroupProgram contextEncoding d default
      operation arity support label oracle).run
        ((((context, (markers, rows)),
          (index.val, List.ofFn anchor)), cache), classId) =
      classCoPrefixGroupScan contextEncoding d default
        operation arity support label oracle context
          markers rows cache classId anchor index := by
  simp [classCoPrefixGroupScan]

/-- The costed program's row is exactly the selected class's anchored
co-prefix group under the supplied support, class and cache hypotheses. -/
theorem classCoPrefixGroupProgram_mem_iff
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
    (hpreservesSupport : PreservesRelation operation
      (support context))
    (hpartition : IsPrefixTypePartition
      (support context) (label context))
    (markers : List Unit)
    (hlen : markers.length = arity context)
    (rows : List (List (Fin d)))
    (hrows : ∀ row ∈ rows, row.length = arity context)
    (hframe : MalTsevFrame (support context)
      (fun tuple => List.ofFn tuple ∈ rows))
    (cache : List (List (List (Fin d))))
    (hcache : IsFaithfulPhysicalTypeCache
      (support context) (label context) cache)
    (hclosed : IsSuccessorClosedTypeList
      (support context) (label context)
        (physicalKnownTypes cache))
    (hroot : physicalKnownTypes cache
      ⟨0, Nat.zero_lt_succ (arity context)⟩ =
        levelTypes (support context) (label context) 0)
    (classId : Fin d)
    (hpreservesClass : PreservesRelation operation
      (LabelledClassFiber (support context)
        (label context) classId))
    (anchor : Fin (arity context) → Fin d)
    (hanchor : LabelledClassFiber (support context)
      (label context) classId anchor)
    (index : Fin (arity context))
    (value : Fin d) :
    value ∈
      (classCoPrefixGroupProgram contextEncoding d default
        operation arity support label oracle).run
          ((((context, (markers, rows)),
            (index.val, List.ofFn anchor)), cache), classId) ↔
    CoPrefixAt (LabelledClassFiber
      (support context) (label context) classId)
      index (anchor index) value := by
  rw [classCoPrefixGroupProgram_run_anchor]
  exact classCoPrefixGroupScan_mem_iff
    contextEncoding d default operation hmalTsev arity
      support label oracle context hpreservesSupport
      hpartition markers hlen rows hrows hframe cache
      hcache hclosed hroot classId hpreservesClass
      anchor hanchor index value

end SymPlGH.Problem.CaiChen
