module

public import SymPlGH.Problem.CaiChenClass.CaiChenClassCoPrefixType
public import SymPlGH.Problem.CaiChen.CaiChenFirstClassColourProgram
public import SymPlGH.Problem.CaiChenPhysical.CaiChenPhysicalTypeStackBounds
public import SymPlGH.Encoding.FinListUniformSize

/-!
# Anchored class co-prefix groups from completed child types

The pinned frame scanner lists supported next values. Filtering that
physical list by completed class-type membership selects exactly the
co-prefix group of a chosen class anchor. A class query is made only
for a supported child prefix, as required by its correctness theorem.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Core
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

/-- Semantic run expression for the source-paid pinned scanner followed
by the completed class-type filter. Its costed composition can reuse the
two constituent programs and a retained framed-list filter. -/
noncomputable def classCoPrefixGroupScan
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
    (classId : Fin d)
    (anchor : Fin (arity context) → Fin d)
    (index : Fin (arity context)) : List (Fin d) :=
  ((pinnedFrameNextValuesProgram d default operation).run
    ((markers, rows), (index.val, List.ofFn anchor))).filter
      (fun value =>
        (classIdInCompletedPrefixProgram contextEncoding d
          default operation arity support label oracle).run
            (((context, ((markers, rows),
              (List.ofFn anchor).take index.val ++ [value])),
              cache), classId))

private theorem classCoPrefixGroupScan_predicate_exact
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
    (anchor : Fin (arity context) → Fin d)
    (index : Fin (arity context))
    (value : Fin d)
    (hscanned : value ∈
      (pinnedFrameNextValuesProgram d default operation).run
        ((markers, rows), (index.val, List.ofFn anchor))) :
    (classIdInCompletedPrefixProgram contextEncoding d
      default operation arity support label oracle).run
        (((context, ((markers, rows),
          (List.ofFn anchor).take index.val ++ [value])),
          cache), classId) =
      decide (classId ∈ prefixType
        (support context) (label context)
          ((List.ofFn anchor).take index.val ++ [value])) := by
  obtain ⟨target, ⟨hsupport, hfixed⟩, hvalue⟩ :=
    (pinnedFrameNextValuesProgram_exact
      default operation hmalTsev (support context)
      hpreserves anchor markers hlen rows hrows hframe
      index value).1 hscanned
  let child := (List.ofFn anchor).take index.val ++ [value]
  have hchild := childPrefix_of_pinned anchor target index
    value hfixed hvalue
  have hpre : (List.ofFn target).take child.length = child := by
    simpa [child, List.length_take, index.isLt.le]
      using hchild
  exact classIdInCompletedPrefixProgram_exact
    contextEncoding d default operation hmalTsev
    arity support label oracle context hpreserves
    hpartition markers hlen rows hrows hframe cache
    hcache hclosed hroot child target hsupport hpre classId

/-- Under the supplied class-labelled and cached resources, the
filtered physical row is exactly the co-prefix group of its anchor
within the selected class. -/
theorem classCoPrefixGroupScan_mem_iff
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
    value ∈ classCoPrefixGroupScan contextEncoding d default
      operation arity support label oracle context markers
        rows cache classId anchor index ↔
    CoPrefixAt (LabelledClassFiber
      (support context) (label context) classId)
      index (anchor index) value := by
  let source := (pinnedFrameNextValuesProgram d
    default operation).run
      ((markers, rows), (index.val, List.ofFn anchor))
  let pred := fun colour : Fin d =>
    (classIdInCompletedPrefixProgram contextEncoding d
      default operation arity support label oracle).run
        (((context, ((markers, rows),
          (List.ofFn anchor).take index.val ++ [colour])),
          cache), classId)
  change value ∈ source.filter pred ↔ _
  rw [List.mem_filter]
  have htype := classId_mem_childPrefixType_iff_coPrefixAt
    (support context) (label context) classId operation
    hmalTsev hpreservesClass anchor hanchor index value
  constructor
  · rintro ⟨hsource, hpred⟩
    have htest := classCoPrefixGroupScan_predicate_exact
      contextEncoding d default operation hmalTsev
      arity support label oracle context hpreservesSupport
      hpartition markers hlen rows hrows hframe cache
      hcache hclosed hroot classId anchor index value hsource
    exact htype.mp ((decide_eq_true_eq.mp (htest ▸ hpred)))
  · intro hgroup
    have hclass := htype.mpr hgroup
    have hsource : value ∈ source := by
      exact (pinnedFrameNextValuesProgram_childTypes
        default operation hmalTsev (support context)
        hpreservesSupport (label context) anchor markers
        hlen rows hrows hframe index value).2
          ⟨classId, hclass⟩
    have htest := classCoPrefixGroupScan_predicate_exact
      contextEncoding d default operation hmalTsev
      arity support label oracle context hpreservesSupport
      hpartition markers hlen rows hrows hframe cache
      hcache hclosed hroot classId anchor index value hsource
    exact ⟨hsource, htest.trans (decide_eq_true hclass)⟩

end SymPlGH.Problem.CaiChen
