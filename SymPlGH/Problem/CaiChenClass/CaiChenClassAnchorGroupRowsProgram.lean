module

public import SymPlGH.Problem.CaiChenClass.CaiChenClassCoPrefixGroupProgram
public import SymPlGH.Problem.CaiChenClass.CaiChenClassRepresentativeRowProgram
public import SymPlGH.Complexity.Structured.FramedListCartesian

/-!
# Complete class rows at one co-prefix anchor

The supplied class anchor and completed type cache identify every
class-connected next value. A retained-row client sends each value's
physical child prefix to the costed class completion program. No
class frame is an input to this construction.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Core
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

abbrev F_caiChenClassAnchorGroupRowsProgram (d : ℕ) := finBitEncoding d
abbrev Row_caiChenClassAnchorGroupRowsProgram (d : ℕ) := listBitEncoding (F_caiChenClassAnchorGroupRowsProgram d)
abbrev Rows_caiChenClassAnchorGroupRowsProgram (d : ℕ) := listBitEncoding (Row_caiChenClassAnchorGroupRowsProgram d)
abbrev Markers_caiChenClassAnchorGroupRowsProgram := listBitEncoding unitBitEncoding
abbrev CaiChenClassAnchorGroupRowsProgram.Cache (d : ℕ) := listBitEncoding (Rows_caiChenClassAnchorGroupRowsProgram d)
open CaiChenClassAnchorGroupRowsProgram
abbrev State_caiChenClassAnchorGroupRowsProgram (d : ℕ) :=
  prodBitEncoding Markers_caiChenClassAnchorGroupRowsProgram (Rows_caiChenClassAnchorGroupRowsProgram d)
abbrev CaiChenClassAnchorGroupRowsProgram.Anchor (d : ℕ) :=
  prodBitEncoding natBitEncoding (Row_caiChenClassAnchorGroupRowsProgram d)
abbrev CaiChenClassAnchorGroupRowsProgram.ContextState {Context : Type}
    (contextEncoding : BitEncoding Context)
    (d : ℕ) :=
  prodBitEncoding contextEncoding (State_caiChenClassAnchorGroupRowsProgram d)
abbrev WithAnchor {Context : Type}
    (contextEncoding : BitEncoding Context)
    (d : ℕ) :=
  prodBitEncoding (ContextState contextEncoding d)
    (Anchor d)
abbrev CaiChenClassAnchorGroupRowsProgram.WithCache {Context : Type}
    (contextEncoding : BitEncoding Context)
    (d : ℕ) :=
  prodBitEncoding (WithAnchor contextEncoding d)
    (Cache d)
abbrev Input_caiChenClassAnchorGroupRowsProgram {Context : Type}
    (contextEncoding : BitEncoding Context)
    (d : ℕ) :=
  prodBitEncoding (WithCache contextEncoding d)
    (F_caiChenClassAnchorGroupRowsProgram d)

/-- Complete one selected co-prefix value to a full row of the
selected class while retaining the context, source frame and cache. -/
noncomputable def classAnchorGroupEntryProgram
    {Context : Type}
    (contextEncoding : BitEncoding Context)
    (d : ℕ) (fallback : Fin d)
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
          (ℕ × List (Fin d))) ×
          List (List (List (Fin d)))) × Fin d) × Fin d)
      (List (Fin d))
      (prodBitEncoding (Input_caiChenClassAnchorGroupRowsProgram contextEncoding d) (F_caiChenClassAnchorGroupRowsProgram d))
      (Row_caiChenClassAnchorGroupRowsProgram d) := by
  let In := Input_caiChenClassAnchorGroupRowsProgram contextEncoding d
  let E := prodBitEncoding In (F_caiChenClassAnchorGroupRowsProgram d)
  let WA := WithAnchor contextEncoding d
  let WC := WithCache contextEncoding d
  let CS := ContextState contextEncoding d
  let retained : Program _ _ E In :=
    projectFirst In (F_caiChenClassAnchorGroupRowsProgram d)
  let value : Program _ _ E (F_caiChenClassAnchorGroupRowsProgram d) :=
    projectSecond In (F_caiChenClassAnchorGroupRowsProgram d)
  let withCache : Program _ _ E WC :=
    (projectFirst WC (F_caiChenClassAnchorGroupRowsProgram d)).comp retained
  let classId : Program _ _ E (F_caiChenClassAnchorGroupRowsProgram d) :=
    (projectSecond WC (F_caiChenClassAnchorGroupRowsProgram d)).comp retained
  let withAnchor : Program _ _ E WA :=
    (projectFirst WA (Cache d)).comp withCache
  let cache : Program _ _ E (Cache d) :=
    (projectSecond WA (Cache d)).comp withCache
  let contextState : Program _ _ E CS :=
    (projectFirst CS (Anchor d)).comp withAnchor
  let anchor : Program _ _ E (Anchor d) :=
    (projectSecond CS (Anchor d)).comp withAnchor
  let earlier : Program _ _ E (Row_caiChenClassAnchorGroupRowsProgram d) :=
    (takeFramedList (F_caiChenClassAnchorGroupRowsProgram d)).comp anchor
  let child : Program _ _ E (Row_caiChenClassAnchorGroupRowsProgram d) :=
    (appendSingletonFramedList (F_caiChenClassAnchorGroupRowsProgram d)).comp
      (earlier.fanout value)
  let request := ((contextState.fanout cache).fanout
    classId).fanout child
  exact (classExtensionRowProgram contextEncoding d
    fallback operation arity support label oracle).comp
      request

/-- The anchor group entry for `value` is the class extension row of the first `index` anchor
    entries followed by `value`. -/
@[simp] theorem classAnchorGroupEntryProgram_run
    {Context : Type}
    (contextEncoding : BitEncoding Context)
    (d : ℕ) (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (arity : Context → ℕ)
    (support : (context : Context) →
      (Fin (arity context) → Fin d) → Prop)
    (label : (context : Context) →
      (Fin (arity context) → Fin d) → Fin d)
    (oracle : CostedClassLabelOracle
      Context contextEncoding d arity support label)
    (context : Context) (markers : List Unit)
    (rows : List (List (Fin d)))
    (index : ℕ) (anchor : List (Fin d))
    (cache : List (List (List (Fin d))))
    (classId value : Fin d) :
    (classAnchorGroupEntryProgram contextEncoding d
      fallback operation arity support label oracle).run
        (((((context, (markers, rows)),
          (index, anchor)), cache), classId), value) =
      (classExtensionRowProgram contextEncoding d
        fallback operation arity support label oracle).run
          (((((context, (markers, rows)), cache),
            classId), anchor.take index ++ [value])) := by
  rfl

/-- Enumerate every class-connected next value and complete it to
a full physical class row. The fixed domain bounds the framed sweep. -/
noncomputable def classAnchorGroupRowsProgram
    {Context : Type}
    (contextEncoding : BitEncoding Context)
    (d : ℕ) (fallback : Fin d)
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
      (List (List (Fin d)))
      (Input_caiChenClassAnchorGroupRowsProgram contextEncoding d) (Rows_caiChenClassAnchorGroupRowsProgram d) :=
  (retainedWordRow
    (classAnchorGroupEntryProgram contextEncoding d
      fallback operation arity support label oracle)).comp
    ((Program.identity (Input_caiChenClassAnchorGroupRowsProgram contextEncoding d)).fanout
      (classCoPrefixGroupProgram contextEncoding d
        fallback operation arity support label oracle))

set_option maxHeartbeats 600000 in
/-- The anchor group rows program computes the anchor group rows. -/
@[simp] theorem classAnchorGroupRowsProgram_run
    {Context : Type}
    (contextEncoding : BitEncoding Context)
    (d : ℕ) (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (arity : Context → ℕ)
    (support : (context : Context) →
      (Fin (arity context) → Fin d) → Prop)
    (label : (context : Context) →
      (Fin (arity context) → Fin d) → Fin d)
    (oracle : CostedClassLabelOracle
      Context contextEncoding d arity support label)
    (input :
      (((Context ×
          (List Unit × List (List (Fin d)))) ×
          (ℕ × List (Fin d))) ×
          List (List (List (Fin d)))) × Fin d) :
    (classAnchorGroupRowsProgram contextEncoding d
      fallback operation arity support label oracle).run
        input =
      ((classCoPrefixGroupProgram contextEncoding d
        fallback operation arity support label oracle).run
          input).map (fun value =>
        (classAnchorGroupEntryProgram contextEncoding d
          fallback operation arity support label oracle).run
            (input, value)) := by
  rfl

/-- One full row is printed for each admitted co-prefix value. -/
theorem classAnchorGroupRowsProgram_count_le
    {Context : Type}
    (contextEncoding : BitEncoding Context)
    (d : ℕ) (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (arity : Context → ℕ)
    (support : (context : Context) →
      (Fin (arity context) → Fin d) → Prop)
    (label : (context : Context) →
      (Fin (arity context) → Fin d) → Fin d)
    (oracle : CostedClassLabelOracle
      Context contextEncoding d arity support label)
    (input :
      (((Context ×
          (List Unit × List (List (Fin d)))) ×
          (ℕ × List (Fin d))) ×
          List (List (List (Fin d)))) × Fin d) :
    ((classAnchorGroupRowsProgram contextEncoding d
      fallback operation arity support label oracle).run
        input).length ≤ d := by
  rw [classAnchorGroupRowsProgram_run,
    List.length_map]
  rcases input with
    ⟨⟨⟨⟨context, ⟨markers, rows⟩⟩,
      ⟨index, anchor⟩⟩, cache⟩, classId⟩
  have hnodup :
      ((classCoPrefixGroupProgram contextEncoding d
        fallback operation arity support label oracle).run
          ((((context, (markers, rows)),
            (index, anchor)), cache), classId)).Nodup := by
    rw [classCoPrefixGroupProgram_run]
    exact (pinnedFrameNextValuesProgram_nodup
      d fallback operation markers rows index anchor).filter _
  simpa using hnodup.length_le_card

private theorem child_prefix_fields
    {d n : ℕ}
    (anchor witness : Fin n → Fin d)
    (index : Fin n) (value : Fin d)
    (hprefix :
      ((List.ofFn anchor).take index.val ++ [value]) <+:
        List.ofFn witness) :
    witness index = value ∧
      ∀ earlier : Fin n, earlier < index →
        witness earlier = anchor earlier := by
  let pre := (List.ofFn anchor).take index.val
  let child := pre ++ [value]
  have hpreLength : pre.length = index.val := by
    simp [pre, index.isLt.le]
  have hindexChild : index.val < child.length := by
    simp [child, hpreLength]
  have hget := List.IsPrefix.getElem hprefix hindexChild
  have hcoord : witness index = child[index.val] := by
    simpa only [List.getElem_ofFn] using hget.symm
  have hvalue : witness index = value := by
    simpa [child, hpreLength] using hcoord
  refine ⟨hvalue, ?_⟩
  intro earlier hlt
  have hi : earlier.val < pre.length := by
    rw [hpreLength]
    exact Fin.lt_def.mp hlt
  have hchild : earlier.val < child.length := by
    simp [child]
    omega
  have hbefore := List.IsPrefix.getElem hprefix hchild
  have hbefore' : witness earlier = child[earlier.val] := by
    simpa only [List.getElem_ofFn] using hbefore.symm
  rw [List.getElem_append_left hi] at hbefore'
  simpa [pre, List.getElem_take] using hbefore'

attribute [local irreducible]
  classAnchorGroupEntryProgram classAnchorGroupRowsProgram

/-- Every value co-prefix connected to a supplied class anchor has
a complete physical row in the printed group. That row has the
requested coordinate and the anchor's earlier prefix. -/
theorem classAnchorGroupRowsProgram_covers
    {Context : Type}
    (contextEncoding : BitEncoding Context)
    (d : ℕ) (fallback : Fin d)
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
    (hroot : physicalKnownTypes cache
      ⟨0, Nat.zero_lt_succ (arity context)⟩ =
        levelTypes (support context)
          (label context) 0)
    (classId : Fin d)
    (hpreservesClass : PreservesRelation operation
      (LabelledClassFiber (support context)
        (label context) classId))
    (anchor : Fin (arity context) → Fin d)
    (hanchor : LabelledClassFiber
      (support context) (label context) classId anchor)
    (index : Fin (arity context))
    (value : Fin d)
    (hconnected : CoPrefixAt
      (LabelledClassFiber (support context)
        (label context) classId)
      index (anchor index) value) :
    ∃ witness : Fin (arity context) → Fin d,
      List.ofFn witness ∈
        (classAnchorGroupRowsProgram contextEncoding d
          fallback operation arity support label oracle).run
            ((((context, (markers, rows)),
              (index.val, List.ofFn anchor)), cache), classId) ∧
      LabelledClassFiber (support context)
        (label context) classId witness ∧
      witness index = value ∧
      ∀ earlier : Fin (arity context),
        earlier < index →
          witness earlier = anchor earlier := by
  let pre := (List.ofFn anchor).take index.val
  let child := pre ++ [value]
  have hgroup : value ∈
      (classCoPrefixGroupProgram contextEncoding d
        fallback operation arity support label oracle).run
          ((((context, (markers, rows)),
            (index.val, List.ofFn anchor)), cache), classId) :=
    (classCoPrefixGroupProgram_mem_iff
      contextEncoding d fallback operation hmalTsev
      arity support label oracle context
      hpreservesSupport hpartition markers hlen rows
      hrows hframe cache hcache hclosed hroot classId
      hpreservesClass anchor hanchor index value).2
        hconnected
  have hclass : classId ∈ prefixType
      (support context) (label context) child :=
    (classId_mem_childPrefixType_iff_coPrefixAt
      (support context) (label context) classId
      operation hmalTsev hpreservesClass anchor
      hanchor index value).2 hconnected
  obtain ⟨row, hrun, _, witness, hsupport,
      hlabel, hwitness⟩ :=
    classExtensionRowProgram_exact
      contextEncoding d fallback operation hmalTsev
      arity support label oracle context
      hpreservesSupport hpartition markers hlen rows
      hrows hframe cache hcache hclosed hroot
      classId child hclass
  have hentry :
      (classAnchorGroupEntryProgram contextEncoding d
        fallback operation arity support label oracle).run
          (((((context, (markers, rows)),
            (index.val, List.ofFn anchor)), cache),
              classId), value) = row := by
    rw [classAnchorGroupEntryProgram_run]
    exact hrun
  have hmember : row ∈
      (classAnchorGroupRowsProgram contextEncoding d
        fallback operation arity support label oracle).run
          ((((context, (markers, rows)),
            (index.val, List.ofFn anchor)), cache), classId) := by
    rw [classAnchorGroupRowsProgram_run]
    exact List.mem_map.mpr ⟨value, hgroup, hentry⟩
  have hprefix : child <+: List.ofFn witness := by
    rw [hwitness, ← hrun]
    exact classExtensionRowProgram_prefix
      contextEncoding d fallback operation arity
      support label oracle context markers rows cache
      classId child
  obtain ⟨hcoord, hearlier⟩ :=
    child_prefix_fields anchor witness index value hprefix
  refine ⟨witness, ?_, ⟨hsupport, hlabel⟩,
    hcoord, hearlier⟩
  rw [hwitness]
  exact hmember

/-- Every printed group row is a complete tuple of the selected
class. The result remains valid when the group is empty. -/
theorem classAnchorGroupRowsProgram_sound
    {Context : Type}
    (contextEncoding : BitEncoding Context)
    (d : ℕ) (fallback : Fin d)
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
    (hroot : physicalKnownTypes cache
      ⟨0, Nat.zero_lt_succ (arity context)⟩ =
        levelTypes (support context)
          (label context) 0)
    (classId : Fin d)
    (hpreservesClass : PreservesRelation operation
      (LabelledClassFiber (support context)
        (label context) classId))
    (anchor : Fin (arity context) → Fin d)
    (hanchor : LabelledClassFiber
      (support context) (label context) classId anchor)
    (index : Fin (arity context))
    (row : List (Fin d))
    (hrow : row ∈
      (classAnchorGroupRowsProgram contextEncoding d
        fallback operation arity support label oracle).run
          ((((context, (markers, rows)),
            (index.val, List.ofFn anchor)), cache), classId)) :
    ∃ witness : Fin (arity context) → Fin d,
      List.ofFn witness = row ∧
      LabelledClassFiber (support context)
        (label context) classId witness := by
  rw [classAnchorGroupRowsProgram_run] at hrow
  obtain ⟨value, hgroup, hrowEq⟩ :=
    List.mem_map.mp hrow
  have hconnected : CoPrefixAt
      (LabelledClassFiber (support context)
        (label context) classId)
      index (anchor index) value :=
    (classCoPrefixGroupProgram_mem_iff
      contextEncoding d fallback operation hmalTsev
      arity support label oracle context
      hpreservesSupport hpartition markers hlen rows
      hrows hframe cache hcache hclosed hroot classId
      hpreservesClass anchor hanchor index value).1
        hgroup
  let child := (List.ofFn anchor).take index.val ++ [value]
  have hclass : classId ∈ prefixType
      (support context) (label context) child :=
    (classId_mem_childPrefixType_iff_coPrefixAt
      (support context) (label context) classId
      operation hmalTsev hpreservesClass anchor
      hanchor index value).2 hconnected
  obtain ⟨printed, hprint, _, witness, hsupport,
      hlabel, hwitness⟩ :=
    classExtensionRowProgram_exact
      contextEncoding d fallback operation hmalTsev
      arity support label oracle context
      hpreservesSupport hpartition markers hlen rows
      hrows hframe cache hcache hclosed hroot
      classId child hclass
  have hentry :
      (classAnchorGroupEntryProgram contextEncoding d
        fallback operation arity support label oracle).run
          (((((context, (markers, rows)),
            (index.val, List.ofFn anchor)), cache),
              classId), value) = printed := by
    rw [classAnchorGroupEntryProgram_run]
    exact hprint
  refine ⟨witness, ?_, ⟨hsupport, hlabel⟩⟩
  exact hwitness.trans (hentry.symm.trans hrowEq)

end SymPlGH.Problem.CaiChen
