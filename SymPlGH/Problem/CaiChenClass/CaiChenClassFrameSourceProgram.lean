module

public import SymPlGH.Problem.CaiChenClass.CaiChenClassSeedGroupFrameProgram
public import SymPlGH.Problem.CaiChenClass.CaiChenClassLabelSequenceOriginalRowsSound
public import SymPlGH.Problem.CaiChen.CaiChenSelectedSwapSourceClassRowsBound
public import SymPlGH.Problem.CaiChenClass.CaiChenClassAnchorGroupRowsProgram

/-!
# One physical source for a ray-class frame

The input carries the context, ambient support frame, completed
original-order type cache, and class identifier. Every selected
coordinate seed call receives that same support frame; every
co-prefix group call also receives the original-order cache.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Complexity.Structured


abbrev F_caiChenClassFrameSourceProgram (d : ℕ) := finBitEncoding d
abbrev Row_caiChenClassFrameSourceProgram (d : ℕ) := listBitEncoding (F_caiChenClassFrameSourceProgram d)
abbrev Rows_caiChenClassFrameSourceProgram (d : ℕ) := listBitEncoding (Row_caiChenClassFrameSourceProgram d)
abbrev CaiChenClassFrameSourceProgram.Cache (d : ℕ) := listBitEncoding (Rows_caiChenClassFrameSourceProgram d)
open CaiChenClassFrameSourceProgram
abbrev Markers_caiChenClassFrameSourceProgram := listBitEncoding unitBitEncoding
abbrev State_caiChenClassFrameSourceProgram (d : ℕ) :=
  prodBitEncoding Markers_caiChenClassFrameSourceProgram (Rows_caiChenClassFrameSourceProgram d)
abbrev Key_caiChenClassFrameSourceProgram (d : ℕ) :=
  prodBitEncoding natBitEncoding (Row_caiChenClassFrameSourceProgram d)

/-- The source of a ray-class frame: a context with frame markers and rows. -/
abbrev ClassFrameSource (Context : Type) (d : ℕ) :=
  (Context × ((List Unit × List (List (Fin d))) ×
    List (List (List (Fin d))))) × Fin d

/-- The bit encoding of `ClassFrameSource Context d`. -/
abbrev classFrameSourceEncoding
    {Context : Type}
    (contextEncoding : BitEncoding Context) (d : ℕ) :
    BitEncoding (ClassFrameSource Context d) :=
  prodBitEncoding
    (prodBitEncoding contextEncoding
      (prodBitEncoding (State_caiChenClassFrameSourceProgram d) (Cache d)))
    (F_caiChenClassFrameSourceProgram d)

attribute [local irreducible]
  selectedSwapSourceClassRowsProgram
  classAnchorGroupRowsProgram

/-- From the retained class-frame source and one physical coordinate,
print all original-order seed rows at that coordinate. -/
noncomputable def classFrameSeedEntryProgram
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
    (reset : PhysicalTypeSearchFullState
      (NumericSwapSequenceContext Context) d) :
    Program (ClassFrameSource Context d × ℕ)
      (List (List (Fin d)))
      (prodBitEncoding
        (classFrameSourceEncoding contextEncoding d)
        natBitEncoding) (Rows_caiChenClassFrameSourceProgram d) := by
  let SC := prodBitEncoding contextEncoding
    (prodBitEncoding (State_caiChenClassFrameSourceProgram d) (Cache d))
  let In := classFrameSourceEncoding contextEncoding d
  let E := prodBitEncoding In natBitEncoding
  let retained : Program _ _ E In :=
    projectFirst In natBitEncoding
  let index : Program _ _ E natBitEncoding :=
    projectSecond In natBitEncoding
  let base : Program _ _ E SC :=
    (projectFirst SC (F_caiChenClassFrameSourceProgram d)).comp retained
  let classId : Program _ _ E (F_caiChenClassFrameSourceProgram d) :=
    (projectSecond SC (F_caiChenClassFrameSourceProgram d)).comp retained
  let context : Program _ _ E contextEncoding :=
    (projectFirst contextEncoding
      (prodBitEncoding (State_caiChenClassFrameSourceProgram d) (Cache d))).comp base
  let stateCache : Program _ _ E
      (prodBitEncoding (State_caiChenClassFrameSourceProgram d) (Cache d)) :=
    (projectSecond contextEncoding
      (prodBitEncoding (State_caiChenClassFrameSourceProgram d) (Cache d))).comp base
  let state : Program _ _ E (State_caiChenClassFrameSourceProgram d) :=
    (projectFirst (State_caiChenClassFrameSourceProgram d) (Cache d)).comp stateCache
  let request := (context.fanout (state.fanout index)).fanout
    classId
  exact (selectedSwapSourceClassRowsProgram
    contextEncoding d fallback operation arity support
    label oracle reset).comp request

/-- The seed entry program computes one seed entry. -/
@[simp] theorem classFrameSeedEntryProgram_run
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
    (reset : PhysicalTypeSearchFullState
      (NumericSwapSequenceContext Context) d)
    (context : Context) (markers : List Unit)
    (rows : List (List (Fin d)))
    (cache : List (List (List (Fin d))))
    (classId : Fin d) (index : ℕ) :
    (classFrameSeedEntryProgram contextEncoding d
      fallback operation arity support label oracle reset).run
        (((context, ((markers, rows), cache)), classId),
          index) =
      (selectedSwapSourceClassRowsProgram
        contextEncoding d fallback operation arity support
        label oracle reset).run
          ((context, ((markers, rows), index)), classId) := by
  simp only [classFrameSeedEntryProgram,
    Program.comp_run, Program.fanout_run,
    projectFirst_run, projectSecond_run]

/-- From the same retained source and a tagged seed row, print its
complete original-order co-prefix group. -/
noncomputable def classFrameGroupEntryProgram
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
      (ClassFrameSource Context d ×
        (ℕ × List (Fin d)))
      (List (List (Fin d)))
      (prodBitEncoding
        (classFrameSourceEncoding contextEncoding d)
        (Key_caiChenClassFrameSourceProgram d)) (Rows_caiChenClassFrameSourceProgram d) := by
  let SC := prodBitEncoding contextEncoding
    (prodBitEncoding (State_caiChenClassFrameSourceProgram d) (Cache d))
  let In := classFrameSourceEncoding contextEncoding d
  let E := prodBitEncoding In (Key_caiChenClassFrameSourceProgram d)
  let retained : Program _ _ E In :=
    projectFirst In (Key_caiChenClassFrameSourceProgram d)
  let key : Program _ _ E (Key_caiChenClassFrameSourceProgram d) :=
    projectSecond In (Key_caiChenClassFrameSourceProgram d)
  let base : Program _ _ E SC :=
    (projectFirst SC (F_caiChenClassFrameSourceProgram d)).comp retained
  let classId : Program _ _ E (F_caiChenClassFrameSourceProgram d) :=
    (projectSecond SC (F_caiChenClassFrameSourceProgram d)).comp retained
  let context : Program _ _ E contextEncoding :=
    (projectFirst contextEncoding
      (prodBitEncoding (State_caiChenClassFrameSourceProgram d) (Cache d))).comp base
  let stateCache : Program _ _ E
      (prodBitEncoding (State_caiChenClassFrameSourceProgram d) (Cache d)) :=
    (projectSecond contextEncoding
      (prodBitEncoding (State_caiChenClassFrameSourceProgram d) (Cache d))).comp base
  let state : Program _ _ E (State_caiChenClassFrameSourceProgram d) :=
    (projectFirst (State_caiChenClassFrameSourceProgram d) (Cache d)).comp stateCache
  let cache : Program _ _ E (Cache d) :=
    (projectSecond (State_caiChenClassFrameSourceProgram d) (Cache d)).comp stateCache
  let request :=
    (((context.fanout state).fanout key).fanout cache).fanout
      classId
  exact (classAnchorGroupRowsProgram
    contextEncoding d fallback operation arity support
    label oracle).comp request

/-- The group entry program computes one group entry. -/
@[simp] theorem classFrameGroupEntryProgram_run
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
    (cache : List (List (List (Fin d))))
    (classId : Fin d) (index : ℕ)
    (anchor : List (Fin d)) :
    (classFrameGroupEntryProgram contextEncoding d
      fallback operation arity support label oracle).run
        (((context, ((markers, rows), cache)), classId),
          (index, anchor)) =
      (classAnchorGroupRowsProgram contextEncoding d
        fallback operation arity support label oracle).run
          ((((context, (markers, rows)),
            (index, anchor)), cache), classId) := by
  simp only [classFrameGroupEntryProgram,
    Program.comp_run, Program.fanout_run,
    projectFirst_run, projectSecond_run]

/-- One standard-TM2 program prints all selected-coordinate class
seeds and all their co-prefix group rows from a single encoded
source. -/
noncomputable def classFrameSourceProgram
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
    (reset : PhysicalTypeSearchFullState
      (NumericSwapSequenceContext Context) d) :
    Program (ClassFrameSource Context d)
      (List (List (Fin d)))
      (classFrameSourceEncoding contextEncoding d)
      (Rows_caiChenClassFrameSourceProgram d) := by
  let SC := prodBitEncoding contextEncoding
    (prodBitEncoding (State_caiChenClassFrameSourceProgram d) (Cache d))
  let In := classFrameSourceEncoding contextEncoding d
  let base : Program _ _ In SC :=
    projectFirst SC (F_caiChenClassFrameSourceProgram d)
  let context : Program _ _ In contextEncoding :=
    (projectFirst contextEncoding
      (prodBitEncoding (State_caiChenClassFrameSourceProgram d) (Cache d))).comp base
  let stateCache : Program _ _ In
      (prodBitEncoding (State_caiChenClassFrameSourceProgram d) (Cache d)) :=
    (projectSecond contextEncoding
      (prodBitEncoding (State_caiChenClassFrameSourceProgram d) (Cache d))).comp base
  let state : Program _ _ In (State_caiChenClassFrameSourceProgram d) :=
    (projectFirst (State_caiChenClassFrameSourceProgram d) (Cache d)).comp stateCache
  let markers : Program _ _ In Markers_caiChenClassFrameSourceProgram :=
    (projectFirst Markers_caiChenClassFrameSourceProgram (Rows_caiChenClassFrameSourceProgram d)).comp state
  exact seedGroupFrameProgram In d markers
    (classFrameSeedEntryProgram contextEncoding d
      fallback operation arity support label oracle reset)
    (classFrameGroupEntryProgram contextEncoding d
      fallback operation arity support label oracle)

/-- The frame source program computes the class frame source. -/
@[simp] theorem classFrameSourceProgram_run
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
    (reset : PhysicalTypeSearchFullState
      (NumericSwapSequenceContext Context) d)
    (context : Context) (markers : List Unit)
    (rows : List (List (Fin d)))
    (cache : List (List (List (Fin d))))
    (classId : Fin d) :
    (classFrameSourceProgram contextEncoding d fallback
      operation arity support label oracle reset).run
        ((context, ((markers, rows), cache)), classId) =
      ((List.range markers.length).flatMap fun index =>
        (selectedSwapSourceClassRowsProgram
          contextEncoding d fallback operation arity
          support label oracle reset).run
            ((context, ((markers, rows), index)), classId)) ++
      ((List.range markers.length).flatMap fun index =>
        ((selectedSwapSourceClassRowsProgram
          contextEncoding d fallback operation arity
          support label oracle reset).run
            ((context, ((markers, rows), index)), classId)).flatMap
              fun anchor =>
                (classAnchorGroupRowsProgram contextEncoding d
                  fallback operation arity support label
                  oracle).run
                    ((((context, (markers, rows)),
                      (index, anchor)), cache), classId)) := by
  simp only [classFrameSourceProgram,
    seedGroupFrameProgram_run,
    classFrameSeedEntryProgram_run,
    classFrameGroupEntryProgram_run,
    Program.comp_run,
    projectFirst_run, projectSecond_run]

/-- The physical numeric sweep has the semantic class-frame row
list at any declared marker arity. -/
theorem classFrameSourceProgram_run_typed
    {Context : Type}
    (contextEncoding : BitEncoding Context)
    (d n : ℕ) (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (arity : Context → ℕ)
    (support : (context : Context) →
      (Fin (arity context) → Fin d) → Prop)
    (label : (context : Context) →
      (Fin (arity context) → Fin d) → Fin d)
    (oracle : CostedClassLabelOracle
      Context contextEncoding d arity support label)
    (reset : PhysicalTypeSearchFullState
      (NumericSwapSequenceContext Context) d)
    (context : Context) (markers : List Unit)
    (hlen : markers.length = n)
    (rows : List (List (Fin d)))
    (cache : List (List (List (Fin d))))
    (classId : Fin d) :
    (classFrameSourceProgram contextEncoding d fallback
      operation arity support label oracle reset).run
        ((context, ((markers, rows), cache)), classId) =
      classSeedGroupRows
        (fun index : Fin n =>
          (selectedSwapSourceClassRowsProgram
            contextEncoding d fallback operation arity
            support label oracle reset).run
              ((context, ((markers, rows), index.val)),
                classId))
        (fun index anchor =>
          (classAnchorGroupRowsProgram contextEncoding d
            fallback operation arity support label oracle).run
              ((((context, (markers, rows)),
                (index.val, anchor)), cache), classId)) := by
  rw [classFrameSourceProgram_run, hlen]
  rw [← List.map_coe_finRange_eq_range]
  simp only [List.flatMap_map]
  rfl

/-- The costed source program prints at most `n*d + n*d*d` rows.
The bound depends only on the physical arity and fixed domain, not
on a semantic class enumeration. -/
theorem classFrameSourceProgram_length_le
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
    (reset : PhysicalTypeSearchFullState
      (NumericSwapSequenceContext Context) d)
    (context : Context) (markers : List Unit)
    (rows : List (List (Fin d)))
    (cache : List (List (List (Fin d))))
    (classId : Fin d) :
    ((classFrameSourceProgram contextEncoding d fallback
      operation arity support label oracle reset).run
        ((context, ((markers, rows), cache)),
          classId)).length ≤
      markers.length * d + markers.length * d * d := by
  rw [classFrameSourceProgram_run_typed
    contextEncoding d markers.length fallback operation
    arity support label oracle reset context markers rfl
    rows cache classId]
  apply classSeedGroupRows_length_le
  · intro index
    exact selectedSwapSourceClassRowsProgram_count_le
      contextEncoding d fallback operation arity support
      label oracle reset
      (context, ((markers, rows), index.val)) classId
  · intro index anchor
    exact classAnchorGroupRowsProgram_count_le
      contextEncoding d fallback operation arity support
      label oracle
      ((((context, (markers, rows)),
        (index.val, anchor)), cache), classId)

end SymPlGH.Problem.CaiChen
