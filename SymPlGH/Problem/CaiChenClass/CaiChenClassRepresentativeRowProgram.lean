module

public import SymPlGH.Problem.CaiChenClass.CaiChenClassExtensionRowProgram
public import SymPlGH.Problem.CaiChen.CaiChenFirstClassObservedProgram
public import SymPlGH.Complexity.Structured.RetainedWordRow
public import SymPlGH.Complexity.Structured.FramedListSingleton

/-!
# Source-paid representatives of one Cai–Chen class

The physical first-coordinate colour scan supplies one colour per
observed class fibre. A retained-row host feeds each singleton colour
prefix to the marker-bounded class extension machine. The result is
one complete representative per observed first-coordinate colour.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Core
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open SymPlGH.Complexity.TM2ThreadedListFold

abbrev F_caiChenClassRepresentativeRowProgram (d : ℕ) := finBitEncoding d
abbrev Row_caiChenClassRepresentativeRowProgram (d : ℕ) := listBitEncoding (F_caiChenClassRepresentativeRowProgram d)
abbrev Rows_caiChenClassRepresentativeRowProgram (d : ℕ) := listBitEncoding (Row_caiChenClassRepresentativeRowProgram d)
abbrev CaiChenClassRepresentativeRowProgram.Cache (d : ℕ) := listBitEncoding (Rows_caiChenClassRepresentativeRowProgram d)
open CaiChenClassRepresentativeRowProgram
abbrev Markers_caiChenClassRepresentativeRowProgram := listBitEncoding unitBitEncoding
abbrev State_caiChenClassRepresentativeRowProgram (d : ℕ) :=
  prodBitEncoding Markers_caiChenClassRepresentativeRowProgram (Rows_caiChenClassRepresentativeRowProgram d)
abbrev CaiChenClassRepresentativeRowProgram.StateCache (d : ℕ) :=
  prodBitEncoding (State_caiChenClassRepresentativeRowProgram d) (Cache d)
abbrev CaiChenClassRepresentativeRowProgram.ContextState {Context : Type}
    (contextEncoding : BitEncoding Context)
    (d : ℕ) :=
  prodBitEncoding contextEncoding (StateCache d)
abbrev Input_caiChenClassRepresentativeRowProgram {Context : Type}
    (contextEncoding : BitEncoding Context)
    (d : ℕ) :=
  prodBitEncoding (ContextState contextEncoding d) (F_caiChenClassRepresentativeRowProgram d)
abbrev Entry_caiChenClassRepresentativeRowProgram {Context : Type}
    (contextEncoding : BitEncoding Context)
    (d : ℕ) :=
  prodBitEncoding (Input_caiChenClassRepresentativeRowProgram contextEncoding d) (F_caiChenClassRepresentativeRowProgram d)

/-- One source-paid class completion for an observed first-coordinate
colour. The source frame, cache and selected class identifier are
retained in every row entry. -/
noncomputable def classRepresentativeEntryProgram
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
      (((Context ×
          ((List Unit × List (List (Fin d))) ×
            List (List (List (Fin d))))) × Fin d) ×
        Fin d)
      (List (Fin d))
      (Entry_caiChenClassRepresentativeRowProgram contextEncoding d) (Row_caiChenClassRepresentativeRowProgram d) := by
  let E := Entry_caiChenClassRepresentativeRowProgram contextEncoding d
  let I := Input_caiChenClassRepresentativeRowProgram contextEncoding d
  let CS := ContextState contextEncoding d
  let SC := StateCache d
  let S := State_caiChenClassRepresentativeRowProgram d
  let retained : Program _ _ E I :=
    projectFirst I (F_caiChenClassRepresentativeRowProgram d)
  let colour : Program _ _ E (F_caiChenClassRepresentativeRowProgram d) :=
    projectSecond I (F_caiChenClassRepresentativeRowProgram d)
  let contextState : Program _ _ E CS :=
    (projectFirst CS (F_caiChenClassRepresentativeRowProgram d)).comp retained
  let classId : Program _ _ E (F_caiChenClassRepresentativeRowProgram d) :=
    (projectSecond CS (F_caiChenClassRepresentativeRowProgram d)).comp retained
  let context : Program _ Context E contextEncoding :=
    (projectFirst contextEncoding SC).comp contextState
  let stateCache : Program _
      ((List Unit × List (List (Fin d))) ×
        List (List (List (Fin d)))) E SC :=
    (projectSecond contextEncoding SC).comp contextState
  let state : Program _
      (List Unit × List (List (Fin d))) E S :=
    (projectFirst S (Cache d)).comp stateCache
  let cache : Program _
      (List (List (List (Fin d)))) E (Cache d) :=
    (projectSecond S (Cache d)).comp stateCache
  let pre : Program _ (List (Fin d)) E (Row_caiChenClassRepresentativeRowProgram d) :=
    (singletonFramedList (F_caiChenClassRepresentativeRowProgram d)).comp colour
  let request :=
    (((context.fanout state).fanout cache).fanout
      classId).fanout pre
  exact (classExtensionRowProgram contextEncoding d
    default operation arity support label oracle).comp request

/-- The representative entry program computes one entry. -/
@[simp] theorem classRepresentativeEntryProgram_run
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
    (context : Context) (markers : List Unit)
    (rows : List (List (Fin d)))
    (cache : List (List (List (Fin d))))
    (classId colour : Fin d) :
    (classRepresentativeEntryProgram contextEncoding d
      default operation arity support label oracle).run
        (((context, ((markers, rows), cache)), classId),
          colour) =
      (classExtensionRowProgram contextEncoding d
        default operation arity support label oracle).run
          (((((context, (markers, rows)), cache),
            classId), [colour])) := by
  rfl

/-- A standard-TM2 program prints one complete row for every colour
observed in the chosen class fibre. -/
noncomputable def classRepresentativeRowProgram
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
            List (List (List (Fin d))))) × Fin d)
      (List (List (Fin d)))
      (Input_caiChenClassRepresentativeRowProgram contextEncoding d) (Rows_caiChenClassRepresentativeRowProgram d) :=
  (retainedWordRow
    (classRepresentativeEntryProgram contextEncoding d
      default operation arity support label oracle)).comp
        ((Program.identity (Input_caiChenClassRepresentativeRowProgram contextEncoding d)).fanout
          (firstClassObservedProgram contextEncoding d
            default operation arity support label oracle))

/-- The representative row program computes the class representative row. -/
@[simp] theorem classRepresentativeRowProgram_run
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
    (context : Context) (markers : List Unit)
    (rows : List (List (Fin d)))
    (cache : List (List (List (Fin d))))
    (classId : Fin d) :
    (classRepresentativeRowProgram contextEncoding d
      default operation arity support label oracle).run
        ((context, ((markers, rows), cache)), classId) =
      ((firstClassObservedProgram contextEncoding d
        default operation arity support label oracle).run
          ((context, ((markers, rows), cache)), classId)).map
            (fun colour =>
              (classExtensionRowProgram contextEncoding d
                default operation arity support label oracle).run
                  (((((context, (markers, rows)), cache),
                    classId), [colour]))) := by
  simp [classRepresentativeRowProgram]

/-- Exactly one output row is printed for each observed colour,
with the same list order. -/
theorem classRepresentativeRowProgram_count_eq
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
    (context : Context) (markers : List Unit)
    (rows : List (List (Fin d)))
    (cache : List (List (List (Fin d))))
    (classId : Fin d) :
    ((classRepresentativeRowProgram contextEncoding d
      default operation arity support label oracle).run
        ((context, ((markers, rows), cache)), classId)).length =
    ((firstClassObservedProgram contextEncoding d
      default operation arity support label oracle).run
        ((context, ((markers, rows), cache)), classId)).length := by
  rw [classRepresentativeRowProgram_run, List.length_map]

/-- The output has no more rows than the fixed domain size. -/
theorem classRepresentativeRowProgram_count_bound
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
    (context : Context) (markers : List Unit)
    (rows : List (List (Fin d)))
    (cache : List (List (List (Fin d))))
    (classId : Fin d) :
    ((classRepresentativeRowProgram contextEncoding d
      default operation arity support label oracle).run
        ((context, ((markers, rows), cache)), classId)).length ≤ d := by
  rw [classRepresentativeRowProgram_count_eq]
  exact (firstClassObservedProgram_bound
    contextEncoding d default operation arity support
    label oracle context markers rows cache classId).2

private theorem stateAfter_retained_prefix
    {Retained Element : Type}
    (step : ((Retained × List Element) × Unit) →
      (Retained × List Element))
    (retained : Retained)
    (hstep : ∀ pre marker,
      (step ((retained, pre), marker)).1 = retained ∧
      pre <+: (step ((retained, pre), marker)).2)
    (fuel : List Unit) (pre : List Element) :
    pre <+: (stateAfter step (retained, pre) fuel).2 := by
  induction fuel generalizing pre with
  | nil => simp
  | cons marker rest ih =>
      obtain ⟨hretained, hprefix⟩ := hstep pre marker
      have hpair : step ((retained, pre), marker) =
          (retained,
            (step ((retained, pre), marker)).2) :=
        Prod.ext hretained rfl
      change pre <+:
        (stateAfter step
          (step ((retained, pre), marker)) rest).2
      rw [hpair]
      exact hprefix.trans
        (ih (step ((retained, pre), marker)).2)

/-- Completing a class row retains its supplied prefix, regardless
of whether a physical extension step finds a child. -/
theorem classExtensionRowProgram_prefix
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
    (context : Context) (markers : List Unit)
    (rows : List (List (Fin d)))
    (cache : List (List (List (Fin d))))
    (classId : Fin d) (pre : List (Fin d)) :
    pre <+:
      (classExtensionRowProgram contextEncoding d
        default operation arity support label oracle).run
          (((((context, (markers, rows)), cache),
            classId), pre)) := by
  rw [classExtensionRowProgram_run]
  apply stateAfter_retained_prefix
  intro word marker
  rw [classExtensionFoldClient_run]
  constructor
  · rfl
  · rw [classExtensionStepProgram_run]
    dsimp only
    split
    · exact List.prefix_append _ _
    · exact List.prefix_refl _

/-- Every printed representative belongs to the selected complete
class fibre. The source frame and cache hypotheses are those used by
the physical first-colour scan and class extension. -/
theorem classRepresentativeRowProgram_exact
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
    (classId : Fin d) (row : List (Fin d))
    (hrow : row ∈
      (classRepresentativeRowProgram contextEncoding d
        default operation arity support label oracle).run
          ((context, ((markers, rows), cache)), classId)) :
    row.length = arity context ∧
      ∃ tuple : Fin (arity context) → Fin d,
        support context tuple ∧
        label context tuple = classId ∧
        List.ofFn tuple = row := by
  rw [classRepresentativeRowProgram_run] at hrow
  obtain ⟨colour, hcolour, rfl⟩ := List.mem_map.mp hrow
  have hclass : classId ∈ prefixType
      (support context) (label context) [colour] :=
    (classId_mem_firstPrefixType_iff
      (support context) (label context)
      hpositive classId colour).2
        ((firstClassObservedProgram_exact
          contextEncoding d default operation hmalTsev
          arity support label oracle context hpositive
          hpreserves hpartition markers hlen rows hrows
          hframe cache hcache hclosed hroot
          classId colour).1 hcolour)
  obtain ⟨completed, hcompleted, hlength, htuple⟩ :=
    classExtensionRowProgram_exact
      contextEncoding d default operation hmalTsev
      arity support label oracle context hpreserves
      hpartition markers hlen rows hrows hframe cache
      hcache hclosed hroot classId [colour] hclass
  rw [hcompleted]
  exact ⟨hlength, htuple⟩

/-- The first coordinates of the printed representatives are exactly
the observed colours of the selected class. -/
theorem classRepresentativeRowProgram_firstColour_iff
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
        default operation arity support label oracle).run
          ((context, ((markers, rows), cache)), classId) ↔
      ∃ row ∈
        (classRepresentativeRowProgram contextEncoding d
          default operation arity support label oracle).run
            ((context, ((markers, rows), cache)), classId),
          row.head? = some colour := by
  constructor
  · intro hcolour
    let row :=
      (classExtensionRowProgram contextEncoding d
        default operation arity support label oracle).run
          (((((context, (markers, rows)), cache),
            classId), [colour]))
    have hrow : row ∈
        (classRepresentativeRowProgram contextEncoding d
          default operation arity support label oracle).run
            ((context, ((markers, rows), cache)), classId) := by
      rw [classRepresentativeRowProgram_run]
      exact List.mem_map.mpr ⟨colour, hcolour, rfl⟩
    refine ⟨row, hrow, ?_⟩
    have hprefix : [colour] <+: row :=
      classExtensionRowProgram_prefix
        contextEncoding d default operation arity
        support label oracle context markers rows
        cache classId [colour]
    obtain ⟨tail, htail⟩ := hprefix
    rw [← htail]
    rfl
  · rintro ⟨row, hrow, hhead⟩
    obtain ⟨_, tuple, hsupport, hlabel, htuple⟩ :=
      classRepresentativeRowProgram_exact
        contextEncoding d default operation hmalTsev
        arity support label oracle context hpositive
        hpreserves hpartition markers hlen rows hrows
        hframe cache hcache hclosed hroot classId row
        hrow
    have hfirst : tuple ⟨0, hpositive⟩ = colour := by
      have hheadTuple : (List.ofFn tuple).head? =
          some colour := by
        rw [htuple]
        exact hhead
      have hex : ∃ h : 0 < arity context,
          tuple ⟨0, h⟩ = colour := by
        simpa [List.head?_eq_getElem?] using hheadTuple
      obtain ⟨_, hvalue⟩ := hex
      exact hvalue
    exact (firstClassObservedProgram_exact
      contextEncoding d default operation hmalTsev
      arity support label oracle context hpositive
      hpreserves hpartition markers hlen rows hrows
      hframe cache hcache hclosed hroot
      classId colour).2
        ⟨tuple, ⟨hsupport, hlabel⟩, hfirst⟩

end SymPlGH.Problem.CaiChen
