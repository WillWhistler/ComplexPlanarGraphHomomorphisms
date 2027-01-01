module

public import SymPlGH.Problem.CaiChen.CaiChenCompletedPrefixQueryProgram
public import SymPlGH.Problem.CaiChenClass.CaiChenClassCoPrefixType
public import SymPlGH.Problem.CaiChen.CaiChenTypeCacheProgram
public import SymPlGH.Complexity.Structured.Option

/-!
# A costed class-colour test from a completed type cache

The completed-prefix query returns an optional physical type row.
This module tests a supplied class identifier against that row using
the source-paid list membership machine. Correctness is
conditional on the same explicit label oracle, Type Partition and
completed-cache hypotheses as the underlying query.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Core
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

abbrev F_caiChenFirstClassColourProgram (d : ℕ) := finBitEncoding d
abbrev Row_caiChenFirstClassColourProgram (d : ℕ) := listBitEncoding (F_caiChenFirstClassColourProgram d)
abbrev Rows_caiChenFirstClassColourProgram (d : ℕ) := listBitEncoding (Row_caiChenFirstClassColourProgram d)
abbrev CaiChenFirstClassColourProgram.Cache (d : ℕ) := listBitEncoding (Rows_caiChenFirstClassColourProgram d)
open CaiChenFirstClassColourProgram
abbrev Markers_caiChenFirstClassColourProgram := listBitEncoding unitBitEncoding
abbrev State_caiChenFirstClassColourProgram (d : ℕ) :=
  prodBitEncoding Markers_caiChenFirstClassColourProgram (Rows_caiChenFirstClassColourProgram d)
abbrev CaiChenFirstClassColourProgram.Request (d : ℕ) :=
  prodBitEncoding (State_caiChenFirstClassColourProgram d) (Row_caiChenFirstClassColourProgram d)
abbrev CaiChenFirstClassColourProgram.QueryInput {Context : Type}
    (contextEncoding : BitEncoding Context)
    (d : ℕ) :=
  prodBitEncoding
    (prodBitEncoding contextEncoding (Request d))
    (Cache d)
abbrev QueryOutput (d : ℕ) :=
  prodBitEncoding (optionBitEncoding (Row_caiChenFirstClassColourProgram d))
    (optionBitEncoding (Row_caiChenFirstClassColourProgram d))
abbrev Input_caiChenFirstClassColourProgram {Context : Type}
    (contextEncoding : BitEncoding Context)
    (d : ℕ) :=
  prodBitEncoding (QueryInput contextEncoding d)
    (F_caiChenFirstClassColourProgram d)

/-- Membership in an optional physical type row. An absent row
means false on every input, including malformed prefixes. -/
noncomputable def classMemberOptionalTypeProgram
    (d : ℕ) :
    Program (Fin d × Option (List (Fin d))) Bool
      (prodBitEncoding (F_caiChenFirstClassColourProgram d)
        (optionBitEncoding (Row_caiChenFirstClassColourProgram d)))
      boolBitEncoding := by
  let In := prodBitEncoding (F_caiChenFirstClassColourProgram d)
    (optionBitEncoding (Row_caiChenFirstClassColourProgram d))
  let classId : Program _ (Fin d) In (F_caiChenFirstClassColourProgram d) :=
    projectFirst (F_caiChenFirstClassColourProgram d)
      (optionBitEncoding (Row_caiChenFirstClassColourProgram d))
  let optionalRow : Program _
      (Option (List (Fin d))) In
      (optionBitEncoding (Row_caiChenFirstClassColourProgram d)) :=
    projectSecond (F_caiChenFirstClassColourProgram d)
      (optionBitEncoding (Row_caiChenFirstClassColourProgram d))
  let row : Program _ (List (Fin d)) In
      (Row_caiChenFirstClassColourProgram d) :=
    (optionGetD (Row_caiChenFirstClassColourProgram d) []).comp optionalRow
  exact (classMemberProgram d).comp
    (classId.fanout row)

/-- The membership test checks whether a class lies in a row. -/
@[simp] theorem classMemberOptionalTypeProgram_run
    (d : ℕ) (classId : Fin d)
    (row : Option (List (Fin d))) :
    (classMemberOptionalTypeProgram d).run
      (classId, row) =
        decide (classId ∈ row.getD []) := by
  rfl

/-- Ask for a completed physical prefix type and test one class
identifier in its optional type row. -/
noncomputable def classIdInCompletedPrefixProgram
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
            List (Fin d))) ×
        List (List (List (Fin d)))) × Fin d)
      Bool (Input_caiChenFirstClassColourProgram contextEncoding d)
        boolBitEncoding := by
  let In := Input_caiChenFirstClassColourProgram contextEncoding d
  let Q := QueryInput contextEncoding d
  let O := optionBitEncoding (Row_caiChenFirstClassColourProgram d)
  let queryInput : Program _
      ((Context ×
          ((List Unit × List (List (Fin d))) ×
            List (Fin d))) ×
        List (List (List (Fin d))))
      In Q := projectFirst Q (F_caiChenFirstClassColourProgram d)
  let classId : Program _ (Fin d) In
      (F_caiChenFirstClassColourProgram d) := projectSecond Q (F_caiChenFirstClassColourProgram d)
  let queryOutput : Program _
      (Option (List (Fin d)) ×
        Option (List (Fin d)))
      In (QueryOutput d) :=
    (completedPrefixTypeQueryProgram
      contextEncoding d default operation
      arity support label oracle).comp queryInput
  let typeRow : Program _
      (Option (List (Fin d))) In O :=
    (projectSecond O O).comp queryOutput
  exact (classMemberOptionalTypeProgram d).comp
    (classId.fanout typeRow)

/-- The completed prefix test checks whether a class occurs in the completed prefix. -/
@[simp] theorem classIdInCompletedPrefixProgram_run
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
    (input :
      (Context ×
        ((List Unit × List (List (Fin d))) ×
          List (Fin d))) ×
        List (List (List (Fin d))))
    (classId : Fin d) :
    (classIdInCompletedPrefixProgram
      contextEncoding d default operation
      arity support label oracle).run
        (input, classId) =
      decide (classId ∈
        ((completedPrefixTypeQueryProgram
          contextEncoding d default operation
          arity support label oracle).run
            input).2.getD []) := by
  rfl

/-- On a supported prefix, the Boolean program decides membership
of one class in its exact prefix type. The completed cache, Type
Partition and costed label oracle remain explicit premises. -/
theorem classIdInCompletedPrefixProgram_exact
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
    (pre : List (Fin d))
    (target : Fin (arity context) → Fin d)
    (hsupported : support context target)
    (hpre : (List.ofFn target).take
      pre.length = pre)
    (classId : Fin d) :
    (classIdInCompletedPrefixProgram
      contextEncoding d default operation
      arity support label oracle).run
        (((context, ((markers, rows), pre)), cache),
          classId) =
      decide (classId ∈ prefixType
        (support context) (label context) pre) := by
  obtain ⟨fullRow, typeRow, hquery, _, _, _,
    htype⟩ :=
    completedPrefixTypeQueryProgram_exact
      contextEncoding d default operation
      hmalTsev arity support label oracle
      context hpreserves hpartition markers
      hlen rows hrows hframe cache hcache
      hclosed hroot pre target hsupported hpre
  rw [classIdInCompletedPrefixProgram_run,
    hquery]
  change decide (classId ∈ typeRow) =
    decide (classId ∈ prefixType
      (support context) (label context) pre)
  rw [← htype]
  simp

/-- At positive arity, the singleton first-coordinate type contains
a class exactly when that class has a tuple of the queried colour. -/
theorem classId_mem_firstPrefixType_iff
    {d n : ℕ}
    (support : (Fin n → Fin d) → Prop)
    (label : (Fin n → Fin d) → Fin d)
    (hpositive : 0 < n)
    (classId colour : Fin d) :
    classId ∈ prefixType support label [colour] ↔
      ∃ tuple : Fin n → Fin d,
        LabelledClassFiber support label classId tuple ∧
          tuple ⟨0, hpositive⟩ = colour := by
  constructor
  · intro hmember
    obtain ⟨tuple, hsupport, hprefix, hlabel⟩ :=
      (mem_prefixType_iff support label [colour]
        classId).1 hmember
    refine ⟨tuple, ⟨hsupport, hlabel⟩, ?_⟩
    have htake : (List.ofFn tuple).head?.toList =
        [colour] := by
      simpa [List.take_one] using hprefix
    have hhead : (List.ofFn tuple).head? =
        some colour := by
      cases h : (List.ofFn tuple).head? with
      | none => simp [h] at htake
      | some value =>
          have hvalue : value = colour := by
            simpa [h] using htake
          simp [hvalue]
    have hex : ∃ h : 0 < n,
        tuple ⟨0, h⟩ = colour := by
      simpa [List.head?_eq_getElem?] using hhead
    obtain ⟨_, hvalue⟩ := hex
    exact hvalue
  · rintro ⟨tuple, ⟨hsupport, hlabel⟩,
      hcolour⟩
    apply (mem_prefixType_iff support label
      [colour] classId).2
    refine ⟨tuple, hsupport, ?_, hlabel⟩
    have hex : ∃ h : 0 < n,
        tuple ⟨0, h⟩ = colour :=
      ⟨hpositive, hcolour⟩
    simpa [List.take_one,
      List.head?_eq_getElem?] using hex

/-- Given one supported tuple of an observed first-coordinate
colour, the source-paid completed type query decides whether that
colour occurs in a chosen class fibre. No class witness is supplied
to the physical program. -/
theorem classIdInCompletedFirstPrefixProgram_eq_true_iff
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
    (colour classId : Fin d)
    (target : Fin (arity context) → Fin d)
    (hsupported : support context target)
    (hcolour : target ⟨0, hpositive⟩ = colour) :
    (classIdInCompletedPrefixProgram
      contextEncoding d default operation
      arity support label oracle).run
        (((context, ((markers, rows), [colour])),
            cache), classId) = true ↔
      ∃ tuple : Fin (arity context) → Fin d,
        LabelledClassFiber (support context)
          (label context) classId tuple ∧
          tuple ⟨0, hpositive⟩ = colour := by
  have hhead : (List.ofFn target).head? =
      some colour := by
    have hex : ∃ h : 0 < arity context,
        target ⟨0, h⟩ = colour :=
      ⟨hpositive, hcolour⟩
    simpa [List.head?_eq_getElem?] using hex
  have hpre : (List.ofFn target).take
      [colour].length = [colour] := by
    simpa [List.take_one] using
      congrArg Option.toList hhead
  rw [classIdInCompletedPrefixProgram_exact
    contextEncoding d default operation
      hmalTsev arity support label oracle
      context hpreserves hpartition markers
      hlen rows hrows hframe cache hcache
      hclosed hroot [colour] target hsupported
      hpre classId]
  simp only [decide_eq_true_eq]
  exact classId_mem_firstPrefixType_iff
    (support context) (label context)
      hpositive classId colour

end SymPlGH.Problem.CaiChen
