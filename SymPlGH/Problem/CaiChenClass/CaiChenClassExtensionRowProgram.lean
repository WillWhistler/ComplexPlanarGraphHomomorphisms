module

public import SymPlGH.Problem.CaiChenClass.CaiChenClassExtensionFoldCorrectness
public import SymPlGH.Complexity.Structured.FramedListLength
public import SymPlGH.Complexity.Structured.FramedListSplitAt

/-!
# Source-paid completion of a selected class row

The source marker row supplies one loop token for each coordinate
after the input prefix. The costed marker fold carries the original
support frame and completed type cache throughout.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Core
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open SymPlGH.Complexity.TM2ThreadedListFold

abbrev F_caiChenClassExtensionRowProgram (d : ℕ) := finBitEncoding d
abbrev Row_caiChenClassExtensionRowProgram (d : ℕ) := listBitEncoding (F_caiChenClassExtensionRowProgram d)
abbrev Rows_caiChenClassExtensionRowProgram (d : ℕ) := listBitEncoding (Row_caiChenClassExtensionRowProgram d)
abbrev CaiChenClassExtensionRowProgram.Cache (d : ℕ) := listBitEncoding (Rows_caiChenClassExtensionRowProgram d)
open CaiChenClassExtensionRowProgram
abbrev Markers_caiChenClassExtensionRowProgram := listBitEncoding unitBitEncoding
abbrev CaiChenClassExtensionRowProgram.Source (d : ℕ) :=
  prodBitEncoding Markers_caiChenClassExtensionRowProgram (Rows_caiChenClassExtensionRowProgram d)
abbrev Base_caiChenClassExtensionRowProgram {Context : Type}
    (contextEncoding : BitEncoding Context)
    (d : ℕ) :=
  prodBitEncoding contextEncoding (Source d)
abbrev CaiChenClassExtensionRowProgram.BaseCache {Context : Type}
    (contextEncoding : BitEncoding Context)
    (d : ℕ) :=
  prodBitEncoding (Base_caiChenClassExtensionRowProgram contextEncoding d)
    (Cache d)
abbrev Retained_caiChenClassExtensionRowProgram {Context : Type}
    (contextEncoding : BitEncoding Context)
    (d : ℕ) :=
  prodBitEncoding (BaseCache contextEncoding d)
    (F_caiChenClassExtensionRowProgram d)
abbrev Input_caiChenClassExtensionRowProgram {Context : Type}
    (contextEncoding : BitEncoding Context)
    (d : ℕ) :=
  prodBitEncoding (Retained_caiChenClassExtensionRowProgram contextEncoding d)
    (Row_caiChenClassExtensionRowProgram d)

/-- A costed program that completes one selected class row from an
exact prefix. It consumes the suffix of the supplied source marker
row as physical loop fuel. -/
noncomputable def classExtensionRowProgram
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
        List (List (List (Fin d)))) × Fin d) ×
        List (Fin d)))
      (List (Fin d))
      (Input_caiChenClassExtensionRowProgram contextEncoding d) (Row_caiChenClassExtensionRowProgram d) := by
  let In := Input_caiChenClassExtensionRowProgram contextEncoding d
  let R := Retained_caiChenClassExtensionRowProgram contextEncoding d
  let BC := BaseCache contextEncoding d
  let B := Base_caiChenClassExtensionRowProgram contextEncoding d
  let retained : Program _ _ In R :=
    projectFirst R (Row_caiChenClassExtensionRowProgram d)
  let pre : Program _ _ In (Row_caiChenClassExtensionRowProgram d) :=
    projectSecond R (Row_caiChenClassExtensionRowProgram d)
  let baseCache : Program _ _ In BC :=
    (projectFirst BC (F_caiChenClassExtensionRowProgram d)).comp retained
  let base : Program _ _ In B :=
    (projectFirst B (Cache d)).comp baseCache
  let source : Program _ _ In (Source d) :=
    (projectSecond contextEncoding
      (Source d)).comp base
  let markers : Program _ _ In Markers_caiChenClassExtensionRowProgram :=
    (projectFirst Markers_caiChenClassExtensionRowProgram (Rows_caiChenClassExtensionRowProgram d)).comp source
  let preLength : Program _ _ In natBitEncoding :=
    (lengthFramedList (F_caiChenClassExtensionRowProgram d)).comp pre
  let fuel : Program _ _ In Markers_caiChenClassExtensionRowProgram :=
    (dropVariableFramedList unitBitEncoding).comp
      (preLength.fanout markers)
  let loopInput : Program _ _ In
      (prodBitEncoding In Markers_caiChenClassExtensionRowProgram) :=
    (Program.identity In).fanout fuel
  let folded :=
    (classExtensionFoldProgram contextEncoding d
      default operation arity support label
        oracle).comp loopInput
  exact (projectSecond R (Row_caiChenClassExtensionRowProgram d)).comp folded

/-- The class extension row program computes one row. -/
@[simp] theorem classExtensionRowProgram_run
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
    (classExtensionRowProgram contextEncoding d
      default operation arity support label
        oracle).run
          (((((context, (markers, rows)), cache),
            classId), pre)) =
      (stateAfter
        (classExtensionFoldClient contextEncoding d
          default operation arity support label
            oracle).run
        (((((context, (markers, rows)), cache),
          classId), pre))
        (markers.drop pre.length)).2 := by
  simp only [classExtensionRowProgram,
    Program.comp_run, Program.fanout_run,
    Program.identity_run, projectFirst_run,
    projectSecond_run, lengthFramedList_run,
    dropVariableFramedList_run,
    classExtensionFoldProgram_run]

attribute [local irreducible]
  classExtensionRowProgram classExtensionFoldProgram
  classExtensionFoldClient classExtensionStepProgram

/-- The source-paid marker suffix completes an exact prefix into a
supported full row with the specified class label. -/
theorem classExtensionRowProgram_exact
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
    (classId : Fin d) (pre : List (Fin d))
    (hclass : classId ∈ prefixType
      (support context) (label context) pre) :
    ∃ row : List (Fin d),
      (classExtensionRowProgram contextEncoding d
        default operation arity support label
          oracle).run
            (((((context, (markers, rows)), cache),
              classId), pre)) = row ∧
      row.length = arity context ∧
      (∃ tuple : Fin (arity context) → Fin d,
        support context tuple ∧
        label context tuple = classId ∧
        List.ofFn tuple = row) := by
  obtain ⟨witness, _, hwitnessPre, _⟩ :=
    (mem_prefixType_iff
      (support context) (label context)
      pre classId).1 hclass
  have hpreLength : pre.length ≤
      arity context := by
    have h := congrArg List.length hwitnessPre
    simp only [List.length_take,
      List.length_ofFn] at h
    omega
  have hfuel : pre.length +
      (markers.drop pre.length).length =
        arity context := by
    rw [List.length_drop, hlen]
    omega
  obtain ⟨row, hfold, hrowLength,
    htuple⟩ :=
    classExtensionFoldProgram_exact
      contextEncoding d default operation
      hmalTsev arity support label oracle
      context hpreserves hpartition markers
      hlen rows hrows hframe cache hcache
      hclosed hroot classId pre
      (markers.drop pre.length) hfuel hclass
  refine ⟨row, ?_, hrowLength, htuple⟩
  rw [classExtensionRowProgram_run]
  rw [classExtensionFoldProgram_run] at hfold
  exact congrArg Prod.snd hfold

end SymPlGH.Problem.CaiChen
