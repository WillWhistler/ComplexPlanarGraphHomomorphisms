module

public import SymPlGH.Problem.CaiChenClass.CaiChenClassExtensionChildProgram
public import SymPlGH.Complexity.Structured.Conditional
public import SymPlGH.Complexity.Structured.Option
public import SymPlGH.Complexity.Structured.OptionTag

/-!
# One physical class-extension step

An exact supported prefix has a complete extension in the supplied
support frame. The step prints one such row, uses the costed child
selector to find a next colour retaining the chosen class, and
appends that colour. On malformed input it leaves the prefix in
place when either optional selector fails.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Core
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

abbrev F_caiChenClassExtensionStepProgram (d : ℕ) := finBitEncoding d
abbrev Row_caiChenClassExtensionStepProgram (d : ℕ) := listBitEncoding (F_caiChenClassExtensionStepProgram d)
abbrev Rows_caiChenClassExtensionStepProgram (d : ℕ) := listBitEncoding (Row_caiChenClassExtensionStepProgram d)
abbrev CaiChenClassExtensionStepProgram.Cache (d : ℕ) := listBitEncoding (Rows_caiChenClassExtensionStepProgram d)
open CaiChenClassExtensionStepProgram
abbrev Markers_caiChenClassExtensionStepProgram := listBitEncoding unitBitEncoding
abbrev CaiChenClassExtensionStepProgram.Source (d : ℕ) :=
  prodBitEncoding Markers_caiChenClassExtensionStepProgram (Rows_caiChenClassExtensionStepProgram d)
abbrev Base_caiChenClassExtensionStepProgram {Context : Type}
    (contextEncoding : BitEncoding Context)
    (d : ℕ) :=
  prodBitEncoding contextEncoding (Source d)
abbrev CaiChenClassExtensionStepProgram.BaseCache {Context : Type}
    (contextEncoding : BitEncoding Context)
    (d : ℕ) :=
  prodBitEncoding (Base_caiChenClassExtensionStepProgram contextEncoding d)
    (Cache d)
abbrev Retained_caiChenClassExtensionStepProgram {Context : Type}
    (contextEncoding : BitEncoding Context)
    (d : ℕ) :=
  prodBitEncoding (BaseCache contextEncoding d)
    (F_caiChenClassExtensionStepProgram d)
abbrev Input_caiChenClassExtensionStepProgram {Context : Type}
    (contextEncoding : BitEncoding Context)
    (d : ℕ) :=
  prodBitEncoding (Retained_caiChenClassExtensionStepProgram contextEncoding d)
    (Row_caiChenClassExtensionStepProgram d)
abbrev ChildInput {Context : Type}
    (contextEncoding : BitEncoding Context)
    (d : ℕ) :=
  prodBitEncoding
    (prodBitEncoding
      (prodBitEncoding
        (Base_caiChenClassExtensionStepProgram contextEncoding d)
        (prodBitEncoding (Row_caiChenClassExtensionStepProgram d) (Row_caiChenClassExtensionStepProgram d)))
      (Cache d))
    (F_caiChenClassExtensionStepProgram d)

/-- Source-paid one-step extension of a physical prefix. -/
noncomputable def classExtensionStepProgram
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
      (Input_caiChenClassExtensionStepProgram contextEncoding d) (Row_caiChenClassExtensionStepProgram d) := by
  let In := Input_caiChenClassExtensionStepProgram contextEncoding d
  let R := Retained_caiChenClassExtensionStepProgram contextEncoding d
  let BC := BaseCache contextEncoding d
  let B := Base_caiChenClassExtensionStepProgram contextEncoding d
  let Fd := F_caiChenClassExtensionStepProgram d
  let pre : Program _ (List (Fin d))
      In (Row_caiChenClassExtensionStepProgram d) := projectSecond R (Row_caiChenClassExtensionStepProgram d)
  let retained : Program _
      (((Context ×
          (List Unit × List (List (Fin d)))) ×
        List (List (List (Fin d)))) × Fin d)
      In R := projectFirst R (Row_caiChenClassExtensionStepProgram d)
  let baseCache : Program _
      ((Context ×
          (List Unit × List (List (Fin d)))) ×
        List (List (List (Fin d))))
      In BC := (projectFirst BC Fd).comp
        retained
  let classId : Program _ (Fin d) In Fd :=
    (projectSecond BC Fd).comp retained
  let base : Program _
      (Context ×
        (List Unit × List (List (Fin d))))
      In B :=
    (projectFirst B (Cache d)).comp baseCache
  let cache : Program _
      (List (List (List (Fin d))))
      In (Cache d) :=
    (projectSecond B (Cache d)).comp baseCache
  let context : Program _ Context In
      contextEncoding :=
    (projectFirst contextEncoding
      (Source d)).comp base
  let source : Program _
      (List Unit × List (List (Fin d)))
      In (Source d) :=
    (projectSecond contextEncoding
      (Source d)).comp base
  let targetOption : Program _
      (Option (List (Fin d))) In
      (optionBitEncoding (Row_caiChenClassExtensionStepProgram d)) :=
    (prefixExtensionProgram d default operation).comp
      (source.fanout pre)
  let target : Program _ (List (Fin d))
      In (Row_caiChenClassExtensionStepProgram d) :=
    (optionGetD (Row_caiChenClassExtensionStepProgram d) []).comp targetOption
  let childInput : Program _
      (((((Context ×
          (List Unit × List (List (Fin d)))) ×
        (List (Fin d) × List (Fin d))) ×
        List (List (List (Fin d)))) × Fin d))
      In (ChildInput contextEncoding d) :=
    (((base.fanout (target.fanout pre)).fanout
      cache).fanout classId)
  let childOption : Program _ (Option (Fin d))
      In (optionBitEncoding Fd) :=
    (classExtensionNextChildProgram
      contextEncoding d default operation
      arity support label oracle).comp childInput
  let child : Program _ (Fin d) In Fd :=
    (optionGetD Fd default).comp childOption
  let appended : Program _ (List (Fin d))
      In (Row_caiChenClassExtensionStepProgram d) :=
    (appendFramedList Fd).comp
      (pre.fanout
        ((singletonFramedList Fd).comp child))
  let success : Program _ Bool In
      boolBitEncoding :=
    (optionIsSome Fd).comp childOption
  exact (selectByBool (Row_caiChenClassExtensionStepProgram d)).comp
    (success.fanout (appended.fanout pre))

/-- The class extension step program extends an exact supported prefix by its class extension. -/
@[simp] theorem classExtensionStepProgram_run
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
    (classId : Fin d) (pre : List (Fin d)) :
    (classExtensionStepProgram contextEncoding d
      default operation arity support label
        oracle).run
          (((((context, (markers, rows)), cache),
            classId), pre)) =
      let target :=
        (prefixExtensionProgram d default
          operation).run ((markers, rows), pre)
      let child :=
        (classExtensionNextChildProgram
          contextEncoding d default operation
          arity support label oracle).run
            (((((context, (markers, rows)),
                (target.getD [], pre)), cache),
                  classId))
      if let some colour := child then
        pre ++ [colour]
      else pre := by
  simp only [classExtensionStepProgram,
    Program.comp_run, Program.fanout_run,
    projectFirst_run, projectSecond_run,
    optionGetD_run, optionIsSome_run,
    singletonFramedList_run,
    appendFramedList_run, selectByBool_run]
  cases (classExtensionNextChildProgram
    contextEncoding d default operation
    arity support label oracle).run
      (((((context, (markers, rows)),
          ((prefixExtensionProgram d default
            operation).run
              ((markers, rows), pre) |>.getD [],
            pre)), cache), classId)) <;> rfl

end SymPlGH.Problem.CaiChen
