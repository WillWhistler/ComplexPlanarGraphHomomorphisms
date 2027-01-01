module

public import SymPlGH.Problem.CaiChenAdjacent.CaiChenAdjacentAnchorProgram
public import SymPlGH.Problem.CaiChenAdjacent.CaiChenAdjacentWitnessRowsProgram
public import SymPlGH.Complexity.Structured.FramedListAppend
public import SymPlGH.Complexity.Structured.FramedListSelect
public import SymPlGH.Complexity.Structured.Conditional
public import SymPlGH.Complexity.Structured.Option
public import SymPlGH.Complexity.Structured.OptionTag

/-!
# Bounded physical driver for adjacent-swap co-prefix groups

One step selects the first unhandled coordinate value, scans the
actual source frame for a matching anchor, removes the printed
co-prefix group, and appends its swapped full witness rows. The
machine is total on malformed input: an empty remaining list or an
absent anchor leaves the state fixed. A fixed `d`-fold composition
is a standard-TM2 program because `d` is a fixed palette parameter.

The semantic descent and final frame invariant are proved in
separate modules. This file proves the exact physical step and its
bounded composition.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

abbrev F_caiChenAdjacentGroupDriverProgram (d : ℕ) := finBitEncoding d
abbrev Row_caiChenAdjacentGroupDriverProgram (d : ℕ) := listBitEncoding (F_caiChenAdjacentGroupDriverProgram d)
abbrev Rows_caiChenAdjacentGroupDriverProgram (d : ℕ) := listBitEncoding (Row_caiChenAdjacentGroupDriverProgram d)
abbrev Markers_caiChenAdjacentGroupDriverProgram := listBitEncoding unitBitEncoding
abbrev CaiChenAdjacentGroupDriverProgram.Source (d : ℕ) :=
  prodBitEncoding Markers_caiChenAdjacentGroupDriverProgram (Rows_caiChenAdjacentGroupDriverProgram d)
open CaiChenAdjacentGroupDriverProgram
abbrev Context_caiChenAdjacentGroupDriverProgram (d : ℕ) :=
  prodBitEncoding (Source d) natBitEncoding
abbrev State_caiChenAdjacentGroupDriverProgram (d : ℕ) :=
  prodBitEncoding (Row_caiChenAdjacentGroupDriverProgram d) (Rows_caiChenAdjacentGroupDriverProgram d)
abbrev Input_caiChenAdjacentGroupDriverProgram (d : ℕ) :=
  prodBitEncoding (Context_caiChenAdjacentGroupDriverProgram d) (State_caiChenAdjacentGroupDriverProgram d)
abbrev CaiChenAdjacentGroupDriverProgram.GroupInput (d : ℕ) :=
  prodBitEncoding (Source d)
    (prodBitEncoding natBitEncoding (Row_caiChenAdjacentGroupDriverProgram d))

/-- The new first level uses old coordinate `left+1`; the new
second level uses old coordinate `left`. -/
def adjacentOldCoordinate (binary : Bool)
    (left : ℕ) : ℕ :=
  if binary then left else left + 1

private theorem adjacentFindCell_isSome_iff
    {d : ℕ} (rows : List (List (Fin d)))
    (index : ℕ) (value : Fin d) :
    (rows.find? (fun row =>
      decide (row[index]? = some value))).isSome =
        true ↔
      ∃ row ∈ rows, row[index]? = some value := by
  simpa only [decide_eq_true_eq] using
    (List.find?_isSome
    (xs := rows)
    (p := fun row => decide
      (row[index]? = some value)))

private theorem find?_eq_filter_head?
    {α : Type*} (predicate : α → Bool)
    (entries : List α) :
    entries.find? predicate =
      (entries.filter predicate).head? := by
  induction entries with
  | nil => rfl
  | cons entry rest ih =>
      rw [List.find?_cons, List.filter_cons]
      cases h : predicate entry with
      | false => exact ih
      | true => rfl

/-- A total one-step physical controller. The Boolean mode is fixed
when the program is built, not encoded as a growing input. -/
noncomputable def adjacentGroupDriverStepProgram
    (d : ℕ) (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (binary : Bool) :
    Program
      (((List Unit × List (List (Fin d))) × ℕ) ×
        (List (Fin d) × List (List (Fin d))))
      (((List Unit × List (List (Fin d))) × ℕ) ×
        (List (Fin d) × List (List (Fin d))))
      (Input_caiChenAdjacentGroupDriverProgram d) (Input_caiChenAdjacentGroupDriverProgram d) := by
  let In := Input_caiChenAdjacentGroupDriverProgram d
  let C := Context_caiChenAdjacentGroupDriverProgram d
  let S := State_caiChenAdjacentGroupDriverProgram d
  let R := Row_caiChenAdjacentGroupDriverProgram d
  let Rs := Rows_caiChenAdjacentGroupDriverProgram d
  let F_caiChenAdjacentGroupDriverProgram := F_caiChenAdjacentGroupDriverProgram d
  let context : Program _
      ((List Unit × List (List (Fin d))) × ℕ)
      In C := projectFirst C S
  let source : Program _
      (List Unit × List (List (Fin d)))
      In (Source d) :=
    (projectFirst (Source d)
      natBitEncoding).comp context
  let left : Program _ ℕ In natBitEncoding :=
    (projectSecond (Source d)
      natBitEncoding).comp context
  let oldIndex : Program _ ℕ In natBitEncoding :=
    if binary then left else successor.comp left
  let sourceRows : Program _
      (List (List (Fin d))) In Rs :=
    (projectSecond Markers_caiChenAdjacentGroupDriverProgram Rs).comp source
  let state : Program _
      (List (Fin d) × List (List (Fin d)))
      In S := projectSecond C S
  let remaining : Program _ (List (Fin d))
      In R := (projectFirst R Rs).comp state
  let accumulated : Program _
      (List (List (Fin d))) In Rs :=
    (projectSecond R Rs).comp state
  let zero : Program _ ℕ In natBitEncoding :=
    constant In natBitEncoding 0
  let rootOption : Program _ (Option (Fin d))
      In (optionBitEncoding F_caiChenAdjacentGroupDriverProgram) :=
    (selectOptionalFramedList F_caiChenAdjacentGroupDriverProgram).comp
      (zero.fanout remaining)
  let root : Program _ (Fin d) In F_caiChenAdjacentGroupDriverProgram :=
    (optionGetD F_caiChenAdjacentGroupDriverProgram default).comp rootOption
  let hasRoot : Program _ Bool In
      boolBitEncoding :=
    (optionIsSome F_caiChenAdjacentGroupDriverProgram).comp rootOption
  let anchorOption : Program _
      (Option (List (Fin d))) In
      (optionBitEncoding R) :=
    (adjacentAnchorAtValueProgram d).comp
      ((oldIndex.fanout root).fanout
        sourceRows)
  let anchor : Program _ (List (Fin d))
      In R :=
    (optionGetD R []).comp anchorOption
  let hasAnchor : Program _ Bool In
      boolBitEncoding :=
    (optionIsSome R).comp anchorOption
  let active : Program _ Bool In
      boolBitEncoding :=
    (ofFiniteDomain
      (prodBitEncoding boolBitEncoding
        boolBitEncoding) boolBitEncoding
          (fun pair => pair.1 && pair.2)).comp
      (hasRoot.fanout hasAnchor)
  let groupInput : Program _
      ((List Unit × List (List (Fin d))) ×
        (ℕ × List (Fin d)))
      In (GroupInput d) :=
    source.fanout (left.fanout anchor)
  let group : Program _ (List (Fin d))
      In R :=
    (if binary then
        adjacentBinaryGroupProgram d default
          operation
      else
        adjacentUnaryGroupProgram d default
          operation).comp groupInput
  let witnesses : Program _
      (List (List (Fin d))) In Rs :=
    (if binary then
        adjacentBinaryWitnessRowsProgram d default
          operation
      else
        adjacentUnaryWitnessRowsProgram d default
          operation).comp groupInput
  let residual : Program _ (List (Fin d))
      In R :=
    (adjacentGroupRemoveProgram d).comp
      (remaining.fanout group)
  let extended : Program _
      (List (List (Fin d))) In Rs :=
    (appendFramedList R).comp
      (accumulated.fanout witnesses)
  let next : Program _
      (List (Fin d) × List (List (Fin d)))
      In S := residual.fanout extended
  let chosen : Program _
      (List (Fin d) × List (List (Fin d)))
      In S :=
    (selectByBool S).comp
      (active.fanout (next.fanout state))
  exact context.fanout chosen

/-- Exact operational description of one source-paid step. -/
theorem adjacentGroupDriverStepProgram_run
    (d : ℕ) (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (binary : Bool)
    (source : List Unit × List (List (Fin d)))
    (left : ℕ)
    (remaining : List (Fin d))
    (accumulated : List (List (Fin d))) :
    (adjacentGroupDriverStepProgram d default
      operation binary).run
        ((source, left),
          (remaining, accumulated)) =
      let root? := remaining.head?
      let anchor? := root?.bind fun root =>
        (adjacentAnchorAtValueProgram d).run
          ((adjacentOldCoordinate binary left,
            root), source.2)
      match anchor? with
      | none => ((source, left),
          (remaining, accumulated))
      | some anchor =>
          let groupInput :=
            (source, (left, anchor))
          let group :=
            (if binary then
                adjacentBinaryGroupProgram d default
                  operation
              else
                adjacentUnaryGroupProgram d default
                  operation).run groupInput
          let witnesses :=
            (if binary then
                adjacentBinaryWitnessRowsProgram d
                  default operation
              else
                adjacentUnaryWitnessRowsProgram d
                  default operation).run groupInput
          ((source, left),
            ((adjacentGroupRemoveProgram d).run
                (remaining, group),
              accumulated ++ witnesses)) := by
  cases binary with
  | false =>
      cases remaining with
      | nil =>
          simp [adjacentGroupDriverStepProgram,
            adjacentOldCoordinate]
      | cons root rest =>
          simp [adjacentGroupDriverStepProgram,
            adjacentOldCoordinate]
          simp only [← adjacentFindCell_isSome_iff]
          cases hselected : source.2.find?
              (fun row => decide
                (row[left + 1]? = some root)) <;>
            simp
  | true =>
      cases remaining with
      | nil =>
          simp [adjacentGroupDriverStepProgram,
            adjacentOldCoordinate]
      | cons root rest =>
          simp [adjacentGroupDriverStepProgram,
            adjacentOldCoordinate]
          simp only [← adjacentFindCell_isSome_iff]
          cases hselected : source.2.find?
              (fun row => decide
                (row[left]? = some root)) <;>
            simp

/-- The empty remaining list is a fixed point, so later bounded
rounds cannot add spurious witnesses. -/
theorem adjacentGroupDriverStepProgram_run_empty
    (d : ℕ) (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (binary : Bool)
    (source : List Unit × List (List (Fin d)))
    (left : ℕ)
    (accumulated : List (List (Fin d))) :
    (adjacentGroupDriverStepProgram d default
      operation binary).run
        ((source, left), ([], accumulated)) =
      ((source, left), ([], accumulated)) := by
  simp [adjacentGroupDriverStepProgram_run]

/-- With a physically selected anchor, one step removes the
corresponding group and appends exactly the printed full witnesses. -/
theorem adjacentGroupDriverStepProgram_run_selected
    (d : ℕ) (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (binary : Bool)
    (source : List Unit × List (List (Fin d)))
    (left : ℕ)
    (root : Fin d) (rest : List (Fin d))
    (accumulated : List (List (Fin d)))
    (anchor : List (Fin d))
    (hanchor :
      (adjacentAnchorAtValueProgram d).run
        ((adjacentOldCoordinate binary left,
          root), source.2) = some anchor) :
    (adjacentGroupDriverStepProgram d default
      operation binary).run
        ((source, left),
          (root :: rest, accumulated)) =
      let groupInput := (source, (left, anchor))
      let group :=
        (if binary then
            adjacentBinaryGroupProgram d default
              operation
          else
            adjacentUnaryGroupProgram d default
              operation).run groupInput
      let witnesses :=
        (if binary then
            adjacentBinaryWitnessRowsProgram d default
              operation
          else
            adjacentUnaryWitnessRowsProgram d default
              operation).run groupInput
      ((source, left),
        ((adjacentGroupRemoveProgram d).run
            (root :: rest, group),
          accumulated ++ witnesses)) := by
  rw [adjacentAnchorAtValueProgram_run] at hanchor
  have hfind : source.2.find?
      (fun row => decide
        (row[adjacentOldCoordinate binary left]? =
          some root)) = some anchor := by
    rw [find?_eq_filter_head?]
    exact hanchor
  rw [adjacentGroupDriverStepProgram_run]
  simp [hfind]

/-- Fixed-depth composition of the physical controller. The number
of steps is fixed when the palette program is constructed. -/
noncomputable def adjacentGroupDriverRoundsProgram
    (d : ℕ) (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (binary : Bool) :
    (fuel : ℕ) →
      Program
        (((List Unit × List (List (Fin d))) × ℕ) ×
          (List (Fin d) × List (List (Fin d))))
        (((List Unit × List (List (Fin d))) × ℕ) ×
          (List (Fin d) × List (List (Fin d))))
        (Input_caiChenAdjacentGroupDriverProgram d) (Input_caiChenAdjacentGroupDriverProgram d)
  | 0 => Program.identity (Input_caiChenAdjacentGroupDriverProgram d)
  | fuel + 1 =>
      (adjacentGroupDriverRoundsProgram d default
        operation binary fuel).comp
          (adjacentGroupDriverStepProgram d default
            operation binary)

/-- Zero driver rounds leave the input unchanged. -/
@[simp] theorem adjacentGroupDriverRoundsProgram_run_zero
    (d : ℕ) (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (binary : Bool)
    (input :
      ((List Unit × List (List (Fin d))) × ℕ) ×
        (List (Fin d) × List (List (Fin d)))) :
    (adjacentGroupDriverRoundsProgram d default
      operation binary 0).run input = input := rfl

/-- With positive fuel, the group driver performs one round and continues with one less fuel. -/
@[simp] theorem adjacentGroupDriverRoundsProgram_run_succ
    (d : ℕ) (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (binary : Bool) (fuel : ℕ)
    (input :
      ((List Unit × List (List (Fin d))) × ℕ) ×
        (List (Fin d) × List (List (Fin d)))) :
    (adjacentGroupDriverRoundsProgram d default
      operation binary (fuel + 1)).run input =
      (adjacentGroupDriverRoundsProgram d default
        operation binary fuel).run
          ((adjacentGroupDriverStepProgram d default
            operation binary).run input) := rfl

/-- The at-most-`d` candidate-group loop is a concrete costed
standard-TM2 program. Its semantic empty-remainder theorem requires
the strict-descent invariant. -/
noncomputable def adjacentGroupDriverBoundedProgram
    (d : ℕ) (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (binary : Bool) :=
  adjacentGroupDriverRoundsProgram d default
    operation binary d

/-- Construct the observed-only initial list and swapped copies of
the source frame, then run exactly `d` physical group steps. Every
loop here is paid for by a source frame, coordinate list, or fixed
domain-size composition. -/
noncomputable def adjacentGroupDriverObservedProgram
    (d : ℕ) (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (binary : Bool) :
    Program
      ((List Unit × List (List (Fin d))) × ℕ)
      (((List Unit × List (List (Fin d))) × ℕ) ×
        (List (Fin d) × List (List (Fin d))))
      (Context_caiChenAdjacentGroupDriverProgram d) (Input_caiChenAdjacentGroupDriverProgram d) := by
  let C := Context_caiChenAdjacentGroupDriverProgram d
  let Rs := Rows_caiChenAdjacentGroupDriverProgram d
  let source : Program _
      (List Unit × List (List (Fin d)))
      C (Source d) :=
    projectFirst (Source d) natBitEncoding
  let left : Program _ ℕ C natBitEncoding :=
    projectSecond (Source d) natBitEncoding
  let right : Program _ ℕ C natBitEncoding :=
    successor.comp left
  let oldIndex : Program _ ℕ C
      natBitEncoding :=
    if binary then left else right
  let sourceRows : Program _
      (List (List (Fin d))) C Rs :=
    (projectSecond Markers_caiChenAdjacentGroupDriverProgram Rs).comp source
  let remaining : Program _ (List (Fin d))
      C (Row_caiChenAdjacentGroupDriverProgram d) :=
    (frameNextValuesProgram d).comp
      (oldIndex.fanout sourceRows)
  let initialRows : Program _
      (List (List (Fin d))) C Rs :=
    (adjacentSwapRowsProgram d default).comp
      (sourceRows.fanout (left.fanout right))
  let initial : Program _
      (((List Unit × List (List (Fin d))) × ℕ) ×
        (List (Fin d) × List (List (Fin d))))
      C (Input_caiChenAdjacentGroupDriverProgram d) :=
    (Program.identity C).fanout
      (remaining.fanout initialRows)
  exact (adjacentGroupDriverBoundedProgram d
    default operation binary).comp initial

/-- The observed group driver for the adjacent swap at `left` runs the bounded driver started from
    the next values of the frame at the old coordinate and the frame rows with coordinates `left`
    and `left + 1` swapped. -/
@[simp] theorem adjacentGroupDriverObservedProgram_run
    (d : ℕ) (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (binary : Bool)
    (source : List Unit × List (List (Fin d)))
    (left : ℕ) :
    (adjacentGroupDriverObservedProgram d default
      operation binary).run (source, left) =
      (adjacentGroupDriverBoundedProgram d default
        operation binary).run
          ((source, left),
            ((frameNextValuesProgram d).run
                (adjacentOldCoordinate binary left,
                  source.2),
              (adjacentSwapRowsProgram d default).run
                (source.2, (left, left + 1)))) := by
  cases binary <;>
    simp [adjacentGroupDriverObservedProgram,
      adjacentOldCoordinate]

end SymPlGH.Problem.CaiChen
