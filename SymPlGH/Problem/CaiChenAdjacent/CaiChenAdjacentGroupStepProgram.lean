module

public import SymPlGH.Problem.CaiChenAdjacent.CaiChenAdjacentPinnedGroupProgram
public import SymPlGH.Problem.CaiChenAdjacent.CaiChenAdjacentGroupRemovalProgram

/-!
# Complete physical group-removal steps for an adjacent frame swap

Each step composes a source-paid pinned group producer with a
source-paid filter of the supplied remaining domain values. Under
the exact Mal'tsev frame hypotheses, the filter removes one whole
co-prefix class and strictly decreases the remaining-list length
when the selected anchor colour is still present.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Core
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

abbrev F_caiChenAdjacentGroupStepProgram (d : ℕ) := finBitEncoding d
abbrev Row_caiChenAdjacentGroupStepProgram (d : ℕ) := listBitEncoding (F_caiChenAdjacentGroupStepProgram d)
abbrev Rows_caiChenAdjacentGroupStepProgram (d : ℕ) := listBitEncoding (Row_caiChenAdjacentGroupStepProgram d)
abbrev Markers_caiChenAdjacentGroupStepProgram := listBitEncoding unitBitEncoding
abbrev CaiChenAdjacentGroupStepProgram.Source (d : ℕ) :=
  prodBitEncoding Markers_caiChenAdjacentGroupStepProgram (Rows_caiChenAdjacentGroupStepProgram d)
open CaiChenAdjacentGroupStepProgram
abbrev CaiChenAdjacentGroupStepProgram.Request (d : ℕ) :=
  prodBitEncoding natBitEncoding (Row_caiChenAdjacentGroupStepProgram d)
abbrev CaiChenAdjacentGroupStepProgram.GroupInput (d : ℕ) :=
  prodBitEncoding (Source d) (Request d)
abbrev Input_caiChenAdjacentGroupStepProgram (d : ℕ) :=
  prodBitEncoding (GroupInput d) (Row_caiChenAdjacentGroupStepProgram d)

/-- Construct and remove one new first-level co-prefix group. -/
noncomputable def adjacentUnaryGroupStepProgram
    (d : ℕ) (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d) :
    Program
      (((List Unit × List (List (Fin d))) ×
        (ℕ × List (Fin d))) × List (Fin d))
      (List (Fin d))
      (Input_caiChenAdjacentGroupStepProgram d) (Row_caiChenAdjacentGroupStepProgram d) := by
  let In := Input_caiChenAdjacentGroupStepProgram d
  let groupInput : Program _
      ((List Unit × List (List (Fin d))) ×
        (ℕ × List (Fin d)))
      In (GroupInput d) :=
    projectFirst (GroupInput d) (Row_caiChenAdjacentGroupStepProgram d)
  let remaining : Program _ (List (Fin d))
      In (Row_caiChenAdjacentGroupStepProgram d) :=
    projectSecond (GroupInput d) (Row_caiChenAdjacentGroupStepProgram d)
  let group : Program _ (List (Fin d))
      In (Row_caiChenAdjacentGroupStepProgram d) :=
    (adjacentUnaryGroupProgram d default
      operation).comp groupInput
  exact (adjacentGroupRemoveProgram d).comp
    (remaining.fanout group)

/-- The unary group step program computes one unary group step. -/
@[simp] theorem adjacentUnaryGroupStepProgram_run
    (d : ℕ) (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (markers : List Unit)
    (rows : List (List (Fin d)))
    (left : ℕ) (anchor remaining : List (Fin d)) :
    (adjacentUnaryGroupStepProgram d default
      operation).run
        (((markers, rows), (left, anchor)),
          remaining) =
      (adjacentGroupRemoveProgram d).run
        (remaining,
          (adjacentUnaryGroupProgram d default
            operation).run
              ((markers, rows), (left, anchor))) := by
  rfl

/-- Construct and remove one new second-level co-prefix group. -/
noncomputable def adjacentBinaryGroupStepProgram
    (d : ℕ) (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d) :
    Program
      (((List Unit × List (List (Fin d))) ×
        (ℕ × List (Fin d))) × List (Fin d))
      (List (Fin d))
      (Input_caiChenAdjacentGroupStepProgram d) (Row_caiChenAdjacentGroupStepProgram d) := by
  let In := Input_caiChenAdjacentGroupStepProgram d
  let groupInput : Program _
      ((List Unit × List (List (Fin d))) ×
        (ℕ × List (Fin d)))
      In (GroupInput d) :=
    projectFirst (GroupInput d) (Row_caiChenAdjacentGroupStepProgram d)
  let remaining : Program _ (List (Fin d))
      In (Row_caiChenAdjacentGroupStepProgram d) :=
    projectSecond (GroupInput d) (Row_caiChenAdjacentGroupStepProgram d)
  let group : Program _ (List (Fin d))
      In (Row_caiChenAdjacentGroupStepProgram d) :=
    (adjacentBinaryGroupProgram d default
      operation).comp groupInput
  exact (adjacentGroupRemoveProgram d).comp
    (remaining.fanout group)

/-- The binary group step program computes one binary group step. -/
@[simp] theorem adjacentBinaryGroupStepProgram_run
    (d : ℕ) (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (markers : List Unit)
    (rows : List (List (Fin d)))
    (left : ℕ) (anchor remaining : List (Fin d)) :
    (adjacentBinaryGroupStepProgram d default
      operation).run
        (((markers, rows), (left, anchor)),
          remaining) =
      (adjacentGroupRemoveProgram d).run
        (remaining,
          (adjacentBinaryGroupProgram d default
            operation).run
              ((markers, rows), (left, anchor))) := by
  rfl

/-- Selecting an unhandled old right colour removes at least that
colour from the first affected level. -/
theorem adjacentUnaryGroupStepProgram_strict
    {d n : ℕ} (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (hmalTsev : IsMalTsev operation)
    (relation : (Fin n → Fin d) → Prop)
    (hpreserves : PreservesRelation operation relation)
    (markers : List Unit) (hlen : markers.length = n)
    (rows : List (List (Fin d)))
    (hrows : ∀ row ∈ rows, row.length = n)
    (hframe : MalTsevFrame relation
      (fun tuple => List.ofFn tuple ∈ rows))
    (left right : Fin n)
    (hnext : right.val = left.val + 1)
    (anchor : Fin n → Fin d)
    (hanchor : relation anchor)
    (remaining : List (Fin d))
    (hroot : anchor right ∈ remaining) :
    ((adjacentUnaryGroupStepProgram d default
      operation).run
        (((markers, rows),
          (left.val, List.ofFn anchor)),
          remaining)).length < remaining.length := by
  have hmoved : SwappedRelation relation left right
      (swapTuple left right anchor) := by
    simpa [SwappedRelation] using hanchor
  have hrefl : CoPrefixAt
      (SwappedRelation relation left right)
        left (anchor right) (anchor right) :=
    coPrefixAt_refl (swapTuple left right anchor)
      hmoved (by simp)
  have hgroup : anchor right ∈
      (adjacentUnaryGroupProgram d default
        operation).run
          ((markers, rows),
            (left.val, List.ofFn anchor)) :=
    (adjacentUnaryGroupProgram_exact
      default operation hmalTsev relation
      hpreserves markers hlen rows hrows hframe
      left right hnext anchor hanchor
      (anchor right)).2 hrefl
  rw [adjacentUnaryGroupStepProgram_run]
  exact adjacentGroupRemoveProgram_strict_of_root
    d remaining _ (anchor right) hroot hgroup

/-- Selecting an unhandled old left colour removes at least that
colour from the second affected level. -/
theorem adjacentBinaryGroupStepProgram_strict
    {d n : ℕ} (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (hmalTsev : IsMalTsev operation)
    (relation : (Fin n → Fin d) → Prop)
    (hpreserves : PreservesRelation operation relation)
    (markers : List Unit) (hlen : markers.length = n)
    (rows : List (List (Fin d)))
    (hrows : ∀ row ∈ rows, row.length = n)
    (hframe : MalTsevFrame relation
      (fun tuple => List.ofFn tuple ∈ rows))
    (left right : Fin n)
    (hnext : right.val = left.val + 1)
    (anchor : Fin n → Fin d)
    (hanchor : relation anchor)
    (remaining : List (Fin d))
    (hroot : anchor left ∈ remaining) :
    ((adjacentBinaryGroupStepProgram d default
      operation).run
        (((markers, rows),
          (left.val, List.ofFn anchor)),
          remaining)).length < remaining.length := by
  have hmoved : SwappedRelation relation left right
      (swapTuple left right anchor) := by
    simpa [SwappedRelation] using hanchor
  have hrefl : CoPrefixAt
      (SwappedRelation relation left right)
        right (anchor left) (anchor left) :=
    coPrefixAt_refl (swapTuple left right anchor)
      hmoved (by simp)
  have hgroup : anchor left ∈
      (adjacentBinaryGroupProgram d default
        operation).run
          ((markers, rows),
            (left.val, List.ofFn anchor)) :=
    (adjacentBinaryGroupProgram_exact
      default operation hmalTsev relation
      hpreserves markers hlen rows hrows hframe
      left right hnext anchor hanchor
      (anchor left)).2 hrefl
  rw [adjacentBinaryGroupStepProgram_run]
  exact adjacentGroupRemoveProgram_strict_of_root
    d remaining _ (anchor left) hroot hgroup

end SymPlGH.Problem.CaiChen
