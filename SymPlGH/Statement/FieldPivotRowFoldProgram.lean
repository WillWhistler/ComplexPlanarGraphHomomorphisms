module

public import SymPlGH.Statement.FieldPivotCancelProgram
public import SymPlGH.Complexity.Structured.ThreadedListFold
public import SymPlGH.Complexity.Structured.ProductRouting

/-!
# Costed fold over rows with stored numeric pivots

The compact feature-basis construction stores each accepted row with
its pivot. The pivot is a numeric coordinate in the physical row
encoding; it need not be the first nonzero coordinate. This module
composes the exact fixed-presentation pivot-cancellation machine with
the standard threaded-list host. The host's prefix-state size
condition remains explicit until the compact-builder/Schur-profile
bridge supplies it.
-/

@[expose] public section

namespace SymPlGH.Statement

open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open SymPlGH.Complexity.TM2ThreadedListFold

variable {d : ℕ} (P : Presentation d)

noncomputable abbrev FieldPivotRowFoldProgram.rowEncoding :=
  listBitEncoding P.bitEncoding
open FieldPivotRowFoldProgram

noncomputable abbrev FieldPivotRowFoldProgram.pivotRowEncoding :=
  prodBitEncoding natBitEncoding (rowEncoding P)

/-- One physical reduction step reads a target row and a stored
numeric-pivot/source-row pair. Its pivot is supplied by that pair. -/
noncomputable def Presentation.fieldStoredPivotCancelProgram :
    Program (List P.K × (ℕ × List P.K)) (List P.K)
      (prodBitEncoding (rowEncoding P) (pivotRowEncoding P))
      (rowEncoding P) := by
  let L := rowEncoding P
  let N := natBitEncoding
  let PivotRow := prodBitEncoding N L
  let Input := prodBitEncoding L PivotRow
  let target : Program _ _ Input L :=
    projectFirst L PivotRow
  let stored : Program _ _ Input PivotRow :=
    projectSecond L PivotRow
  let pivot : Program _ _ Input N :=
    (projectFirst N L).comp stored
  let source : Program _ _ Input L :=
    (projectSecond N L).comp stored
  exact P.fieldPivotCancelProgram.comp
    (pivot.fanout (target.fanout source))

/-- The stored pivot cancel program cancels with a stored pivot row. -/
@[simp] theorem Presentation.fieldStoredPivotCancelProgram_run
    (target : List P.K) (pivot : ℕ) (source : List P.K) :
    P.fieldStoredPivotCancelProgram.run
        (target, (pivot, source)) =
      P.fieldPivotCancelProgram.run
        (pivot, (target, source)) := rfl

/-- Exact row-reduction semantics for a physically stored pivot list. -/
noncomputable def Presentation.fieldStoredPivotReduce
    (target : List P.K)
    (storedRows : List (ℕ × List P.K)) : List P.K :=
  storedRows.foldl
    (fun current stored =>
      P.fieldStoredPivotCancelProgram.run (current, stored))
    target

/-- A complete standard-TM2 fold when every physical prefix row has
a polynomial size bound in the *original* framed input. The condition
cannot be inferred from the one-step program alone. -/
noncomputable def Presentation.fieldStoredPivotReduceProgram
    (constant exponent : ℕ)
    (hstate :
      IntermediateStateSizeBound
        (rowEncoding P) (pivotRowEncoding P)
        P.fieldStoredPivotCancelProgram.run
        (monomialMajorant constant exponent)) :
    Program
      (List P.K × List (ℕ × List P.K)) (List P.K)
      (inputEncoding (rowEncoding P) (pivotRowEncoding P))
      (rowEncoding P) :=
  threadedListFold (rowEncoding P) (pivotRowEncoding P)
    P.fieldStoredPivotCancelProgram
    constant exponent hstate

/-- The stored pivot reduce program computes the reduction by stored pivot rows. -/
@[simp] theorem Presentation.fieldStoredPivotReduceProgram_run
    (constant exponent : ℕ)
    (hstate :
      IntermediateStateSizeBound
        (rowEncoding P) (pivotRowEncoding P)
        P.fieldStoredPivotCancelProgram.run
        (monomialMajorant constant exponent))
    (target : List P.K)
    (storedRows : List (ℕ × List P.K)) :
    (P.fieldStoredPivotReduceProgram constant exponent hstate).run
        (target, storedRows) =
      P.fieldStoredPivotReduce target storedRows := rfl

end SymPlGH.Statement
