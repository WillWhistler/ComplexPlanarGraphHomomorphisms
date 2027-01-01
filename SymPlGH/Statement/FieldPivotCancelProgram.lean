module

public import SymPlGH.Statement.FieldVectorRowUpdateProgram
public import SymPlGH.Statement.FieldInverseProgram
public import SymPlGH.Complexity.Structured.FramedListSelect
public import SymPlGH.Complexity.Structured.ProductRouting

/-!
# One indexed exact pivot cancellation over a fixed presentation

A supplied numeric pivot index selects the target and source field
entries, divides them, and applies the variable-length row update.
The total machine uses zero defaults for out-of-range indices and
short source rows. Its semantic and input-paid bit-cost claims follow
from standard TM2 structured composition. Pivot search and iteration
over an arbitrary row list are separate steps.
-/

@[expose] public section

namespace SymPlGH.Statement

open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

variable {d : ℕ} (P : Presentation d)

/-- Cancel one supplied numeric pivot by exact fixed-field division
and a variable-length row update. -/
noncomputable def Presentation.fieldPivotCancelProgram :
    Program (ℕ × (List P.K × List P.K)) (List P.K)
      (prodBitEncoding natBitEncoding
        (prodBitEncoding (listBitEncoding P.bitEncoding)
          (listBitEncoding P.bitEncoding)))
      (listBitEncoding P.bitEncoding) := by
  let E := P.bitEncoding
  let L := listBitEncoding E
  let Rows := prodBitEncoding L L
  let Input := prodBitEncoding natBitEncoding Rows
  let index : Program (ℕ × (List P.K × List P.K)) ℕ
      Input natBitEncoding :=
    projectFirst natBitEncoding Rows
  let rows : Program (ℕ × (List P.K × List P.K))
      (List P.K × List P.K) Input Rows :=
    projectSecond natBitEncoding Rows
  let target : Program (ℕ × (List P.K × List P.K))
      (List P.K) Input L :=
    (projectFirst L L).comp rows
  let source : Program (ℕ × (List P.K × List P.K))
      (List P.K) Input L :=
    (projectSecond L L).comp rows
  let targetPivot : Program (ℕ × (List P.K × List P.K))
      P.K Input E :=
    (selectFramedListGetD E 0).comp (index.fanout target)
  let sourcePivot : Program (ℕ × (List P.K × List P.K))
      P.K Input E :=
    (selectFramedListGetD E 0).comp (index.fanout source)
  let coefficient := P.divisionProgram.comp
    (targetPivot.fanout sourcePivot)
  exact (P.fieldVectorRowUpdateProgram.comp
    (coefficient.fanout rows)).transport
      (fun input =>
        input.2.1.mapIdx fun i value =>
          value -
            (input.2.1[input.1]?.getD 0 /
              input.2.2[input.1]?.getD 0) *
              input.2.2[i]?.getD 0)
      (by intro input; rfl)

/-- The pivot cancel program subtracts the multiple of the source row that cancels the target's
    pivot entry. -/
@[simp] theorem Presentation.fieldPivotCancelProgram_run
    (pivot : ℕ) (target source : List P.K) :
    P.fieldPivotCancelProgram.run (pivot, (target, source)) =
      target.mapIdx fun i value =>
        value -
          (target[pivot]?.getD 0 /
            source[pivot]?.getD 0) *
            source[i]?.getD 0 := rfl

end SymPlGH.Statement
