module

public import SymPlGH.Statement.FieldArithmeticProgram
public import SymPlGH.Complexity.Structured.FramedListZipDefault
public import SymPlGH.Complexity.Structured.FramedListMap
public import SymPlGH.Complexity.Structured.RetainedWordRow

/-!
# One variable-length exact field-vector row update

For a fixed exact presentation, the program maps a scalar `c`, a
target vector `v`, and a source row `r` to `v - c • r`. The target
list supplies the physical positions. A missing source entry is zero,
making the program total on arbitrary framed inputs; equal-length
vectors have the usual coordinatewise row-operation semantics.

The program composes fixed-presentation field multiplication and
subtraction with the certified framed-list zip and retained-word map.
Its `Program` record contains a standard TM2 polynomial-time witness
and a polynomial bound in the complete encoded input word.
-/

@[expose] public section

namespace SymPlGH.Statement

open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

variable {d : ℕ} (P : Presentation d)

/-- One exact coordinate update, with the scalar supplied as an
encoded retained word. -/
noncomputable def Presentation.fieldRowUpdateEntryProgram :
    Program (P.K × (P.K × P.K)) P.K
      (prodBitEncoding P.bitEncoding
        (prodBitEncoding P.bitEncoding P.bitEncoding))
      P.bitEncoding := by
  let E := P.bitEncoding
  let Pair := prodBitEncoding E E
  let Input := prodBitEncoding E Pair
  let scalar : Program (P.K × (P.K × P.K)) P.K Input E :=
    projectFirst E Pair
  let entry : Program (P.K × (P.K × P.K)) (P.K × P.K) Input Pair :=
    projectSecond E Pair
  let target : Program (P.K × (P.K × P.K)) P.K Input E :=
    (projectFirst E E).comp entry
  let source : Program (P.K × (P.K × P.K)) P.K Input E :=
    (projectSecond E E).comp entry
  let scaled := P.multiplicationProgram.comp
    (scalar.fanout source)
  exact (P.subtractionProgram.comp
    (target.fanout scaled)).transport
      (fun input => input.2.1 - input.1 * input.2.2)
      (by intro input; rfl)

/-- Running `P.fieldRowUpdateEntryProgram` on `(scalar, (target, source))` returns `target - scalar
    * source`. -/
@[simp] theorem Presentation.fieldRowUpdateEntryProgram_run
    (scalar target source : P.K) :
    P.fieldRowUpdateEntryProgram.run
        (scalar, (target, source)) =
      target - scalar * source := rfl

/-- A complete variable-length row update. Its result has exactly
the target vector's length, even on a malformed shorter source row. -/
noncomputable def Presentation.fieldVectorRowUpdateProgram :
    Program (P.K × (List P.K × List P.K)) (List P.K)
      (prodBitEncoding P.bitEncoding
        (prodBitEncoding (listBitEncoding P.bitEncoding)
          (listBitEncoding P.bitEncoding)))
      (listBitEncoding P.bitEncoding) := by
  let E := P.bitEncoding
  let L := listBitEncoding E
  let Rows := prodBitEncoding L L
  let Pair := prodBitEncoding E E
  let Input := prodBitEncoding E Rows
  let scalar : Program (P.K × (List P.K × List P.K)) P.K Input E :=
    projectFirst E Rows
  let rows : Program (P.K × (List P.K × List P.K))
      (List P.K × List P.K) Input Rows :=
    projectSecond E Rows
  let paired :=
    (zipFramedListsWithDefault E E 0).comp rows
  exact ((retainedWordRow P.fieldRowUpdateEntryProgram).comp
    (scalar.fanout paired)).transport
      (fun input => input.2.1.mapIdx fun index value =>
        value - input.1 * input.2.2[index]?.getD 0)
      (by
        intro input
        rcases input with ⟨c, v, r⟩
        simp [paired, scalar, rows,
          List.mapIdx_eq_ofFn]
        funext index
        exact P.fieldRowUpdateEntryProgram_run
          c v[index.val] (r[index.val]?.getD 0))

/-- Running `P.fieldVectorRowUpdateProgram` on `(scalar, (target, source))` returns `target.mapIdx
    fun index value => value - scalar * source[index]?.getD 0`. -/
@[simp] theorem Presentation.fieldVectorRowUpdateProgram_run
    (scalar : P.K) (target source : List P.K) :
    P.fieldVectorRowUpdateProgram.run
        (scalar, (target, source)) =
      target.mapIdx fun index value =>
        value - scalar * source[index]?.getD 0 := rfl

end SymPlGH.Statement
