module

public import SymPlGH.Problem.CaiChen.CaiChenRuntimeStackPredecessor

/-!
# Return frame for one normalized marginal row

A positive packet supplies a pivot and a normalized field row. The
return frame stores both, together with the row sum used after the
one recursive scalar answer returns. Its semantic sum equation is
proved by the fixed presentation's exact field-list-sum program.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Statement
open SymPlGH.Complexity.Structured

/-- Physical data retained across one pivot-coordinate call. -/
abbrev StackScalarReturnFrame
    {d : ℕ} (P : Presentation d) :=
  (Fin d × List P.K) × P.K

/-- The bit encoding of `StackScalarReturnFrame P`. -/
noncomputable def stackScalarReturnFrameEncoding
    {d : ℕ} (P : Presentation d) :
    BitEncoding (StackScalarReturnFrame P) :=
  prodBitEncoding
    (prodBitEncoding (finBitEncoding d)
      (listBitEncoding P.bitEncoding))
    P.bitEncoding

/-- Store the printed packet and its exact field-coordinate sum. -/
noncomputable def stackScalarReturnFrameProgram
    {d : ℕ} (P : Presentation d) :
    Program (Fin d × List P.K)
      (StackScalarReturnFrame P)
      (prodBitEncoding (finBitEncoding d)
        (listBitEncoding P.bitEncoding))
      (stackScalarReturnFrameEncoding P) := by
  let D := finBitEncoding d
  let V := listBitEncoding P.bitEncoding
  let Pair := prodBitEncoding D V
  let vector : Program _ (List P.K) Pair V :=
    projectSecond D V
  exact (Program.identity Pair).fanout
    (P.fieldListSum.comp vector)

/-- The return frame program records the vector and its sum. -/
@[simp] theorem stackScalarReturnFrameProgram_run
    {d : ℕ} (P : Presentation d)
    (pivot : Fin d) (vector : List P.K) :
    (stackScalarReturnFrameProgram P).run
      (pivot, vector) =
        ((pivot, vector), vector.sum) := by
  rfl

/-- Resume the parent value by multiplying its returned pivot
coordinate by the stored normalized-vector sum. -/
noncomputable def stackScalarReturnFrameResumeProgram
    {d : ℕ} (P : Presentation d) :
    Program (StackScalarReturnFrame P × P.K) P.K
      (prodBitEncoding
        (stackScalarReturnFrameEncoding P)
        P.bitEncoding) P.bitEncoding := by
  let F := stackScalarReturnFrameEncoding P
  let K := P.bitEncoding
  let In := prodBitEncoding F K
  let frame : Program _ _ In F := projectFirst F K
  let answer : Program _ _ In K := projectSecond F K
  let sum : Program _ _ In K :=
    (projectSecond
      (prodBitEncoding (finBitEncoding d)
        (listBitEncoding P.bitEncoding)) K).comp frame
  exact P.multiplicationProgram.comp (answer.fanout sum)

/-- Resuming a scalar return frame with an answer returns the answer times the scalar stored in the
    frame. -/
@[simp] theorem stackScalarReturnFrameResumeProgram_run
    {d : ℕ} (P : Presentation d)
    (frame : StackScalarReturnFrame P)
    (answer : P.K) :
    (stackScalarReturnFrameResumeProgram P).run
      (frame, answer) = answer * frame.2 := by
  rfl

end SymPlGH.Problem.CaiChen
