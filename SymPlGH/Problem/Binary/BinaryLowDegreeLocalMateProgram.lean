module

public import SymPlGH.Problem.Binary.BinaryLowDegreePhysicalPortWord
public import SymPlGH.Complexity.Structured.FramedListSelect
public import SymPlGH.Complexity.Structured.Conditional

/-!
# Paid local matching on a canonical physical port row

A degree-two vertex joins its two distinct physical ports. A vertex
of any other degree leaves each port open and contributes unary
weights. The row selector is total on malformed lists, while the
two-entry laws give the intended matching on a validated source.
-/

@[expose] public section

namespace SymPlGH.GHStatement

open SymPlGH.Complexity.Structured

abbrev N_binaryLowDegreeLocalMateProgram := SymPlGH.natBitEncoding
abbrev LN_binaryLowDegreeLocalMateProgram := SymPlGH.listBitEncoding N_binaryLowDegreeLocalMateProgram
abbrev Input_binaryLowDegreeLocalMateProgram := SymPlGH.prodBitEncoding N_binaryLowDegreeLocalMateProgram LN_binaryLowDegreeLocalMateProgram

/-- Total numeric local mate. The source validity proof later shows
the selected physical port belongs to this row. -/
def binaryLowDegreeNumericLocalMate (port : ℕ) (row : List ℕ) : ℕ :=
  if row.length = 2 then
    if row[0]?.getD 0 = port then row[1]?.getD 0
    else row[0]?.getD 0
  else port

/-- One standard-TM2 program for the local two-port reversal.
Length and both positions are read from the retained framed row. -/
noncomputable def binaryLowDegreeNumericLocalMateProgram :
    Program (ℕ × List ℕ) ℕ Input_binaryLowDegreeLocalMateProgram N_binaryLowDegreeLocalMateProgram := by
  let port : Program _ _ Input_binaryLowDegreeLocalMateProgram N_binaryLowDegreeLocalMateProgram := projectFirst N_binaryLowDegreeLocalMateProgram LN_binaryLowDegreeLocalMateProgram
  let row : Program _ _ Input_binaryLowDegreeLocalMateProgram LN_binaryLowDegreeLocalMateProgram := projectSecond N_binaryLowDegreeLocalMateProgram LN_binaryLowDegreeLocalMateProgram
  let count : Program _ _ Input_binaryLowDegreeLocalMateProgram N_binaryLowDegreeLocalMateProgram :=
    unaryToBinary.comp ((framedListLengthUnary N_binaryLowDegreeLocalMateProgram).comp row)
  let isTwo : Program _ _ Input_binaryLowDegreeLocalMateProgram SymPlGH.boolBitEncoding :=
    equal.comp (count.fanout (constant Input_binaryLowDegreeLocalMateProgram N_binaryLowDegreeLocalMateProgram 2))
  let first : Program _ _ Input_binaryLowDegreeLocalMateProgram N_binaryLowDegreeLocalMateProgram :=
    (selectFramedListGetD N_binaryLowDegreeLocalMateProgram 0).comp
      ((constant Input_binaryLowDegreeLocalMateProgram N_binaryLowDegreeLocalMateProgram 0).fanout row)
  let second : Program _ _ Input_binaryLowDegreeLocalMateProgram N_binaryLowDegreeLocalMateProgram :=
    (selectFramedListGetD N_binaryLowDegreeLocalMateProgram 0).comp
      ((constant Input_binaryLowDegreeLocalMateProgram N_binaryLowDegreeLocalMateProgram 1).fanout row)
  let isFirst : Program _ _ Input_binaryLowDegreeLocalMateProgram SymPlGH.boolBitEncoding :=
    equal.comp (first.fanout port)
  let partner : Program _ _ Input_binaryLowDegreeLocalMateProgram N_binaryLowDegreeLocalMateProgram :=
    (selectByBool N_binaryLowDegreeLocalMateProgram).comp
      (isFirst.fanout (second.fanout first))
  exact (selectByBool N_binaryLowDegreeLocalMateProgram).comp
    (isTwo.fanout (partner.fanout port))

/-- Running `binaryLowDegreeNumericLocalMateProgram` on `(port, row)` returns
    `binaryLowDegreeNumericLocalMate port row`. -/
@[simp] theorem binaryLowDegreeNumericLocalMateProgram_run
    (port : ℕ) (row : List ℕ) :
    binaryLowDegreeNumericLocalMateProgram.run (port, row) =
      binaryLowDegreeNumericLocalMate port row := by
  simp [binaryLowDegreeNumericLocalMateProgram,
    binaryLowDegreeNumericLocalMate]

end SymPlGH.GHStatement
