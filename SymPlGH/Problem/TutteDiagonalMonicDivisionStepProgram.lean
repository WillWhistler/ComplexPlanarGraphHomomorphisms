module

public import SymPlGH.Problem.TutteDiagonalCurveEncoding
public import SymPlGH.Complexity.Structured.FramedListSplitAt
public import SymPlGH.Complexity.Structured.FramedListSelect
public import SymPlGH.Complexity.Structured.FramedListAppend
public import SymPlGH.Complexity.Structured.RetainedWordRow
public import SymPlGH.Complexity.Structured.IntegerAddition

/-!
# Physical leading-coefficient division step for the geometric base

For a descending coefficient vector, subtracting its leading
coefficient from the next `k` entries is one exact long-division step
by `1+t+⋯+t^k`. The new leading coefficient is the next quotient
digit. This module implements that bounded local operation as a
standard-TM2 structured program; iteration and polynomial correctness
are separate.
-/

@[expose] public section

namespace SymPlGH.Problem

open SymPlGH.Complexity.Structured

abbrev TutteDiagonalMonicDivisionStepProgram.N := natBitEncoding
open TutteDiagonalMonicDivisionStepProgram
abbrev TutteDiagonalMonicDivisionStepProgram.I := intBitEncoding
abbrev TutteDiagonalMonicDivisionStepProgram.IL := listBitEncoding I
abbrev TutteDiagonalMonicDivisionStepProgram.Input := prodBitEncoding N IL
abbrev TutteDiagonalMonicDivisionStepProgram.Output := prodBitEncoding I IL

/-- Total numeric local operation, including short and malformed rows. -/
def diagonalMonicStep (k : ℕ) (descending : List ℤ) : ℤ × List ℤ :=
  let lead := descending[0]?.getD 0
  let tail := descending.drop 1
  (lead, (tail.take k).map (· - lead) ++ tail.drop k)

/-- Costed physical one-step long division by the all-ones monic base. -/
noncomputable def diagonalMonicStepProgram :
    Program (ℕ × List ℤ) (ℤ × List ℤ) Input Output := by
  let count : Program _ ℕ Input N := projectFirst N IL
  let vector : Program _ (List ℤ) Input IL := projectSecond N IL
  let lead : Program _ ℤ Input I :=
    (selectFramedListGetD I 0).comp
      ((constant Input N 0).fanout vector)
  let tail : Program _ (List ℤ) Input IL :=
    (dropVariableFramedList I).comp
      ((constant Input N 1).fanout vector)
  let parts : Program _ (List ℤ × List ℤ) Input
      (prodBitEncoding IL IL) :=
    (splitAtFramedList I).comp (count.fanout tail)
  let firstPart : Program _ (List ℤ) Input IL :=
    (projectFirst IL IL).comp parts
  let suffix : Program _ (List ℤ) Input IL :=
    (projectSecond IL IL).comp parts
  let subtractLead : Program (ℤ × ℤ) ℤ
      (prodBitEncoding I I) I :=
    integerSubtraction.comp (swapProduct I I)
  let changed : Program _ (List ℤ) Input IL :=
    (retainedWordRow subtractLead).comp
      (lead.fanout firstPart)
  let newTail : Program _ (List ℤ) Input IL :=
    (appendFramedList I).comp
      (changed.fanout suffix)
  exact lead.fanout newTail

/-- Running `diagonalMonicStepProgram` on `(k, descending)` returns `diagonalMonicStep k
    descending`. -/
@[simp] theorem diagonalMonicStepProgram_run
    (k : ℕ) (descending : List ℤ) :
    diagonalMonicStepProgram.run (k, descending) =
      diagonalMonicStep k descending := by
  simp [diagonalMonicStepProgram, diagonalMonicStep]

end SymPlGH.Problem
