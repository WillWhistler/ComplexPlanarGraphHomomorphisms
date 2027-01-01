module

public import SymPlGH.Problem.Counting.CountingBooleanPostfixConditionalEquality
public import SymPlGH.Problem.Counting.CountingSymbolicInputWord
public import SymPlGH.Complexity.Structured.Finite

/-!
# Physical postfix streams for fixed and witness-chosen input cells

An initial verifier stack cell is either fixed by the source or
selected by one witness bit. Equality with a fixed machine symbol is
therefore a Boolean constant or a conditional on one numeric witness
wire. The finite source-symbol tests are compiled at construction
time; the chosen witness wire is a physical binary input.
-/

@[expose] public section

namespace SymPlGH.Problem.SymbolicCellPostfixProgram

open SymPlGH.Complexity.Structured
open SymPlGH.Problem.BooleanExpression
open SymPlGH.Problem.SymbolicInputWord

abbrev CountingSymbolicCellPostfixProgram.N := natBitEncoding
open CountingSymbolicCellPostfixProgram
abbrev CountingSymbolicCellPostfixProgram.T := prodBitEncoding N N
abbrev CountingSymbolicCellPostfixProgram.L := listBitEncoding T

/-- Postfix token for a fixed Boolean value. -/
def boolToken (value : Bool) : List (ℕ × ℕ) :=
  if value then [(1, 0)] else [(0, 0)]

private theorem boolToken_postfix
    {inputs : ℕ} (value : Bool) :
    boolToken value =
      (if value then
        (BooleanExpression.trueExpr : BooleanExpression inputs)
       else BooleanExpression.falseExpr).postfixTokens := by
  cases value <;> rfl

/-- Physically print the witness-input token for a binary wire. -/
noncomputable def witnessInput :
    Program ℕ (List (ℕ × ℕ)) N L :=
  (singletonFramedList T).comp
    ((constant N N 2).fanout (Program.identity N))

/-- The witness input program writes the input token of the wire. -/
@[simp] theorem witnessInput_run (wire : ℕ) :
    witnessInput.run wire = [(2, wire)] := rfl

/-- Given a numeric witness wire, physically print the exact
equality-test expression for a fixed pair of symbol outcomes. -/
noncomputable def chooseEqual
    {α : Type*} [DecidableEq α]
    (onFalse onTrue target : α) :
    Program ℕ (List (ℕ × ℕ)) N L :=
  PostfixConditionalEquality.conditional.comp
    ((witnessInput.fanout
      (constant N L
        (boolToken (decide (onTrue = target))))).fanout
      (constant N L
        (boolToken (decide (onFalse = target)))))

/-- Running the equality choice program on a wire gives the postfix tokens of the formula testing
    whether the cell choosing between `onFalse` and `onTrue` at that wire equals `target`. -/
theorem chooseEqual_tokens
    {α : Type*} [DecidableEq α]
    (onFalse onTrue target : α)
    {inputs : ℕ} (wire : Fin inputs) :
    (chooseEqual onFalse onTrue target).run wire.val =
      ((Cell.choose wire onFalse onTrue : Cell α inputs)
        |>.equalFormula target).postfixTokens := by
  change _ =
    (BooleanExpression.cond (.input wire)
      (if decide (onTrue = target) then .trueExpr else .falseExpr)
      (if decide (onFalse = target) then .trueExpr else .falseExpr)).postfixTokens
  simp only [chooseEqual, Program.comp_run,
    Program.fanout_run, witnessInput_run,
    constant_run]
  rw [boolToken_postfix (decide (onTrue = target)),
    boolToken_postfix (decide (onFalse = target))]
  exact (PostfixConditionalEquality.conditional_tokens
    (.input wire)
    (if decide (onTrue = target) then .trueExpr else .falseExpr)
    (if decide (onFalse = target) then .trueExpr else .falseExpr))

/-- A fixed finite source alphabet bit can be turned into its exact
symbol-equality postfix constant by a physical finite-domain table. -/
noncomputable def sourceBitEqual
    {α : Type} [DecidableEq α]
    (symbol : Bool → α) (target : α) :
    Program Bool (List (ℕ × ℕ)) boolBitEncoding L :=
  ofFiniteDomain boolBitEncoding L
    (fun bit => boolToken (decide (symbol bit = target)))

/-- `sourceBitEqual` computes `boolToken`. -/
@[simp] theorem sourceBitEqual_run
    {α : Type} [DecidableEq α]
    (symbol : Bool → α) (target : α) (bit : Bool) :
    (sourceBitEqual symbol target).run bit =
      boolToken (decide (symbol bit = target)) := rfl

/-- The source bit equality program on a bit gives the postfix tokens of the formula testing
    whether the fixed cell of its symbol equals `target`. -/
theorem sourceBitEqual_tokens
    {α : Type} [DecidableEq α]
    (symbol : Bool → α) (target : α)
    {inputs : ℕ} (bit : Bool) :
    (sourceBitEqual symbol target).run bit =
      ((Cell.fixed (symbol bit) : Cell α inputs)
        |>.equalFormula target).postfixTokens := by
  change _ =
    (if decide (symbol bit = target) then .trueExpr
      else .falseExpr : BooleanExpression inputs).postfixTokens
  rw [sourceBitEqual_run,
    boolToken_postfix (decide (symbol bit = target))]

end SymPlGH.Problem.SymbolicCellPostfixProgram
