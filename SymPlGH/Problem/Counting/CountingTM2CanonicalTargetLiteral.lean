module

public import SymPlGH.Problem.Counting.CountingTM2CanonicalTargetCellTest
public import SymPlGH.Problem.Counting.CountingTM2CanonicalCellWireProgram
public import SymPlGH.Problem.Counting.CountingBooleanPostfixDisjunction
public import SymPlGH.Complexity.Structured.Conditional

/-!
# Physical canonical final-target literal for one stack cell

The checked target truth bit selects either an input-wire token or its
negation. Both candidate streams are printed by physical programs.
Under an explicit supported bounded target, the result is exactly the
typed literal used to compare one canonical row coordinate.
-/

@[expose] public section

namespace SymPlGH.Problem.TM2CanonicalTargetLiteral

open scoped Classical
open SymPlGH.Complexity.Structured
open SymPlGH.Problem.TM2FiniteBitCoding
open SymPlGH.Problem.TM2CanonicalBitIndex
open SymPlGH.Problem.TM2CanonicalCellWireProgram
open SymPlGH.Problem.TM2CanonicalTargetCellTest
open SymPlGH.Problem.BooleanExpression

abbrev N_countingTM2CanonicalTargetLiteral := natBitEncoding
abbrev T_countingTM2CanonicalTargetLiteral := prodBitEncoding N_countingTM2CanonicalTargetLiteral N_countingTM2CanonicalTargetLiteral
abbrev L_countingTM2CanonicalTargetLiteral := listBitEncoding T_countingTM2CanonicalTargetLiteral

/-- Canonical literal at one supported target bit. -/
noncomputable def literal
    (tm : Turing.FinTM2) (palette : Palette tm)
    (width : ℕ) (target : BoundedCfg tm width)
    (bit : BitIndex tm width) :
    BooleanExpression (palette.dimension width) :=
  if bits tm width target bit then
    .input (palette.wire width bit)
  else .neg (.input (palette.wire width bit))

/-- Physically select the positive or negative one-hot input stream
for a fixed cell category and variable binary slot. -/
noncomputable def cellProgram
    (tm : Turing.FinTM2) (palette : Palette tm)
    (target : tm.Cfg) (cell : CellKind tm) :
    Program ℕ (List (ℕ × ℕ)) N_countingTM2CanonicalTargetLiteral L_countingTM2CanonicalTargetLiteral := by
  let positive : Program _ _ N_countingTM2CanonicalTargetLiteral L_countingTM2CanonicalTargetLiteral :=
    TM2CanonicalCellWireProgram.inputToken tm palette cell
  let negative : Program _ _ N_countingTM2CanonicalTargetLiteral L_countingTM2CanonicalTargetLiteral :=
    BooleanExpression.PostfixDisjunction.appendNeg.comp positive
  let truth : Program _ _ N_countingTM2CanonicalTargetLiteral boolBitEncoding :=
    TM2CanonicalTargetCellTest.truthProgram tm target cell
  exact (selectByBool L_countingTM2CanonicalTargetLiteral).comp
    (truth.fanout (positive.fanout negative))

/-- The cell program writes the final-target literal for one stack cell. -/
@[simp] theorem cellProgram_run
    (tm : Turing.FinTM2) (palette : Palette tm)
    (target : tm.Cfg) (cell : CellKind tm)
    (slot : ℕ) :
    (cellProgram tm palette target cell).run slot =
      if rawBit tm target cell slot then
        [(2, (TM2CanonicalCellWireProgram.wire
          tm palette cell).run slot)]
      else
        [(2, (TM2CanonicalCellWireProgram.wire
          tm palette cell).run slot), (3, 0)] := by
  simp [cellProgram,
    BooleanExpression.PostfixDisjunction.appendNeg_run]
  cases h : rawBit tm target cell slot <;> rfl

/-- Exact typed target-literal stream at every valid slot under the
same support-and-width hypothesis as the semantic target code. -/
theorem cellProgram_literal
    (tm : Turing.FinTM2) (palette : Palette tm)
    (width : ℕ) (target : tm.Cfg)
    (hbounded :
      SymPlGH.Problem.TM2FiniteAlphabet.CfgSupported tm
        (SymPlGH.Problem.TM2FiniteAlphabet.machineReachableSymbols tm)
        target ∧
      ∀ k : tm.K, (target.stk k).length ≤ width)
    (cell : CellKind tm) (slot : Fin width) :
    (cellProgram tm palette target cell).run slot.val =
      (literal tm palette width ⟨target, hbounded⟩
        (.inr (.inr
          ⟨cell.1, slot, cell.2⟩))).postfixTokens := by
  rw [cellProgram_run,
    rawBit_eq_bits tm target width hbounded cell slot,
    wire_eq_palette_wire]
  by_cases h : bits tm width
      (⟨target, hbounded⟩ : BoundedCfg tm width)
      (.inr (.inr ⟨cell.1, slot, cell.2⟩)) = true <;>
    simp [literal, h,
      BooleanExpression.postfixTokens]

end SymPlGH.Problem.TM2CanonicalTargetLiteral
