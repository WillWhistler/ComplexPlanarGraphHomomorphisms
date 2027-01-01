module

public import SymPlGH.Bridge.PaletteActual.PaletteActualAnyWidthWordCapBound
public import SymPlGH.Complexity.Structured.UnaryMultiplication
public import SymPlGH.Complexity.Structured.UnaryArithmetic
public import SymPlGH.Complexity.Structured.Constant
public import Mathlib.Tactic.Ring

/-!
# Standard-TM2 computation of a general physical prefix cap

The mathematical prefix cap already bounds the encoded size of an
actual gadget from a unary source width, initial item budget, per-step
item budget, and step count. This module computes that polynomial
exactly from those four unary inputs.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH
open SymPlGH.Statement
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

variable {F : Type} [Field F] {d : ℕ}

noncomputable def prefixCapUnarySquareProgram :
    Program ℕ ℕ unaryNatBitEncoding unaryNatBitEncoding :=
  mulUnary.comp
    ((Program.identity unaryNatBitEncoding).fanout
      (Program.identity unaryNatBitEncoding))

private theorem prefixCapUnarySquareProgram_run (value : ℕ) :
    prefixCapUnarySquareProgram.run value = value * value := by
  simp [prefixCapUnarySquareProgram]

noncomputable def prefixCapUnaryPowerNineProgram :
    Program ℕ ℕ unaryNatBitEncoding unaryNatBitEncoding := by
  let square := prefixCapUnarySquareProgram
  let fourth := square.comp square
  let eighth := square.comp fourth
  exact mulUnary.comp
    (eighth.fanout (Program.identity unaryNatBitEncoding))

private theorem prefixCapUnaryPowerNineProgram_run (value : ℕ) :
    prefixCapUnaryPowerNineProgram.run value = value ^ 9 := by
  simp only [prefixCapUnaryPowerNineProgram, Program.comp_run,
    Program.fanout_run, Program.identity_run,
    prefixCapUnarySquareProgram_run, mulUnary_run]
  ring

/-- Compute the exact cap from four unary numeric source
resources, with the palette and signature encoding fixed. -/
noncomputable def actualPaletteWordPrefixCapProgram
    (palette : Palette F d)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature F d arity)) :
    Program (((ℕ × ℕ) × ℕ) × ℕ) ℕ
      (prodBitEncoding
        (prodBitEncoding
          (prodBitEncoding unaryNatBitEncoding unaryNatBitEncoding)
          unaryNatBitEncoding) unaryNatBitEncoding)
      unaryNatBitEncoding := by
  let U := unaryNatBitEncoding
  let UU := prodBitEncoding U U
  let UUU := prodBitEncoding UU U
  let Input := prodBitEncoding UUU U
  let firstThree : Program _ _ Input UUU := projectFirst UUU U
  let widthInitial : Program _ _ Input UU :=
    (projectFirst UU U).comp firstThree
  let width : Program _ _ Input U :=
    (projectFirst U U).comp widthInitial
  let initial : Program _ _ Input U :=
    (projectSecond U U).comp widthInitial
  let generator : Program _ _ Input U :=
    (projectSecond UU U).comp firstThree
  let steps : Program _ _ Input U := projectSecond UUU U
  let one : Program _ _ Input U := constant Input U 1
  let two : Program _ _ Input U := constant Input U 2
  let coefficient : Program _ _ Input U :=
    constant Input U
      (2 * (2001 *
        (((2 * paletteSignatureEncodedBound palette
          signatureEncoding + 5) * 1001 + 1) ^ 3)))
  let product := mulUnary.comp (steps.fanout generator)
  let base := addUnary.comp
    ((addUnary.comp (initial.fanout product)).fanout one)
  let power := prefixCapUnaryPowerNineProgram.comp base
  let main := mulUnary.comp (coefficient.fanout power)
  let widthPlusOne := addUnary.comp (width.fanout one)
  let twiceWidthPlusOne := mulUnary.comp (two.fanout widthPlusOne)
  let tail := addUnary.comp (one.fanout twiceWidthPlusOne)
  exact addUnary.comp (main.fanout tail)

/-- The computed unary cap is exactly the mathematical polynomial,
with no extra semantic input or unproved time assumption. -/
theorem actualPaletteWordPrefixCapProgram_run
    (palette : Palette F d)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature F d arity))
    (width initialBudget generatorBudget wordLength : ℕ) :
    (actualPaletteWordPrefixCapProgram palette
      signatureEncoding).run
        (((width, initialBudget), generatorBudget), wordLength) =
      actualPaletteWordPrefixCap palette signatureEncoding
        width initialBudget generatorBudget wordLength := by
  simp only [actualPaletteWordPrefixCapProgram, Program.comp_run,
    Program.fanout_run, projectFirst_run, projectSecond_run,
    constant_run, addUnary_run, mulUnary_run,
    prefixCapUnaryPowerNineProgram_run]
  unfold actualPaletteWordPrefixCap
  ring

end SymPlGH.Bridge
