module

public import SymPlGH.Bridge.PaletteActual.PaletteActualAnyWidthWordCapBound
public import SymPlGH.Complexity.Structured.UnaryMultiplication
public import SymPlGH.Complexity.Structured.Constant
public import SymPlGH.Complexity.Structured.Basic

/-!
# Computing the public prefix cap from unary resources

The width and local two-wire gadget item budget are supplied in unary.
This fixed-palette standard TM2 calculates the prefix cap needed by the
quadratic adjacent-word compiler. Its potentially large coefficient is a
constant of the fixed palette and signature encoding.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH
open SymPlGH.Statement
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

variable {F : Type} [Field F] {d : ℕ}

noncomputable def unaryDoubleProgram :
    Program ℕ ℕ unaryNatBitEncoding unaryNatBitEncoding :=
  addUnary.comp ((Program.identity unaryNatBitEncoding).fanout
    (Program.identity unaryNatBitEncoding))

private theorem unaryDoubleProgram_run (value : ℕ) :
    unaryDoubleProgram.run value = value + value := by
  simp [unaryDoubleProgram]

noncomputable def unarySquareProgram :
    Program ℕ ℕ unaryNatBitEncoding unaryNatBitEncoding :=
  mulUnary.comp ((Program.identity unaryNatBitEncoding).fanout
    (Program.identity unaryNatBitEncoding))

private theorem unarySquareProgram_run (value : ℕ) :
    unarySquareProgram.run value = value * value := by
  simp [unarySquareProgram]

noncomputable def unaryPowerNineProgram :
    Program ℕ ℕ unaryNatBitEncoding unaryNatBitEncoding := by
  let square := unarySquareProgram
  let fourth := square.comp square
  let eighth := square.comp fourth
  exact mulUnary.comp (eighth.fanout
    (Program.identity unaryNatBitEncoding))

private theorem unaryPowerNineProgram_run (value : ℕ) :
    unaryPowerNineProgram.run value = value ^ 9 := by
  simp only [unaryPowerNineProgram, Program.comp_run,
    Program.fanout_run, Program.identity_run, unarySquareProgram_run,
    mulUnary_run]
  ring

/-- The initial item budget plus the quadratic word's generator items,
with the final `+1` needed by the size estimate. -/
noncomputable def actualPermutationTableCapBaseProgram :
    Program (ℕ × ℕ) ℕ
      (prodBitEncoding unaryNatBitEncoding unaryNatBitEncoding)
      unaryNatBitEncoding := by
  let N := unaryNatBitEncoding
  let NN := prodBitEncoding N N
  let width : Program _ _ NN N := projectFirst N N
  let localBudget : Program _ _ NN N := projectSecond N N
  let one : Program _ _ NN N := constant NN N 1
  let fourWidth := unaryDoubleProgram.comp
    (unaryDoubleProgram.comp width)
  let n := predecessorUnary.comp width
  let twoNPlusOne := addUnary.comp
    ((unaryDoubleProgram.comp n).fanout one)
  let wordBound := mulUnary.comp (width.fanout twoNPlusOne)
  let generatorBudget := addUnary.comp (fourWidth.fanout localBudget)
  let wordItems := mulUnary.comp (wordBound.fanout generatorBudget)
  let initialAndWord := addUnary.comp (fourWidth.fanout wordItems)
  exact addUnary.comp (initialAndWord.fanout one)

private theorem actualPermutationTableCapBaseProgram_run
    (width localBudget : ℕ) :
    actualPermutationTableCapBaseProgram.run (width, localBudget) =
      4 * width +
        (width * (2 * (width - 1) + 1)) *
          (4 * width + localBudget) + 1 := by
  simp only [actualPermutationTableCapBaseProgram, Program.comp_run,
    Program.fanout_run, projectFirst_run, projectSecond_run,
    unaryDoubleProgram_run, predecessorUnary_run,
    constant_run, addUnary_run, mulUnary_run]
  ring

/-- The small linear term `1 + 2*(width+1)` in the encoded-size cap. -/
noncomputable def actualPermutationTableCapTailProgram :
    Program (ℕ × ℕ) ℕ
      (prodBitEncoding unaryNatBitEncoding unaryNatBitEncoding)
      unaryNatBitEncoding := by
  let N := unaryNatBitEncoding
  let NN := prodBitEncoding N N
  let width : Program _ _ NN N := projectFirst N N
  let one : Program _ _ NN N := constant NN N 1
  let widthPlusOne := addUnary.comp (width.fanout one)
  exact addUnary.comp
    (one.fanout (unaryDoubleProgram.comp widthPlusOne))

private theorem actualPermutationTableCapTailProgram_run
    (width localBudget : ℕ) :
    actualPermutationTableCapTailProgram.run (width, localBudget) =
      1 + 2 * (width + 1) := by
  simp only [actualPermutationTableCapTailProgram, Program.comp_run,
    Program.fanout_run, projectFirst_run, unaryDoubleProgram_run,
    constant_run, addUnary_run]
  omega

/-- Compute the explicit polynomial prefix cap from the source-paid unary
width and local crossing item budget. The width is expected to be `n+1`,
but the program is total for every input. -/
noncomputable def actualPermutationTableCapProgram
    (palette : Palette F d)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature F d arity)) :
    Program (ℕ × ℕ) ℕ
      (prodBitEncoding unaryNatBitEncoding unaryNatBitEncoding)
      unaryNatBitEncoding := by
  let N := unaryNatBitEncoding
  let NN := prodBitEncoding N N
  let coefficient : Program _ _ NN N := constant NN N
    (2 * (2001 *
      (((2 * paletteSignatureEncodedBound palette signatureEncoding + 5) *
        1001 + 1) ^ 3)))
  let power := unaryPowerNineProgram.comp
    actualPermutationTableCapBaseProgram
  let main := mulUnary.comp (coefficient.fanout power)
  exact addUnary.comp
    (main.fanout actualPermutationTableCapTailProgram)

/-- The computed cap is exactly the public prefix cap at the quadratic
adjacent-word length bound. -/
theorem actualPermutationTableCapProgram_run
    (palette : Palette F d)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature F d arity))
    (width localBudget : ℕ) :
    (actualPermutationTableCapProgram palette signatureEncoding).run
      (width, localBudget) =
      actualPaletteWordPrefixCap palette signatureEncoding
        width (4 * width) (4 * width + localBudget)
        (width * (2 * (width - 1) + 1)) := by
  simp only [actualPermutationTableCapProgram, Program.comp_run,
    Program.fanout_run, actualPermutationTableCapTailProgram_run,
    actualPermutationTableCapBaseProgram_run,
    unaryPowerNineProgram_run, constant_run,
    addUnary_run, mulUnary_run]
  unfold actualPaletteWordPrefixCap
  ring

end SymPlGH.Bridge
