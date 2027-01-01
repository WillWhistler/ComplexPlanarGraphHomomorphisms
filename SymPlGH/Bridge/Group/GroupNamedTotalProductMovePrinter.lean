module

public import SymPlGH.Bridge.Group.GroupNamedProductMovePrinter
public import SymPlGH.Complexity.Structured.Natural
public import SymPlGH.Complexity.Structured.UnaryConversion
public import SymPlGH.Complexity.Structured.Conditional
public import SymPlGH.Diagram.OrderedGadgetIdentity

/-!
# Total source-paid physical product step

The actual product-box move requires at least three boundary ports.
For a total fold client, a fixed four-port dummy gadget is appended
only on shorter malformed inputs, allowing the same raw pair closures
to run.  The result selector returns the original short input.  On
every width at least three, the complete output is exactly the named
actual product-box move.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Diagram
open SymPlGH.Diagram.OrderedGadget
open SymPlGH.Complexity.Structured
open scoped Classical
set_option maxHeartbeats 1000000

variable {G F : Type} [Group G] [Field F] {d : ℕ}

/-- Inspect the raw-backed boundary width with a standard TM2. -/
noncomputable def anyWidthAtLeastThreeProgram
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature F d arity)) :
    Program (AnyWidthGadget F d) Bool
      (anyWidthGadgetBitEncoding signatureEncoding)
      boolBitEncoding := by
  let E := anyWidthGadgetBitEncoding signatureEncoding
  let two := constant E natBitEncoding 2
  let width := unaryToBinary.comp
    (anyWidthGadgetWidthProgram signatureEncoding)
  exact lessThan.comp (two.fanout width)

/-- The width test checks that the width is at least three. -/
@[simp] theorem anyWidthAtLeastThreeProgram_run
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature F d arity))
    (input : AnyWidthGadget F d) :
    (anyWidthAtLeastThreeProgram signatureEncoding).run input =
      decide (3 ≤ input.1) := by
  simp [anyWidthAtLeastThreeProgram]
  omega

/-- The short-width padding has four dummy external ports. Its code is
fixed at compile time and is never returned on a valid physical input. -/
def productMoveDummy (F : Type) (d : ℕ) : AnyWidthGadget F d :=
  ⟨4, OrderedGadget.identity F d 2⟩

/-- Semantic totalization of the named product step. -/
noncomputable def totalNamedProductMove
    {palette : Palette F d} {basis : G ≃ Domain d}
    {k R : ℕ} (core : GroupNamedActualRecordCore palette basis k R)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature F d arity))
    (input : AnyWidthGadget F d) : AnyWidthGadget F d :=
  if h : 3 ≤ input.1 then
    (core.anyWidthProductMovePrinter signatureEncoding).run ⟨input, h⟩
  else input

/-- One total standard-TM2 product client. On short raw inputs it
computes a padded candidate and discards it; the unchanged input is
returned. On valid widths the printed code is the actual box move. -/
noncomputable def totalNamedProductMovePrinter
    {palette : Palette F d} {basis : G ≃ Domain d}
    {k R : ℕ} (core : GroupNamedActualRecordCore palette basis k R)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature F d arity)) :
    Program (AnyWidthGadget F d) (AnyWidthGadget F d)
      (anyWidthGadgetBitEncoding signatureEncoding)
      (anyWidthGadgetBitEncoding signatureEncoding) := by
  let E := anyWidthGadgetBitEncoding signatureEncoding
  let original := Program.identity E
  let padding := constant E E (productMoveDummy F d)
  let padded := (anyWidthJuxtaposeProgramRawBacked
    signatureEncoding).comp (original.fanout padding)
  let valid := anyWidthAtLeastThreeProgram signatureEncoding
  let selected := (selectByBool E).comp
    (valid.fanout (original.fanout padded))
  have hselected : ∀ input : AnyWidthGadget F d,
      3 ≤ (selected.run input).1 := by
    intro input
    simp only [selected, Program.comp_run, Program.fanout_run,
      selectByBool_run, valid, anyWidthAtLeastThreeProgram_run,
      original, Program.identity_run, padded,
      anyWidthJuxtaposeProgramRawBacked_run,
      padding, constant_run]
    split_ifs with h
    · exact of_decide_eq_true h
    · change 3 ≤ input.1 + 4
      omega
  let typed := selected.certifyOutput
    (predicate := fun output : AnyWidthGadget F d => 3 ≤ output.1)
    hselected
  let moved := (core.anyWidthProductMovePrinter
    signatureEncoding).comp typed
  let output := (selectByBool E).comp
    (valid.fanout (moved.fanout original))
  refine output.transport (totalNamedProductMove core signatureEncoding) ?_
  intro input
  have hvalid : valid.run input = decide (3 ≤ input.1) :=
    anyWidthAtLeastThreeProgram_run signatureEncoding input
  by_cases h : 3 ≤ input.1
  · have hv : valid.run input = true := by
      rw [hvalid]
      exact decide_eq_true h
    have hselectedInput : selected.run input = input := by
      change (selectByBool E).run
        (valid.run input, (input, padded.run input)) = input
      rw [hv, selectByBool_run]
      rfl
    have htyped : typed.run input =
        (⟨input, h⟩ : ThreePortAnyWidthGadget F d) := by
      apply Subtype.ext
      exact hselectedInput
    calc
      output.run input = moved.run input := by
        change (selectByBool E).run
          (valid.run input, (moved.run input, input)) = _
        rw [hv, selectByBool_run]
        rfl
      _ = (core.anyWidthProductMovePrinter
          signatureEncoding).run ⟨input, h⟩ := by
        change (core.anyWidthProductMovePrinter
          signatureEncoding).run (typed.run input) = _
        rw [htyped]
      _ = totalNamedProductMove core signatureEncoding input := by
        simp [totalNamedProductMove, h]
  · have hv : valid.run input = false := by
      rw [hvalid]
      exact decide_eq_false h
    change (selectByBool E).run
      (valid.run input, (moved.run input, input)) = _
    rw [hv, selectByBool_run]
    simp [totalNamedProductMove, h]

/-- The product move printer performs the total product move. -/
@[simp] theorem totalNamedProductMovePrinter_run
    {palette : Palette F d} {basis : G ≃ Domain d}
    {k R : ℕ} (core : GroupNamedActualRecordCore palette basis k R)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature F d arity))
    (input : AnyWidthGadget F d) :
    (totalNamedProductMovePrinter core signatureEncoding).run input =
      totalNamedProductMove core signatureEncoding input := by
  rfl

end SymPlGH.Bridge
