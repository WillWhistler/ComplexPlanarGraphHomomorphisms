module

public import SymPlGH.Bridge.Palette.PaletteAnyWidthPositiveNegativeStepPrinter

/-!
# Uniform fixed-width positive–negative bundle printer

The number of opposing ports belongs to the fixed operator.  The host
prefix length is read from its raw-backed gadget code.  Each closure
prints one selected middle pair, with a positive host port retained.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Diagram
open SymPlGH.Diagram.OrderedGadget
open SymPlGH.Complexity.Structured
open scoped Classical

variable {F : Type} [Field F] {d : ℕ}

/-- An input containing two opposite `m`-blocks, `b` output ports,
and at least one untouched host port. -/
abbrev PositiveNegativeBundleInput (F : Type) (d m b : ℕ) :=
  {gadget : AnyWidthGadget F d // 2*m+b+1 ≤ gadget.1}

/-- The bit encoding of `PositiveNegativeBundleInput F d m b`. -/
noncomputable def positiveNegativeBundleInputBitEncoding
    (m b : ℕ)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature F d arity)) :
    BitEncoding (PositiveNegativeBundleInput F d m b) :=
  BitEncoding.restrict (anyWidthGadgetBitEncoding signatureEncoding)
    (fun gadget => 2*m+b+1 ≤ gadget.1)

/-- The closing request has width two less than the input. -/
theorem positiveNegativeStepRequest_close_width
    (m b : ℕ) (input : PositiveNegativeStepInput F d m b) :
    (positiveNegativeStepRequest m b input).close.1 = input.val.1 - 2 := by
  rfl

/-- Close all ports of the fixed negative input block.  The recursive
program count is fixed by `m`, while every selected offset is computed
from the changing encoded host boundary width. -/
noncomputable def positiveNegativeBundlePrinter (b : ℕ) :
    (m : ℕ) →
      (signatureEncoding :
        (arity : ℕ) → BitEncoding (Signature F d arity)) →
      Program (PositiveNegativeBundleInput F d m b) (AnyWidthGadget F d)
        (positiveNegativeBundleInputBitEncoding m b signatureEncoding)
        (anyWidthGadgetBitEncoding signatureEncoding)
  | 0, signatureEncoding =>
      Program.eraseSubtype (anyWidthGadgetBitEncoding signatureEncoding)
        (fun gadget : AnyWidthGadget F d => 2*0+b+1 ≤ gadget.1)
  | m+1, signatureEncoding => by
      let gadgetEncoding := anyWidthGadgetBitEncoding signatureEncoding
      let erased := Program.eraseSubtype gadgetEncoding
        (fun gadget : AnyWidthGadget F d => 2*(m+1)+b+1 ≤ gadget.1)
      have hstep : ∀ input : PositiveNegativeBundleInput F d (m+1) b,
          2*m+3+b ≤ (erased.run input).1 := by
        intro input
        rw [Program.eraseSubtype_run]
        have hwide := input.property
        omega
      let typed := erased.certifyOutput
        (predicate := fun gadget : AnyWidthGadget F d =>
          2*m+3+b ≤ gadget.1) hstep
      let step := (positiveNegativeStepPrinter m b signatureEncoding).comp typed
      have hnext : ∀ input : PositiveNegativeBundleInput F d (m+1) b,
          2*m+b+1 ≤ (step.run input).1 := by
        intro input
        change 2*m+b+1 ≤
          ((positiveNegativeStepPrinter m b signatureEncoding).run
            (typed.run input)).1
        rw [positiveNegativeStepPrinter_run,
          positiveNegativeStepRequest_close_width]
        have hwide := input.property
        have htyped : (typed.run input).val = input.val := by
          rfl
        rw [htyped]
        omega
      let next := step.certifyOutput
        (predicate := fun gadget : AnyWidthGadget F d =>
          2*m+b+1 ≤ gadget.1) hnext
      exact (positiveNegativeBundlePrinter b m signatureEncoding).comp next

/-- Every closed pair removes two boundary ports, regardless of the
host labels or whether the input carries a palette certificate. -/
theorem positiveNegativeBundlePrinter_run_width
    (b : ℕ)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature F d arity)) :
    ∀ (m : ℕ) (input : PositiveNegativeBundleInput F d m b),
      ((positiveNegativeBundlePrinter b m signatureEncoding).run input).1 =
        input.val.1 - 2*m := by
  intro m
  induction m with
  | zero =>
      intro input
      rfl
  | succ m ih =>
      intro input
      simp only [positiveNegativeBundlePrinter]
      dsimp only [Program.comp, Function.comp_apply,
        Program.certifyOutput]
      simp only [ih, positiveNegativeStepPrinter_run,
        positiveNegativeStepRequest_close_width,
        Program.eraseSubtype_run]
      omega

end SymPlGH.Bridge
