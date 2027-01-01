module

public import SymPlGH.Bridge.Palette.PaletteAnyWidthLastFirstJoinPrinter
public import SymPlGH.Bridge.Group.GroupActualPhysicalProductStep
public import SymPlGH.Bridge.Palette.PaletteTwoPortBlockOperatorPrinter
public import SymPlGH.Diagram.OrderedGadgetTwoClosureCastCode

/-!
# Uniform two-port product-box code operations

A host with at least three positive boundary ports is joined to a
fixed `--+` product box. Two adjacent-pair closures consume the two
rightmost host ports and the box inputs. Both offsets are computed
from the input host's encoded boundary width.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Diagram
open SymPlGH.Diagram.OrderedGadget
open SymPlGH.Complexity.Structured
open scoped Classical

variable {F : Type} [Field F] {d : ℕ}

private theorem relabelColour_gadget
    {palette : Palette F d} {n : ℕ}
    {oldWord newWord : Fin n → Bool}
    (diagram : PaletteFormalBoundary palette oldWord)
    (h : oldWord = newWord) :
    (diagram.relabelColour h).gadget = diagram.gadget := by
  cases h
  rfl

/-- At least one host port survives two product-box contractions. -/
abbrev ThreePortAnyWidthGadget (F : Type) (d : ℕ) :=
  {gadget : AnyWidthGadget F d // 3 ≤ gadget.1}

/-- The bit encoding of `ThreePortAnyWidthGadget F d`. -/
noncomputable def threePortAnyWidthGadgetBitEncoding
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature F d arity)) :
    BitEncoding (ThreePortAnyWidthGadget F d) :=
  BitEncoding.restrict (anyWidthGadgetBitEncoding signatureEncoding)
    (fun gadget => 3 ≤ gadget.1)

theorem productBoxWord_cons :
    productBoxWord =
      Fin.cons false (fun i : Fin 2 => decide (i.val = 1)) := by
  funext i
  fin_cases i <;> rfl

/-- The first closure is the uniform last-to-first join with the
fixed actual product box. -/
noncomputable def productMoveFirstClosurePrinter
    {palette : Palette F d}
    (box : PaletteFormalBoundary palette productBoxWord)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature F d arity)) :
    Program (ThreePortAnyWidthGadget F d) (AnyWidthGadget F d)
      (threePortAnyWidthGadgetBitEncoding signatureEncoding)
      (anyWidthGadgetBitEncoding signatureEncoding) := by
  let gadgetEncoding := anyWidthGadgetBitEncoding signatureEncoding
  let erased := Program.eraseSubtype gadgetEncoding
    (fun gadget : AnyWidthGadget F d => 3 ≤ gadget.1)
  have hpositive : ∀ input : ThreePortAnyWidthGadget F d,
      0 < (erased.run input).1 := by
    intro input
    change 0 < input.val.1
    omega
  let positive := erased.certifyOutput
    (predicate := fun gadget : AnyWidthGadget F d => 0 < gadget.1)
    hpositive
  exact (positiveAnyWidthLastFirstJoinGadgetPrinter
    (box.relabelColour productBoxWord_cons)
    signatureEncoding).comp positive

theorem productMoveFirstClosurePrinter_run_width
    {palette : Palette F d}
    (box : PaletteFormalBoundary palette productBoxWord)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature F d arity))
    (host : ThreePortAnyWidthGadget F d) :
    ((productMoveFirstClosurePrinter box signatureEncoding).run host).1 =
      host.val.1 + 1 := by
  change ((positiveAnyWidthLastFirstJoinGadgetPrinter
    (box.relabelColour productBoxWord_cons)
    signatureEncoding).run
      ⟨host.val, by omega⟩).1 = _
  rw [positiveAnyWidthLastFirstJoinGadgetPrinter_run]
  change (host.val.1+3)-2 = host.val.1+1
  omega

/-- A single standard-TM2 program prints the two selected pair
closures for every input host width at least three. -/
noncomputable def anyWidthProductMoveGadgetPrinter
    {palette : Palette F d}
    (box : PaletteFormalBoundary palette productBoxWord)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature F d arity)) :
    Program (ThreePortAnyWidthGadget F d) (AnyWidthGadget F d)
      (threePortAnyWidthGadgetBitEncoding signatureEncoding)
      (anyWidthGadgetBitEncoding signatureEncoding) := by
  let gadgetEncoding := anyWidthGadgetBitEncoding signatureEncoding
  let erased := Program.eraseSubtype gadgetEncoding
    (fun gadget : AnyWidthGadget F d => 3 ≤ gadget.1)
  let width := (anyWidthGadgetWidthProgram signatureEncoding).comp erased
  let offset := predecessorUnary.comp (predecessorUnary.comp width)
  let first := productMoveFirstClosurePrinter box signatureEncoding
  let raw := first.fanout offset
  have hbound : ∀ host : ThreePortAnyWidthGadget F d,
      (raw.run host).2 + 1 < (raw.run host).1.1 := by
    intro host
    change host.val.1-1-1+1 <
      (first.run host).1
    rw [productMoveFirstClosurePrinter_run_width]
    have hthree := host.property
    omega
  let request := raw.certifyOutput
    (predicate := fun output : AnyWidthGadget F d × ℕ =>
      output.2 + 1 < output.1.1) hbound
  exact (anyWidthOffsetClosureProgramRawBacked
    signatureEncoding).comp request

end SymPlGH.Bridge
