module

public import SymPlGH.Bridge.Palette.PaletteLastFirstPositiveNegativeJoin
public import SymPlGH.Diagram.OrderedGadgetHorizontalMachine
public import SymPlGH.Diagram.OrderedGadgetPairGlueMachine
public import SymPlGH.Complexity.Structured.Constant

/-!
# Source-paid last-to-first physical join

The first gadget is input data. The second is a fixed actual palette
boundary. Its complete code is appended and the designated adjacent
opposite-shore ports are closed by standard TM2 programs.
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

/-- A standard-TM2 printer for a last-positive to first-negative
physical join, with the second actual gadget fixed. -/
noncomputable def lastFirstPositiveNegativeJoinGadgetPrinter
    (a b : ℕ) {palette : Palette F d}
    {suffix : Fin b → Bool}
    (second : PaletteFormalBoundary palette (Fin.cons false suffix))
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature F d arity)) :
    Program (OrderedGadget F d (a+1))
      (OrderedGadget F d (a+b))
      (rawBackedBitEncoding signatureEncoding)
      (rawBackedBitEncoding signatureEncoding) := by
  let first := Program.identity
    (rawBackedBitEncoding (n := a+1) signatureEncoding)
  let fixed := constant
    (rawBackedBitEncoding (n := a+1) signatureEncoding)
    (rawBackedBitEncoding signatureEncoding)
    second.gadget
  let joined := (juxtaposeProgramRawBacked signatureEncoding).comp
    (first.fanout fixed)
  let normalized := (castPortCountProgramRawBacked
    (by omega : (a+1)+(b+1) = (a+b)+2)
    signatureEncoding).comp joined
  let closed := (closePairProgramRawBacked signatureEncoding
    (middlePairFirst a b) (middlePairSecond a b)
    (middlePair_distinct a b)).comp normalized
  exact (castPortCountProgramRawBacked
    (by omega : ((a+b)+2)-2 = a+b)
    signatureEncoding).comp closed

/-- The decoded output gadget is exactly the actual planar join.
Thus the complete raw-backed output word matches the formal circuit. -/
theorem lastFirstPositiveNegativeJoinGadgetPrinter_run
    (a b : ℕ) (ha : 0 < a) (palette : Palette F d)
    (headWord : Fin a → Bool) (suffix : Fin b → Bool)
    (first : PaletteFormalBoundary palette (Fin.snoc headWord true))
    (second : PaletteFormalBoundary palette (Fin.cons false suffix))
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature F d arity)) :
    (lastFirstPositiveNegativeJoinGadgetPrinter a b second
      signatureEncoding).run first.gadget =
      (lastFirstPositiveNegativeJoin ha palette headWord suffix
        first second).gadget := by
  simp only [lastFirstPositiveNegativeJoinGadgetPrinter,
    Program.comp_run, castPortCountProgramRawBacked_run,
    closePairProgramRawBacked_run,
    juxtaposeProgramRawBacked, Program.identity_run,
    Program.fanout_run, constant_run]
  unfold lastFirstPositiveNegativeJoin
  rw [relabelColour_gadget]
  unfold PaletteFormalBoundary.closeMiddleCanonical
  rw [PaletteFormalBoundary.closeAdjacentCanonical,
    relabelColour_gadget]
  simp only [PaletteFormalBoundary.closeAdjacent,
    relabelColour_gadget,
    PaletteFormalBoundary.castPortCount,
    PaletteFormalBoundary.juxtapose]
  rfl

end SymPlGH.Bridge
