module

public import SymPlGH.Bridge.PaletteActual.PaletteActualAnyWidthWordStepMachine
public import SymPlGH.Complexity.Structured.CappedThreadFold

/-!
# Source-paid variable-width actual-word host

The input contains a unary size cap, an initial complete actual operator
code, and a framed list of complete actual operator codes. The standard
TM2 applies the uniform checked-width vertical step. At every prefix it
physically checks the complete encoded state size against the unary cap;
this makes the runtime polynomial for all inputs. On a supplied word whose
ordinary states fit the cap, the result is exactly the uncapped fold.

This machine is conditional on a source-paid cap; the generator codes and
a polynomial cap from the public source length are inputs.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH
open SymPlGH.Statement
open SymPlGH.Diagram
open SymPlGH.Diagram.OrderedGadget
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open SymPlGH.Complexity.TM2ThreadedListFold

variable {F : Type} [Field F] {d : ℕ}

/-- A fixed reset object for the malformed over-cap branch. The reset
branch never occurs under the exactness premise below. -/
def actualPaletteAnyWidthWordReset
    (palette : Palette F d) :
    ActualPaletteAnyWidthOperator palette :=
  ⟨⟨0, OrderedGadget.identity F d 0⟩,
    (paletteRectangularGadgetClass palette).identity_mem 0⟩

/-- A single standard TM2 folds complete source-paid actual gadgets at
the input-selected width, with a physically checked unary prefix cap.
The output remains an actual fixed-palette gadget even if the cap fires. -/
noncomputable def actualPaletteAnyWidthWordCappedFoldProgram
    (palette : Palette F d)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature F d arity)) :
    Program
      ((ℕ × ActualPaletteAnyWidthOperator palette) ×
        List (ActualPaletteAnyWidthOperator palette))
      (ℕ × ActualPaletteAnyWidthOperator palette)
      (inputEncoding
        (cappedThreadStateEncoding
          (actualPaletteAnyWidthOperatorBitEncoding palette
            signatureEncoding))
        (actualPaletteAnyWidthOperatorBitEncoding palette
          signatureEncoding))
      (cappedThreadStateEncoding
        (actualPaletteAnyWidthOperatorBitEncoding palette
          signatureEncoding)) :=
  cappedThreadFold
    (actualPaletteAnyWidthOperatorBitEncoding palette
      signatureEncoding)
    (actualPaletteAnyWidthOperatorBitEncoding palette
      signatureEncoding)
    (actualPaletteAnyWidthWordStepProgram palette signatureEncoding)
    (actualPaletteAnyWidthWordReset palette)

/-- When every actual prefix code fits the public unary cap, the machine
returns the exact ordinary physical fold and retains that cap. -/
theorem actualPaletteAnyWidthWordCappedFoldProgram_run_of_prefixBound
    (palette : Palette F d)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature F d arity))
    (cap : ℕ)
    (initial : ActualPaletteAnyWidthOperator palette)
    (entries : List (ActualPaletteAnyWidthOperator palette))
    (hprefix : ∀ consumed remaining,
      entries = consumed ++ remaining →
      (actualPaletteAnyWidthOperatorBitEncoding palette
        signatureEncoding).size
        (stateAfter
          (actualPaletteAnyWidthWordStepProgram palette
            signatureEncoding).run initial consumed) ≤ cap) :
    (actualPaletteAnyWidthWordCappedFoldProgram palette
      signatureEncoding).run ((cap, initial), entries) =
        (cap, foldWords
          (actualPaletteAnyWidthWordStepProgram palette
            signatureEncoding).run (initial, entries)) :=
  cappedThreadFold_run_of_prefixBound
    (actualPaletteAnyWidthOperatorBitEncoding palette
      signatureEncoding)
    (actualPaletteAnyWidthOperatorBitEncoding palette
      signatureEncoding)
    (actualPaletteAnyWidthWordStepProgram palette signatureEncoding)
    (actualPaletteAnyWidthWordReset palette)
    initial cap entries hprefix

end SymPlGH.Bridge
