module

public import SymPlGH.Bridge.PaletteActual.PaletteActualPublicDistinctInstanceTrace
public import SymPlGH.Bridge.PaletteActual.PaletteActualAnyWidthVerticalMachine

/-!
# Canonical source-paid identity for the bare distinct-scope CSP trace

The initial global cable is the actual palette identity at the public
variable width. Its complete code is already printed by the standard
TM2 identity writer, so the trace theorem need not take an additional
initial gadget resource. A uniform prefix cap is still required.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH
open SymPlGH.Core
open SymPlGH.Statement
open SymPlGH.Diagram
open SymPlGH.Diagram.OrderedGadget
open SymPlGH.Problem
open SymPlGH.Problem.CSP
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open SymPlGH.Complexity.TM2ThreadedListFold

variable {F : Type} [Field F] {d : ℕ}

/-- The palette's canonical actual identity at a specified cable
width, with no signature or scalar resource. -/
noncomputable def actualPaletteFixedWidthIdentity
    (palette : Palette F d) (width : ℕ) :
    ActualPaletteFixedWidthOperator palette width :=
  ⟨OrderedGadget.identity F d width,
    (paletteRectangularGadgetClass palette).identity_mem width⟩

/-- The actual identity operator of a given width has the identity matrix. -/
theorem actualPaletteFixedWidthIdentity_matrix
    (palette : Palette F d) (width : ℕ) :
    (actualPaletteFixedWidthIdentity palette width).val.operatorMatrix =
      Matrix.diagonal (fun _ => (1 : F)) := by
  rw [actualPaletteFixedWidthIdentity]
  rw [OrderedGadget.operatorMatrix_identity]
  simp

/-- The identity program prints the actual identity operator of the given width. -/
theorem actualPaletteFixedWidthIdentity_program
    (palette : Palette F d)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature F d arity))
    (width : ℕ) :
    (actualPaletteAnyWidthIdentityProgramRawBacked palette
      signatureEncoding).run width =
        (actualPaletteFixedWidthIdentity palette width).asAnyWidth := by
  apply Subtype.ext
  rfl

end SymPlGH.Bridge
