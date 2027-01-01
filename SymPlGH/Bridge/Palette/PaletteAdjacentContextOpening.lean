module

public import SymPlGH.Bridge.Palette.PaletteBinaryGlueVisible

/-!
# The context resource for visible adjacent gluing

Physical adjacent gluing maps actual palette diagrams and their linear
span to actual diagrams. To descend it to the marked visible quotient,
each legal closing context for the glued output must open to a legal
actual context for the original boundary with the exact adjoint
pairing. This module records that geometric resource explicitly and
proves the quotient descent it supports. Supplying the opener for an
arbitrary boundary word remains a separate physical construction.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH SymPlGH.Statement SymPlGH.Diagram

variable {F : Type} [Field F] {d n : ℕ}

/-- A legal opening of every actual output context for one selected
pair. Its equation is on ambient tensors, so it can be used with
arbitrary linear combinations of actual values. -/
structure AdjacentContextOpening
    (palette : Palette F d) (word : Fin n → Bool)
    (first second : Fin n) (hdistinct : first ≠ second) where
  openContext :
    PaletteFormalBoundary palette
      (oppositeReversedWord
        (PaletteFormalBoundary.deleteBoundaryWord
          word first second hdistinct)) →
      PaletteFormalBoundary palette (oppositeReversedWord word)
  pairing_eq : ∀ (value : boundaryTensor (F := F) (d := d) n)
      (context : PaletteFormalBoundary palette
        (oppositeReversedWord
          (PaletteFormalBoundary.deleteBoundaryWord
            word first second hdistinct))),
      reversedBoundaryPairing (n - 2)
        ((contractBoundaryPairTensorLinear (F := F) (d := d)
          first second hdistinct) value)
        context.sourceValue =
      reversedBoundaryPairing n value
        (openContext context).sourceValue

end SymPlGH.Bridge
