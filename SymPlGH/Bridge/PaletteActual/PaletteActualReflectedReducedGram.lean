module

public import SymPlGH.Bridge.Palette.PaletteMirrorMiddleFold
public import SymPlGH.Bridge.Palette.PaletteLastFirstPositiveNegativeJoin
public import SymPlGH.Bridge.Palette.PaletteProjectiveFrame
public import SymPlGH.Core.OrdinaryReducedGramContraction
public import SymPlGH.Bridge.Palette.PaletteRectangularTensorEquiv

/-!
# Actual ordinary reduced Grams

A supplied conjugate reflection is glued along the whole complementary
arc. Both copies of the retained arc remain on the boundary in their
original planar order, with the reflected copy reversed and opposite.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Diagram.OrderedGadget
open scoped Classical BigOperators

variable {F : Type} [Field F] {d retained contracted : ℕ} {palette : Palette F d}

/-- A conjugate reflection of one actual diagram, with its nonzero
projective scalar and its complete ordered boundary equation. -/
structure ActualOrdinaryConjugateReflection
    (conjugate : F →+* F) {ports : ℕ} {word : Fin ports → Bool}
    (source : PaletteFormalBoundary palette word) where
  diagram : PaletteFormalBoundary palette (oppositeReversedWord word)
  scalar : F
  scalar_ne_zero : scalar ≠ 0
  sourceValue_eq : ∀ assignment : Fin ports → Domain d,
    diagram.sourceValue assignment =
      scalar * conjugate (source.sourceValue (assignment ∘ Fin.revPerm))

namespace ActualOrdinaryConjugateReflection

variable {conjugate : F →+* F} {kept : Fin retained → Bool}
variable {complement : Fin contracted → Bool}
variable {source : PaletteFormalBoundary palette (Fin.append kept complement)}
variable (reflection : ActualOrdinaryConjugateReflection conjugate source)

end ActualOrdinaryConjugateReflection

end SymPlGH.Bridge
