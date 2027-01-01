module

public import SymPlGH.Bridge.Palette.PaletteProjectiveFrame
public import SymPlGH.Core.Finite.FiniteHadamardPowers
public import SymPlGH.Bridge.Palette.PaletteFullClosingFaithful
/-!
# Generator-level resources for faithful ordinary full closing

This module separates two extensions from actual generators to their
linear spans. Entrywise conjugation is conjugate-linear; reversing
ordered ports is linear. Thus a conjugation witness for each actual
source tensor and a routed opposite-boundary context for each actual
source tensor suffice for the span duality used by full closing.

The finite-type Hadamard theorem supplies the first witness under its
actual all-one and multiplication hypotheses. It does not supply the
second. The finite-type-free interpolation route from positive actual
copying powers is proved in `PaletteHadamardVandermondeConjugate`.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH SymPlGH.Statement
open scoped Classical

variable {d n : ℕ}

/-- The missing cup/cap routing resource at the level of actual
labelled diagrams. A construction from fixed-palette free strands,
boundary bending, and swap controls must provide this map and its
exact ordered tensor identity. It is stronger than span membership
and does not assert a coordinate pin. -/
structure PaletteActualBoundaryMirror
    (palette : Palette ℂ d) (word : Fin n → Bool) where
  toContext : PaletteFormalBoundary palette word →
    PaletteFormalBoundary palette (oppositeReversedWord word)
  sourceValue_toContext : ∀ diagram,
    (toContext diagram).sourceValue =
      reverseBoundaryTensor diagram.sourceValue

variable {F : Type} [Field F]

end SymPlGH.Bridge
