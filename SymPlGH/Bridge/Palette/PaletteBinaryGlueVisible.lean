module

public import SymPlGH.Bridge.Palette.PaletteAdjacentGlueSpan
public import SymPlGH.Bridge.Palette.PaletteAlternatingFourUnits

/-!
# Binary closure on the actual-context visible quotient

For a two-port opposite-colour boundary, the free strand is an actual
closing context. This identifies binary pair contraction with one of the
functionals defining the closure radical.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH SymPlGH.Statement SymPlGH.Diagram
open SymPlGH.Diagram.OrderedGadget
open SymPlGH.Diagram.HalfEdge

variable {F : Type} [Field F] {d : ℕ}

/-- The free strand is an actual opposite-reversed closing context for
every two-port opposite-colour word. -/
def binaryClosureContext (palette : Palette F d)
    (word : Fin 2 → Bool) (hcolour : word 0 ≠ word 1) :
    PaletteFormalBoundary palette (oppositeReversedWord word) where
  gadget := OrderedGadget.strand F d
  planar := OrderedGadget.strand_isComponentwiseOuterPlane F d
  cert := orientedStrandCertificate palette (word 0)
  word := by
    rw [orientedStrandCertificate_colour]
    funext port
    fin_cases port <;>
      simp [oppositeReversedWord, Fin.rev]
    all_goals
      cases hzero : word 0 <;> cases hone : word 1 <;>
        simp_all

end SymPlGH.Bridge
