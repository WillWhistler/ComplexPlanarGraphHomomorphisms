module

public import SymPlGH.Problem.Actual.ActualBinaryGraphOperations
public import SymPlGH.Problem.ChannelPairReadouts
public import SymPlGH.Core.Finite.FiniteAnchoredChannels

/-!
# Actual graph values of the two channel readouts

Each readout retains exactly the original weighted occurrences. At
one colour sort, both readouts inherit a finite projective frame
from the palette's full set of actual planar binary values.
-/

@[expose] public section

namespace SymPlGH

open PlanarHom PlanarHom.MultiGraph PlanarHom.TwoTerminal SymPlGH
open scoped Matrix Classical

variable {C : Type} [Fintype C]

/-- An operator whose Choi tensor has an ordered four-terminal
graph representative in the palette, up to nonzero scale. -/
def PlanarChoiGraphValue (tables : Set (Matrix C C ℂ))
    (A : Matrix (C × C) (C × C) ℂ) : Prop :=
  ∃ (V E : Type) (_ : Fintype V) (_ : Fintype E) (G : MultiGraph (Fin 4 ⊕ V) E),
    Nonempty (OrderedFourTerminalDrawing G) ∧
      ∃ W : E → Matrix C C ℂ, (∀ e, W e ∈ tables) ∧
        ∃ c : ℂˣ, A = (c : ℂ) • fourTerminalChoiOperator G W (fun _ => 1)

namespace PlanarChoiGraphValue

variable {tables : Set (Matrix C C ℂ)}
variable {A : Matrix (C × C) (C × C) ℂ}

end PlanarChoiGraphValue
end SymPlGH
