module

public import SymPlGH.Problem.Planar.PlanarThreeColouringSectorClauseComponents
/-!
# Reduced colour states of the paper's two-way converter

The two exclusive-crossing diamonds of Figure 13 force opposite rim
colours to agree and force each centre. After those forced colours are
removed, only the four vertices `i,j',k,k'` remain. This file counts
their states exactly for a supplied distinct ordered reference pair.
The bridge to every proper colouring of the literal 52-dart map is a
separate theorem; reduced and physical states are kept distinct.
-/

@[expose] public section

namespace SymPlGH.Problem

/-- Reduced vertex colours in order `i,j',k,k'`. -/
def TwoWayReducedEdges
    (black gray x t : Fin 3) (privateColour : Fin 4 → Fin 3) : Prop :=
  let i := privateColour 0
  let j' := privateColour 1
  let k := privateColour 2
  let k' := privateColour 3
  i ≠ black ∧ j' ≠ gray ∧
    x ≠ i ∧ x ≠ j' ∧ t ≠ i ∧ t ≠ j' ∧
    black ≠ k ∧ k ≠ i ∧ k ≠ j' ∧
    j' ≠ k' ∧ k' ≠ i ∧ k' ≠ gray

instance (black gray x t : Fin 3) (privateColour : Fin 4 → Fin 3) :
    Decidable (TwoWayReducedEdges black gray x t privateColour) := by
  unfold TwoWayReducedEdges
  infer_instance

/-- The private colourings of the reduced two-way converter compatible with the given boundary
    colours. -/
def TwoWayReducedFibre (black gray x t : Fin 3) :=
  {privateColour : Fin 4 → Fin 3 //
    TwoWayReducedEdges black gray x t privateColour}

instance (black gray x t : Fin 3) :
    Fintype (TwoWayReducedFibre black gray x t) :=
  Subtype.fintype _

/-- The precise five two-way dark configurations: one white-white and
four dark-dark, relative to a distinct ordered reference pair. -/
def TwoWayDarkRelation (black gray x t : Fin 3) : Prop :=
  black ≠ gray ∧
    ((x = thirdColour black gray ∧ t = thirdColour black gray) ∨
      ((x = black ∨ x = gray) ∧ (t = black ∨ t = gray)))

instance (black gray x t : Fin 3) :
    Decidable (TwoWayDarkRelation black gray x t) := by
  unfold TwoWayDarkRelation
  infer_instance

end SymPlGH.Problem
