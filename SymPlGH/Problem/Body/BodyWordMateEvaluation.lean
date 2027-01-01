module

public import SymPlGH.Problem.Body.BodyCapWordAction

/-!
# Open a measured bank by the genuine mates of its directed ports

The incoming carriers follow the reverse order of the chosen
exterior dual block. Their cup and cap are the tensor pairings
of the same marked ports.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.MultiGraph.BodyContour

open CategoryTheory MonoidalCategory ExactPairing SymPlGH.PhysicalPassage

variable {C A : Type*} [Category* C] [MonoidalCategory C] {host : Bool → C}

/-- The incoming tensor pairs each named port with its genuine
opposite, in reverse order. The unit has no original port. -/
def oppositeTensorWord (mate : A → C) : List A → C
  | [] => 𝟙_ C
  | a :: rest => oppositeTensorWord mate rest ⊗ mate a

/-- Assemble the exact pairing, nesting the original adjacent
cups and caps without interchanging any two old carriers. -/
@[instance_reducible]
def oppositeWordPairing (kind mate : A → C) (duality : ∀ a, ExactPairing (mate a) (kind a)) :
    ∀ word : List A, ExactPairing (oppositeTensorWord mate word) (tensorWord kind word)
  | [] => exactPairingUnit
  | a :: rest =>
    letI := oppositeWordPairing kind mate duality rest
    letI := duality a
    ExactPairing.tensor

end PlanarHom.MultiGraph.BodyContour
