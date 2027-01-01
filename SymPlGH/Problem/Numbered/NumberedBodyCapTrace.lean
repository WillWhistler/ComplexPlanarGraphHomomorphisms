module

public import SymPlGH.Problem.GeneratedBodyRoster
public import SymPlGH.Problem.Numbered.NumberedBodyNextEdit
public import SymPlGH.Problem.Body.BodyContourCapSchedule
public import SymPlGH.Problem.Body.BodyCapComposite

/-!
# The generated cap history consists of genuine adjacent caps

The immutable original residual list can include already closed
occurrences. Each numerical lookup nevertheless finds a live pair
on the current row, so the complete trace has the exact genuine
cap schedule and leaves the original exterior ports in order.
-/

@[expose] public section

namespace SymPlGH

open PlanarHom PlanarHom.MultiGraph Kasteleyn BodyContour

variable {E B : Type} [DecidableEq E] [DecidableEq B]

/-- The numerical instruction at each position is the literal cut
of the corresponding typed cap in the current contour. -/
inductive NumberedBodyCapTrace : BodyContour E B → List BodyEdit → Prop
  | done (W : BodyContour E B) (empty : W.remaining = ∅) : NumberedBodyCapTrace W []
  | close (W : BodyContour E B) (e : E) (live : e ∈ W.remaining) (s : Bool)
      (front back : List (Dart E ⊕ B)) (atCap : W.ports = front ++ .inl (e,s) :: .inl (e,!s) :: back)
      {tail : List BodyEdit} (rest : NumberedBodyCapTrace (W.erasePair e) tail) :
      NumberedBodyCapTrace W ((front.length,2,[]) :: tail)

end SymPlGH
