module

public import SymPlGH.Problem.NativeSeam.NativeSeamPlacement

/-!
# Boundary and private colours of a cut through whole native pieces
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.TwoSorted.NativeSeamPlacement

open SymPlGH.TwoSorted.NativeSourceOneRoster PlanarHom MultiGraph Set unitInterval
open scoped Classical BigOperators

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P}
  {C Wire : Type} {Port : C → Type} (A : NativeSeamPlacement R Port Wire)

end SymPlGH.TwoSorted.NativeSeamPlacement

namespace SymPlGH.TwoSorted.NativeSeamGraph

open SymPlGH.TwoSorted.NativeSourceOneRoster
open scoped Classical BigOperators

variable {q : ℕ} {P : Presentation q q} {C Wire : Type} {Port : C → Type}
  (A : NativeSeamGraph P Port Wire)

/-- A private colour of a whole piece at a named vertex of its literal graph. -/
def privateColour (c : C) : (side : Bool) → A.TypedPrivate side c → A.PrivateAssignment c → Fin q
  | false, v, colours => colours.1 v
  | true, v, colours => colours.2 v

variable [Fintype Wire]

end SymPlGH.TwoSorted.NativeSeamGraph
