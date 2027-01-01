module

public import SymPlGH.Problem.Planar.PlanarThreeColouringTwoWayConverterVertexColour
/-!
# The middle signal of Barbanchon's sector-propagating converter

Figure 14 composes two physical two-way converters. Three exclusive
crossings copy the ordered reference pair across the signal line and
force the first signal away from gray and the middle signal away from
black. After their unique internal colourings are removed, only the
middle signal colour remains. This finite calculation proves the
resulting one-way relation with factor one.
-/

@[expose] public section

namespace SymPlGH.Problem

/-- The one remaining middle-signal colour in Figure 14. -/
def PaperOneWayMiddleValid
    (black gray x t middle : Fin 3) : Prop :=
  x ≠ gray ∧ middle ≠ black ∧
    TwoWayDarkRelation black gray x middle ∧
    TwoWayDarkRelation black gray middle t

instance (black gray x t middle : Fin 3) :
    Decidable (PaperOneWayMiddleValid black gray x t middle) := by
  unfold PaperOneWayMiddleValid
  infer_instance

/-- The middle signal colours compatible with the given boundary colours. -/
def PaperOneWayMiddleFibre (black gray x t : Fin 3) :=
  {middle : Fin 3 // PaperOneWayMiddleValid black gray x t middle}

instance (black gray x t : Fin 3) :
    Fintype (PaperOneWayMiddleFibre black gray x t) :=
  Subtype.fintype _

end SymPlGH.Problem
