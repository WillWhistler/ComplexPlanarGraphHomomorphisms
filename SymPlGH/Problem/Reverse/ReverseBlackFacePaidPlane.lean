module

public import SymPlGH.Problem.Reverse.ReverseFaceNumberedValue

/-!
# The pure block query on the original ordered source boundary

The exterior witnesses come from the same measured drawing. The pure
query uses every selected black-face triangle and every actual paid
sleeve. Arbitrary old unary weights are carried at the old row sites.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Bridge.RotationWheel.MeasuredPlaneDrawing

open SymPlGH SymPlGH.ProjectingSpider SymPlGH.TwoSorted Matrix
open PlanarHom PlanarHom.MultiGraph PlanarHom.MultiGraph.Kasteleyn PlanarHom.PlanarityLRRealization
open scoped Classical BigOperators

variable {V E : Type} [Fintype V] [Fintype E] {G : MultiGraph V E}
    [DecidableEq (Dart E)] {R : RotationRows G}

local notation "face" => R.rotation * reversePerm E

end SymPlGH.Bridge.RotationWheel.MeasuredPlaneDrawing
