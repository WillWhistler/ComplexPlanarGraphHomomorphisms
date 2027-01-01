module

public import SymPlGH.Problem.CutSubdivisionCouponRows
public import SymPlGH.Problem.Measured.MeasuredRibbonCouponTable
public import SymPlGH.Problem.Swept.SweptNaturalCap

/-!
# Original coupons and identity states on the emitted cut drawing

An ordered cut and the midpoint subdivision keep the carrier of each
original directed edge. At an original vertex the coupon table reads
its old directed row. The inserted degree-two states are the cups of
those same carriers, in the directed order of their literal ports.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.MultiGraph.OrderedEdgeCuts

open Kasteleyn PlaneDrawing PlanarityLRRealization
open BodyContour CategoryTheory MonoidalCategory ExactPairing SymPlGH.PhysicalPassage

variable {V E : Type} {G : MultiGraph V E} (cuts : OrderedEdgeCuts E)
  {C : Type*} [Category* C] [MonoidalCategory C] {host : Bool → C}
  {kind : Dart E → C} {pass : ∀ a, Passages host (kind a)}

/-- Keep the direction and original edge of a literal subdivided flag. -/
def subdividedOriginalDart (d : Dart (cuts.Piece × Bool)) : Dart E := (d.1.1.1,d.2)

local notation "newKind" => kind ∘ cuts.subdividedOriginalDart
local notation "newPass" => fun a => pass (cuts.subdividedOriginalDart a)

variable (duality : ∀ e s, ExactPairing (kind (e,s)) (kind (e,!s)))
  (cups : ∀ e s, letI := duality e s
    Natural (unit host) (pair (pass (e,s)) (pass (e,!s))) (η_ (kind (e,s)) (kind (e,!s))))


section

variable [DecidableEq E] [DecidableEq cuts.Piece] {old : RotationRows G}

local notation "rotation" => MultiGraph.subdivideRows (cuts.graph G) (cuts.inheritedRows old)

end

/-- Every subdivided half-edge pairs the same directed carriers
as the original occurrence. -/
abbrev ribbonPairingsSubdivided (e : cuts.Piece × Bool) (s : Bool) :
    ExactPairing ((newKind) (e,!s)) ((newKind) (e,s)) := by
  cases s
  · exact duality e.1.1 true
  · exact duality e.1.1 false

variable (evaluations : ∀ e s, letI := duality e s
  Natural (pair (pass (e,!s)) (pass (e,s))) (unit host) (ε_ (kind (e,s)) (kind (e,!s))))

end PlanarHom.MultiGraph.OrderedEdgeCuts
