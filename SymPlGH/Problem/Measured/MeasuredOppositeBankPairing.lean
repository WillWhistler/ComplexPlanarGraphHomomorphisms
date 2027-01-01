module

public import SymPlGH.Problem.Body.BodyWordMateEvaluation
public import SymPlGH.Problem.Swept.SweptCellNamedPorts

/-!
# Pair the occupied incoming bank with the original directed caps

Each measured lead contributes its own opposite-directed pairing.
The exact whole-word pairing is transported along the comparison
with the occupied incoming handle.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.MultiGraph.BodyContour

open CategoryTheory MonoidalCategory ExactPairing SymPlGH.PhysicalPassage

variable {C A : Type*} [Category* C] [MonoidalCategory C] {host : Bool → C}
  (kind mate : A → C) (duality : ∀ p, ExactPairing (mate p) (kind p))
  (word : List A) {X : C} (compare : X ≅ oppositeTensorWord mate word)

/-- Transport the nested original cap and cup to the input
bank, with exactly the specified comparison of their cuts. -/
@[instance_reducible]
def oppositeWordPairingAt
    : ExactPairing X (tensorWord kind word) :=
  letI := oppositeWordPairing kind mate duality word
  exactPairingCongrLeft compare

end PlanarHom.MultiGraph.BodyContour

namespace PlanarHom.MultiGraph.PlaneDrawing

open BodyContour Kasteleyn PlanarityLRRealization
open CategoryTheory MonoidalCategory ExactPairing SymPlGH.PhysicalPassage

variable {C : Type*} [Category* C] [MonoidalCategory C] {X : C} {host : Bool → C}
  {Vertex Edge : Type} {G : MultiGraph Vertex Edge} {D : PlaneDrawing G} {H : Plane ≃ₜ Plane}
  (kind : Dart (Edge × Bool) → C) (passes : ∀ d, Passages host (kind d))
  (pairs : ∀ e : Edge × Bool, ∀ s : Bool, ExactPairing (kind (e,!s)) (kind (e,s)))
  (leftDual : List (D.SweptCutPort H))

local notation "Lead" => PlaneDrawing.SweptCutPort D H
local notation "atRim" => fun p : Lead => kind (Subtype.val p)
local notation "opposite" => fun p : Lead => kind (reversePerm _ (Subtype.val p))
local notation "alongRim" => fun p : Lead => passes (Subtype.val p)
local notation "againstRim" => fun p : Lead => passes (reversePerm _ (Subtype.val p))

variable (compare : X ≅ oppositeTensorWord (fun p : D.SweptCutPort H => kind (reversePerm _ p.val)) leftDual)

/-- Use each old rim dart with its actual reverse, retaining
the whole comparison of occupied coordinates. -/
@[instance_reducible]
def sweptRimInputPair : ExactPairing X (tensorWord atRim leftDual) :=
  oppositeWordPairingAt atRim opposite (fun p : Lead => pairs p.val.1 p.val.2) leftDual compare

end PlanarHom.MultiGraph.PlaneDrawing
