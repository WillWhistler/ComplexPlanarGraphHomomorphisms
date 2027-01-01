module

public import SymPlGH.Core.Native.NativeOwnerCouponCompletion
public import SymPlGH.Problem.Body.BodyCapComposite

/-!
# Open the cleared cap between the two host paths

The two measured sides form consecutive blocks in the cut word.
The incoming block is read against its genuine dual. Cutting it
open gives a natural map between the two old words with their
original order.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.MultiGraph.BodyContour

open CategoryTheory MonoidalCategory ExactPairing Kasteleyn
open SymPlGH.NativeOwner SymPlGH.PhysicalPassage

variable {A B C : Type} [DecidableEq A] [DecidableEq B]
  [Category* C] [MonoidalCategory C] {host : Bool → C}
  {W : C} (cap : BodyContour A B)
  (kind : Dart A ⊕ B → C)
  {right leftDual : List (Dart A ⊕ B)}
  (sides : cap.exteriorPorts = right ++ leftDual)
  [ExactPairing W (tensorWord kind leftDual)]

/-- Use the actual cap tensor, then bend the given incoming
word at its genuine evaluation. The output is the other
measured side of the same contour. -/
def openWhiteBigonCap (cleared : 𝟙_ C ⟶ tensorWord kind cap.exteriorPorts) :
    W ⟶ tensorWord kind right :=
  let separated := cleared ≫ eqToHom (congrArg (tensorWord kind) sides) ≫
    (tensorWordAppend kind right leftDual).hom
  (λ_ W).inv ≫ completeCoupon separated

/-- The naturality of the cleared cap passes to the open
map on exactly the two old words read by the contour. -/
theorem openWhiteBigonCap_natural
    (pass : ∀ a, Passages host (kind a)) (incoming : Passages host W)
    (cleared : 𝟙_ C ⟶ tensorWord kind cap.exteriorPorts)
    (naturality : Natural (unit host) (wordPassages kind pass cap.exteriorPorts) cleared)
    (evaluation : Natural (pair (wordPassages kind pass leftDual) incoming)
      (unit host) (ε_ W (tensorWord kind leftDual))) :
    Natural incoming (wordPassages kind pass right) (openWhiteBigonCap cap kind sides cleared) := by
  have separated := natural_comp naturality
    (natural_comp (tensorWord_eqToHom_natural kind pass sides)
      (tensorWordAppend_natural kind pass right leftDual))
  exact natural_comp (natural_inverse (λ_ W) (natural_leftUnitor incoming))
    (completeCoupon_natural _ separated evaluation)

end PlanarHom.MultiGraph.BodyContour
