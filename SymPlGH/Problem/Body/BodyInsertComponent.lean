module

public import SymPlGH.Problem.Body.BodyCapWordAction

/-!
# Insert a completed old component at its boundary gap

The two surrounding old words keep their order. The component
enters from the tensor unit at the specified gap. Its supplied
passage squares are preserved by the insertion.
-/

@[expose] public section

namespace PlanarHom.MultiGraph.BodyContour

open CategoryTheory MonoidalCategory
open SymPlGH.PhysicalPassage

variable {C P : Type*} [Category* C] [MonoidalCategory C] {host : Bool → C}

/-- Insert a completed component at its gap in a tensor word. -/
def insertComponentWord (kind : P → C) (front block back : List P)
    (value : 𝟙_ C ⟶ tensorWord kind block) :
    tensorWord kind (front ++ back) ⟶ tensorWord kind (front ++ block ++ back) :=
  (tensorWordAppend kind front back).hom ≫
    tensorWord kind front ◁ ((λ_ (tensorWord kind back)).inv ≫
      (value ▷ tensorWord kind back) ≫ (tensorWordAppend kind block back).inv) ≫
    (tensorWordAppend kind front (block ++ back)).inv ≫
    eqToHom (congrArg (tensorWord kind) (List.append_assoc front block back).symm)

/-- Inserting a component word is natural. -/
theorem insertComponentWord_natural (kind : P → C) (pass : ∀ p, Passages host (kind p))
    (front block back : List P) {value : 𝟙_ C ⟶ tensorWord kind block}
    (natural : Natural (unit host) (wordPassages kind pass block) value) :
    Natural (wordPassages kind pass (front ++ back))
      (wordPassages kind pass (front ++ block ++ back))
      (insertComponentWord kind front block back value) := by
  let l := wordPassages kind pass front
  let b := wordPassages kind pass block
  let r := wordPassages kind pass back
  have add : Natural (pair (unit host) r) (pair b r) (value ▷ tensorWord kind back) := by
    simpa only [tensorHom_id] using natural_tensor natural (natural_id r)
  have inner : Natural r (wordPassages kind pass (block ++ back))
      ((λ_ (tensorWord kind back)).inv ≫ (value ▷ tensorWord kind back) ≫
        (tensorWordAppend kind block back).inv) :=
    natural_comp (natural_inverse (λ_ _) (natural_leftUnitor r))
      (natural_comp add (natural_inverse (tensorWordAppend kind block back)
        (tensorWordAppend_natural kind pass block back)))
  have slot : Natural (pair l r) (pair l (wordPassages kind pass (block ++ back)))
      (tensorWord kind front ◁ ((λ_ (tensorWord kind back)).inv ≫
        (value ▷ tensorWord kind back) ≫ (tensorWordAppend kind block back).inv)) := by
    simpa only [id_tensorHom] using natural_tensor (natural_id l) inner
  exact natural_comp (tensorWordAppend_natural kind pass front back)
    (natural_comp slot (natural_comp
      (natural_inverse (tensorWordAppend kind front (block ++ back))
        (tensorWordAppend_natural kind pass front (block ++ back)))
      (tensorWord_eqToHom_natural kind pass (List.append_assoc front block back).symm)))

end PlanarHom.MultiGraph.BodyContour
