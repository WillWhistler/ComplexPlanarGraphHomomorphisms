module

public import SymPlGH.Core.Native.NativeOwnerAdjacentCap
public import SymPlGH.Problem.Body.BodyContourCapSchedule

/-!
# Interpret a measured contour as an ordered tensor

An adjacent cap acts on the two adjacent types with their genuine
pairing. Rebracketing and the two physical passage squares retain
all surviving positions in their original order.
-/

@[expose] public section

namespace PlanarHom.MultiGraph.BodyContour

open CategoryTheory MonoidalCategory ExactPairing
open SymPlGH.NativeOwner SymPlGH.PhysicalPassage

variable {C T : Type*} [Category* C] [MonoidalCategory C] {host : Bool → C}

/-- The tensor denoted by the given literal port word. -/
def tensorWord (kind : T → C) : List T → C
  | [] => 𝟙_ C
  | a :: word => kind a ⊗ tensorWord kind word

/-- The two passages along that word, in its exact port order. -/
def wordPassages (kind : T → C) (pass : ∀ a, Passages host (kind a)) :
    ∀ word : List T, Passages host (tensorWord kind word)
  | [] => unit host
  | a :: word => pair (pass a) (wordPassages kind pass word)

/-- The tensor word of a concatenation is the tensor product of the tensor words. -/
def tensorWordAppend (kind : T → C) (front back : List T) :
    tensorWord kind (front ++ back) ≅ tensorWord kind front ⊗ tensorWord kind back :=
  match front with
  | [] => (λ_ (tensorWord kind back)).symm
  | a :: rest =>
    ((Iso.refl (kind a)) ⊗ᵢ tensorWordAppend kind rest back) ≪≫
      (α_ (kind a) (tensorWord kind rest) (tensorWord kind back)).symm

/-- The comparison of the tensor word of a concatenation with the tensor of the words is natural
    for the passages. -/
theorem tensorWordAppend_natural (kind : T → C) (pass : ∀ a, Passages host (kind a))
    (front back : List T) :
    Natural (wordPassages kind pass (front ++ back))
      (pair (wordPassages kind pass front) (wordPassages kind pass back))
      (tensorWordAppend kind front back).hom := by
  induction front with
  | nil => exact natural_inverse (λ_ _) (natural_leftUnitor (wordPassages kind pass back))
  | cons a front earlier =>
    change Natural (pair (pass a) (wordPassages kind pass (front ++ back)))
      (pair (pair (pass a) (wordPassages kind pass front)) (wordPassages kind pass back))
      ((𝟙 (kind a) ⊗ₘ (tensorWordAppend kind front back).hom) ≫ (α_ _ _ _).inv)
    exact natural_comp (natural_tensor (natural_id (pass a)) earlier)
      (natural_inverse (α_ _ _ _) (natural_associator (pass a)
        (wordPassages kind pass front) (wordPassages kind pass back)))

/-- Transport along an equality of words is natural for the passages. -/
theorem tensorWord_eqToHom_natural (kind : T → C) (pass : ∀ a, Passages host (kind a))
    {before after : List T} (read : before = after) :
    Natural (wordPassages kind pass before) (wordPassages kind pass after)
      (eqToHom (congrArg (tensorWord kind) read)) := by
  subst after
  simpa only [eqToHom_refl] using natural_id (wordPassages kind pass before)

/-- Close one actual adjacent pair. The two whole surrounding
blocks are never interchanged. -/
def capAdjacentWord (kind : T → C) (front back : List T) (dual primal : T)
    [ExactPairing (kind primal) (kind dual)] :
    tensorWord kind (front ++ dual :: primal :: back) ⟶ tensorWord kind (front ++ back) :=
  (tensorWordAppend kind front (dual :: primal :: back)).hom ≫
    adjacentCap ≫ (tensorWordAppend kind front back).inv

/-- Capping an adjacent pair of a word is natural. -/
theorem capAdjacentWord_natural (kind : T → C) (pass : ∀ a, Passages host (kind a))
    (front back : List T) (dual primal : T) [ExactPairing (kind primal) (kind dual)]
    (cap : Natural (pair (pass dual) (pass primal)) (unit host) (ε_ (kind primal) (kind dual))) :
    Natural (wordPassages kind pass (front ++ dual :: primal :: back))
      (wordPassages kind pass (front ++ back)) (capAdjacentWord kind front back dual primal) :=
  natural_comp (tensorWordAppend_natural kind pass front (dual :: primal :: back))
    (natural_comp (adjacentCap_natural (wordPassages kind pass front)
      (wordPassages kind pass back) (pass primal) (pass dual) cap)
      (natural_inverse (tensorWordAppend kind front back) (tensorWordAppend_natural kind pass front back)))

end PlanarHom.MultiGraph.BodyContour
