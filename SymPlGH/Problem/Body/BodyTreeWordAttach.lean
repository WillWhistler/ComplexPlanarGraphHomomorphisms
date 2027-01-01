module

public import SymPlGH.Core.MixedMatrixBodyTreeAttach
public import SymPlGH.Core.MixedMatrixComponentInsertion

/-!
# Attach a rooted owner at its original position in the old word

The parent has a single specified connector. The child begins
with its dual and the other child ports replace the parent
connector in order. The cap and all block boundaries are explicit.
-/

@[expose] public section

namespace PlanarHom.MultiGraph.BodyContour

open CategoryTheory MonoidalCategory ExactPairing
open SymPlGH.NativeOwner SymPlGH.PhysicalPassage

variable {C T : Type*} [Category* C] [MonoidalCategory C] {host : Bool → C}

/-- Attach a child from its first port without changing either
surrounding segment of the parent word. -/
def attachRootedWord (kind : T → C) (front middle back : List T) (connector dual : T)
    [ExactPairing (kind dual) (kind connector)]
    (child : 𝟙_ C ⟶ tensorWord kind (dual :: middle)) :
    tensorWord kind (front ++ connector :: back) ⟶ tensorWord kind (front ++ (middle ++ back)) :=
  (tensorWordAppend kind front (connector :: back)).hom ≫
    attachRootedBranch child ≫
    tensorWord kind front ◁ (tensorWordAppend kind middle back).inv ≫
    (tensorWordAppend kind front (middle ++ back)).inv

/-- Attaching a rooted word is natural. -/
theorem attachRootedWord_natural (kind : T → C) (pass : ∀ p, Passages host (kind p))
    (front middle back : List T) (connector dual : T) [ExactPairing (kind dual) (kind connector)]
    (child : 𝟙_ C ⟶ tensorWord kind (dual :: middle))
    (childNatural : Natural (unit host) (wordPassages kind pass (dual :: middle)) child)
    (evaluation : Natural (pair (pass connector) (pass dual)) (unit host) (ε_ (kind dual) (kind connector))) :
    Natural (wordPassages kind pass (front ++ connector :: back))
      (wordPassages kind pass (front ++ (middle ++ back)))
      (attachRootedWord kind front middle back connector dual child) := by
  let L := wordPassages kind pass front
  let M := wordPassages kind pass middle
  let R := wordPassages kind pass back
  have arrange : Natural (pair L (pair M R)) (pair L (wordPassages kind pass (middle ++ back)))
      (tensorWord kind front ◁ (tensorWordAppend kind middle back).inv) := by
    simpa only [id_tensorHom] using natural_tensor (natural_id L)
      (natural_inverse (tensorWordAppend kind middle back) (tensorWordAppend_natural kind pass middle back))
  exact natural_comp (tensorWordAppend_natural kind pass front (connector :: back))
    (natural_comp (attachRootedBranch_natural L R (pass connector) (pass dual) M childNatural evaluation)
      (natural_comp arrange (natural_inverse (tensorWordAppend kind front (middle ++ back))
        (tensorWordAppend_natural kind pass front (middle ++ back)))))

end PlanarHom.MultiGraph.BodyContour

noncomputable section

namespace SymPlGH.MixedMatrixCategory

open CategoryTheory MonoidalCategory ExactPairing NativeOwner OrderedCoordinateMatrix
open PlanarHom.MultiGraph.BodyContour
open scoped Matrix Kronecker BigOperators

variable {V A T : Type} [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A]
    {F : MixedMatrixAlphabet V A}

local notation "C" => MixedMatrixCategory F
local notation "I[" X "]" => MixedMatrixWord.Index V A (MixedMatrixCategory.word X)

end SymPlGH.MixedMatrixCategory
