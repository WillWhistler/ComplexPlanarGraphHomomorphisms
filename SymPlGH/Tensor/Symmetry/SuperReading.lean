module

public import SymPlGH.Decision.Spaces.Fibres.Statement

/-!
# Readings of word maps

Theorem 13.32, evaluating the columns. The extension of an ordinary fibre from words to
all objects uses only its reading of word maps: linear, injective, functorial, monoidal for the
Kronecker product, adjoint-preserving and reading the coherence maps as coordinate permutations
(`WordReading`). It does not use the symmetry, so the extension can be stated in a category with
two symmetries. Every ordinary fibre on words is such a reading (`OrdinaryWordFibre.toReading`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Tensor.Symmetry

open CategoryTheory MonoidalCategory
open SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Words OrderedCoordinateMatrix Word
open scoped Matrix Kronecker

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]

/-- **A reading of the maps between words in `D, D̄` as matrices.** -/
structure WordReading (d : MonoidalDagger C) (V : Bool → C) where
  /-- The number of coordinates of each letter. -/
  n : ℕ
  /-- The reading of word maps. -/
  map : ∀ {U U' : Word Bool}, (real V U ⟶ real V U') →ₗ[ℂ] Mat (fun _ => n) U U'
  injective : ∀ {U U' : Word Bool}, Function.Injective (map (U := U) (U' := U'))
  map_id : ∀ U : Word Bool, map (𝟙 (real V U)) = 1
  map_comp : ∀ {U U' U'' : Word Bool} (f : real V U ⟶ real V U') (g : real V U' ⟶ real V U''),
    map (f ≫ g) = map g * map f
  map_tensor : ∀ {U U' W W' : Word Bool} (f : real V U ⟶ real V U') (g : real V W ⟶ real V W'),
    map (U := .tensor U W) (U' := .tensor U' W') (f ⊗ₘ g) = map f ⊗ₖ map g
  map_adjoint : ∀ {U U' : Word Bool} (f : real V U ⟶ real V U'),
    map (d.adjoint f) = (map f)ᴴ
  map_assoc : ∀ U W X : Word Bool,
    map (U := .tensor (.tensor U W) X) (U' := .tensor U (.tensor W X))
        (α_ (real V U) (real V W) (real V X)).hom =
      ofEquiv (Equiv.prodAssoc (Index (fun _ => n) U) (Index (fun _ => n) W)
        (Index (fun _ => n) X))
  map_leftUnitor : ∀ U : Word Bool,
    map (U := .tensor .empty U) (U' := U) (λ_ (real V U)).hom =
      ofEquiv (Equiv.uniqueProd (Index (fun _ => n) U) Unit)
  map_rightUnitor : ∀ U : Word Bool,
    map (U := .tensor U .empty) (U' := U) (ρ_ (real V U)).hom =
      ofEquiv (Equiv.prodUnique (Index (fun _ => n) U) Unit)

/-- An ordinary fibre on words reads word maps. -/
def _root_.SymPlGH.Decision.Spaces.Fibres.OrdinaryWordFibre.toReading [SymmetricCategory C]
    {d : MonoidalDagger C} {V : Bool → C} {r : 𝟙_ C ⟶ V false ⊗ V true}
    {s : 𝟙_ C ⟶ V true ⊗ V false} {p : ℕ}
    (ω : Decision.Spaces.Fibres.OrdinaryWordFibre C d V r s p) : WordReading d V where
  n := ω.n
  map := ω.map
  injective := @fun _ _ => ω.injective
  map_id := ω.map_id
  map_comp := ω.map_comp
  map_tensor := ω.map_tensor
  map_adjoint := ω.map_adjoint
  map_assoc := ω.map_assoc
  map_leftUnitor := ω.map_leftUnitor
  map_rightUnitor := ω.map_rightUnitor

end SymPlGH.Tensor.Symmetry
