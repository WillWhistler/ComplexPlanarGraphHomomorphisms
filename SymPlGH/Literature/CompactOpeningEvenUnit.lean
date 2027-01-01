module

public import SymPlGH.Literature.CompactOpeningEvenOrthogonalSectors

/-!
# The unit and the braid of the full even category

The scalar-simple unit stays scalar-simple in the full even neutral category
(`evenUnit_scalarSimple`), and the even braid is unitary for the inherited dagger
(`evenBraiding_adjoint`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CompactOpening.GradeProjectors

open CategoryTheory Limits MonoidalCategory

universe u v w

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] [LeftRigidCategory C] [IsIdempotentComplete C] [HasFiniteBiproducts C]
  {Γ : Type w} [CommGroup Γ] [Fintype Γ] (G : GradeProjectors C Γ) (T : G.toStructuralGrading.Balanced)

local notation "E" => G.Even T

omit [HasFiniteBiproducts C] in
/-- The scalar-simple unit remains scalar-simple in the full even category. -/
theorem evenUnit_scalarSimple (unit : ScalarSimple (𝟙_ C)) : ScalarSimple (𝟙_ E) := by
  let I := (G.evenProperty T).ι
  refine ⟨fun h => unit.id_ne_zero ((I.map_id _).symm.trans ((congrArg I.map h).trans (I.map_zero _ _))), ?_⟩
  intro f
  obtain ⟨c, eq⟩ := unit.scalar (I.map f)
  exact ⟨c, I.map_injective (by rw [I.map_smul, I.map_id]; exact eq)⟩

omit [HasFiniteBiproducts C] in
/-- The adjoint of the even braid is inherited from the source braid. -/
theorem evenBraiding_adjoint (d : MonoidalDagger C)
    (unitary : ∀ X Y : C, d.adjoint (β_ X Y).hom = (β_ X Y).inv) (X Y : E) :
    (G.evenDagger T d).adjoint (β_ X Y).hom = (β_ X Y).inv :=
  (G.evenProperty T).ι.map_injective (unitary X.obj Y.obj)

end SymPlGH.CompactOpening.GradeProjectors
