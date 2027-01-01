module

public import SymPlGH.Evaluation.Symmetric.StructuralPaletteClosed

/-!
# The structural pointed palette at the symmetry inputs of the even unitary coordinates

See Lemma 17.16 and Theorem 13.32. The symmetry inputs that `exists_structuralPointedPalette` takes
from the even unitary
coordinates keep their faithful fibre and its three coordinate identities: the same inputs carry
the unitary coordinates of the even fibre and the structural pointed palette of the completed
second opening (`exists_coordinates_structuralPointedPalette`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Symmetric

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.CompactOpening SymPlGH.NeutralReconstruction
open Functor.LaxMonoidal (ε)
open Functor.OplaxMonoidal (η)
open scoped Matrix

universe u v w

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C] [Preadditive C]
  [Linear ℂ C] [MonoidalPreadditive C] [MonoidalLinear ℂ C] [LeftRigidCategory C]
  [IsIdempotentComplete C]
variable {Γ : Type w} [CommGroup Γ] [Fintype Γ] {D : GradeProjectors C Γ}
  {T : D.toStructuralGrading.Balanced}
  {monodromy : ∀ X Y : C, (β_ X Y).hom ≫ (β_ Y X).hom =
    ∑ a, ∑ b, T.phase a b • ((D.projection a).app X ⊗ₘ (D.projection b).app Y)}

/-- **The structural pointed palette at the symmetry inputs of the even unitary coordinates**
(for Lemma 17.16): the symmetry inputs of the even unitary coordinates,
with their faithful fibre and its three coordinate identities, carry the structural pointed palette of
the completed second opening, given the square of the twist on neutral objects and live grades. -/
theorem exists_coordinates_structuralPointedPalette (d : MonoidalDagger C)
    (h : Tensor.Symmetry.EvenUnitaryCoordinates D T monodromy d)
    (sourceSquare : ∀ X, D.Homogeneous X 1 → T.twist.app X ≫ T.twist.app X = 𝟙 X)
    (support : ∀ g, ∃ X, D.Homogeneous X g ∧ 𝟙 X ≠ 0) :
    ∃ S : SymmetryInput D T monodromy,
      S.fib.Faithful ∧
      (∀ {X Y : D.Even T} (f : X ⟶ Y),
        physicalMapRead S.fib (S.basis Y) (S.basis X) ((D.evenDagger T d).adjoint f) =
          (physicalMapRead S.fib (S.basis X) (S.basis Y) f)ᴴ) ∧
      (∀ X Y, (tensoratorMatrix S.fib S.basis X Y)ᴴ * tensoratorMatrix S.fib S.basis X Y = 1) ∧
      (∀ v : S.fib.obj (𝟙_ (D.Even T)), (η S.fib v : ℂ) =
        star ((S.basis (𝟙_ (D.Even T))).equivFun (ε S.fib (1 : ℂ))) ⬝ᵥ
          (S.basis (𝟙_ (D.Even T))).equivFun v) ∧
      StructuralPointedPalette S := by
  obtain ⟨S, faithful, adjoint, tensor, unit, incl, semisimple⟩ := h
  let _ : MonoidalCategory (Opened (centralImage (GradeProjectors.evenCenter D T)) S.fib) :=
    monoidalOpened (GradeProjectors.evenCenter D T) S.fib
  let _ : MonoidalPreadditive (Opened (centralImage (GradeProjectors.evenCenter D T)) S.fib) :=
    monoidal_opened_preadditive (GradeProjectors.evenCenter D T) S.fib
  exact ⟨S, faithful, adjoint, tensor, unit, structural_finitePointedPalette S
    (P := Opened (centralImage (GradeProjectors.evenCenter D T)) S.fib) incl sourceSquare support semisimple
    (𝟭 _) (fun W => ⟨W, 𝟙 W, 𝟙 W, Category.id_comp _⟩)⟩

end SymPlGH.Evaluation.Symmetric
