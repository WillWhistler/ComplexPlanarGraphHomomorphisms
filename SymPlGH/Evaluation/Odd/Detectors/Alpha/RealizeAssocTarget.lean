module

public import SymPlGH.Evaluation.Odd.Detectors.Alpha.RealizedCoherence

/-!
# The realization of a map followed by the inverse associator

The realization of a map followed by the inverse associator of its target is the realization of the map followed by
the comparison of the realization words of `U (V W)` and `(U V) W` through the append isomorphisms
(`Realized.realize_comp_associator_inv`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Detectors.Alpha

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Detectors.LiftDagger

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C} {act : ActualClass d}

namespace Realized

variable {D : ChainData d act} {L : Type} (A : Realized D L)

/-- **The realization of a map followed by the inverse associator** is the realization of the map followed by the
comparison of the realization words of `U (V W)` and `(U V) W`. -/
theorem realize_comp_associator_inv {Z U V W : FreeMonoidalCategory L}
    (g : aread A.obj Z ⟶ aread A.obj (U.tensor (V.tensor W))) :
    A.realize (V := (U.tensor V).tensor W) (g ≫ (α_ (aread A.obj U) (aread A.obj V) (aread A.obj W)).inv) =
      A.realize g ≫ (D.appendIso (A.rword U) (A.rword V ++ A.rword W)).hom ≫
        (D.wordObj (A.rword U) ◁ (D.appendIso (A.rword V) (A.rword W)).hom) ≫ (α_ _ _ _).inv ≫
          ((D.appendIso (A.rword U) (A.rword V)).inv ▷ D.wordObj (A.rword W)) ≫
            (D.appendIso (A.rword U ++ A.rword V) (A.rword W)).inv := by
  have key : (α_ (aread A.obj U) (aread A.obj V) (aread A.obj W)).inv ≫ A.rincl ((U.tensor V).tensor W) =
      A.rincl (U.tensor (V.tensor W)) ≫ (D.appendIso (A.rword U) (A.rword V ++ A.rword W)).hom ≫
        (D.wordObj (A.rword U) ◁ (D.appendIso (A.rword V) (A.rword W)).hom) ≫ (α_ _ _ _).inv ≫
          ((D.appendIso (A.rword U) (A.rword V)).inv ▷ D.wordObj (A.rword W)) ≫
            (D.appendIso (A.rword U ++ A.rword V) (A.rword W)).inv := by
    show (α_ (aread A.obj U) (aread A.obj V) (aread A.obj W)).inv ≫
        ((((A.rincl U ⊗ₘ A.rincl V) ≫ (D.appendIso _ _).inv) ⊗ₘ A.rincl W) ≫ (D.appendIso _ _).inv) =
      ((A.rincl U ⊗ₘ ((A.rincl V ⊗ₘ A.rincl W) ≫ (D.appendIso _ _).inv)) ≫ (D.appendIso _ _).inv) ≫
        (D.appendIso (A.rword U) (A.rword V ++ A.rword W)).hom ≫
          (D.wordObj (A.rword U) ◁ (D.appendIso (A.rword V) (A.rword W)).hom) ≫ (α_ _ _ _).inv ≫
            ((D.appendIso (A.rword U) (A.rword V)).inv ▷ D.wordObj (A.rword W)) ≫
              (D.appendIso (A.rword U ++ A.rword V) (A.rword W)).inv
    rw [Category.assoc, Iso.inv_hom_id_assoc, ← MonoidalCategory.id_tensorHom, tensorHom_comp_tensorHom_assoc,
      Category.comp_id, Category.assoc, Iso.inv_hom_id, Category.comp_id, associator_inv_naturality_assoc,
      ← MonoidalCategory.tensorHom_id, tensorHom_comp_tensorHom_assoc, Category.comp_id]
  unfold realize
  simp only [Category.assoc]
  exact congrArg (d.adjoint (A.rincl Z) ≫ ·) ((Category.assoc g _ _).trans (congrArg (g ≫ ·) key))

end Realized

end SymPlGH.Evaluation.Odd.Detectors.Alpha
