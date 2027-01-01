module

public import SymPlGH.Literature.CompactOpeningDaggerPositivity

/-!
# Transported duals and the double adjoint

The tensor and unit comparison maps transport the snake equations.
Reversing a dual pair by the adjoint identifies the double dual with
the original sector. The snake equations cancel the two bends.
-/

@[expose] public section

namespace SymPlGH.CompactOpening

open CategoryTheory MonoidalCategory
open Functor.LaxMonoidal (ε μ)
open Functor.OplaxMonoidal (η δ)

universe uS vS uC vC

variable {S : Type uS} [Category.{vS} S] [MonoidalCategory S]
variable {C : Type uC} [Category.{vC} C] [MonoidalCategory C]
variable {I : S ⥤ C} [I.Monoidal]

/-- Strong monoidal transport of the actual evaluation and coevaluation. -/
@[instance_reducible]
def transportedExactPairing (A B : S) [ExactPairing A B] : ExactPairing (I.obj A) (I.obj B) where
  coevaluation' := transportedCup (η_ A B)
  evaluation' := transportedCap (ε_ A B)
  coevaluation_evaluation' := by
    have h := congrArg (fun k : I.obj (B ⊗ 𝟙_ S) ⟶ I.obj (𝟙_ S ⊗ B) =>
        (I.obj B ◁ ε I) ≫ μ I B (𝟙_ S) ≫ k ≫ δ I (𝟙_ S) B ≫ (η I ▷ I.obj B))
      (congrArg I.map (ExactPairing.coevaluation_evaluation A B))
    simpa only [transportedCup, transportedCap, Functor.map_comp, Functor.Monoidal.map_associator_inv,
      Functor.Monoidal.map_whiskerLeft, Functor.Monoidal.map_whiskerRight, Functor.Monoidal.map_rightUnitor,
      Functor.Monoidal.map_leftUnitor_inv, whiskerLeft_comp, comp_whiskerRight, Category.assoc, Category.comp_id,
      Functor.Monoidal.μ_δ_assoc, Functor.Monoidal.whiskerRight_μ_δ_assoc,
      Functor.Monoidal.whiskerLeft_μ_δ_assoc, Functor.Monoidal.whiskerRight_ε_η,
      Functor.Monoidal.whiskerLeft_ε_η_assoc] using h
  evaluation_coevaluation' := by
    have h := congrArg (fun k : I.obj (𝟙_ S ⊗ A) ⟶ I.obj (A ⊗ 𝟙_ S) =>
        (ε I ▷ I.obj A) ≫ μ I (𝟙_ S) A ≫ k ≫ δ I A (𝟙_ S) ≫ I.obj A ◁ η I)
      (congrArg I.map (ExactPairing.evaluation_coevaluation A B))
    simpa only [transportedCup, transportedCap, Functor.map_comp, Functor.Monoidal.map_associator,
      Functor.Monoidal.map_whiskerLeft, Functor.Monoidal.map_whiskerRight, Functor.Monoidal.map_leftUnitor,
      Functor.Monoidal.map_rightUnitor_inv, whiskerLeft_comp, comp_whiskerRight, Category.assoc, Category.comp_id,
      Functor.Monoidal.μ_δ_assoc, Functor.Monoidal.whiskerRight_μ_δ_assoc,
      Functor.Monoidal.whiskerLeft_μ_δ_assoc, Functor.Monoidal.whiskerLeft_ε_η,
      Functor.Monoidal.whiskerRight_ε_η_assoc] using h

variable [Preadditive C] [Linear ℂ C] (d : MonoidalDagger C)

theorem CompactOpeningDaggerDuality.adjoint_associator_inv (X Y Z : C) : d.adjoint (α_ X Y Z).inv = (α_ X Y Z).hom := by
  rw [← d.adjoint_associator, d.adjoint_adjoint]
open CompactOpeningDaggerDuality

theorem CompactOpeningDaggerDuality.adjoint_leftUnitor_inv (X : C) : d.adjoint (λ_ X).inv = (λ_ X).hom := by
  rw [← d.adjoint_leftUnitor, d.adjoint_adjoint]

theorem CompactOpeningDaggerDuality.adjoint_rightUnitor_inv (X : C) : d.adjoint (ρ_ X).inv = (ρ_ X).hom := by
  rw [← d.adjoint_rightUnitor, d.adjoint_adjoint]

/-- Taking the adjoints of the evaluation and coevaluation reverses an exact pairing. -/
@[instance_reducible]
def adjointExactPairing (X Y : C) [ExactPairing X Y] : ExactPairing Y X where
  coevaluation' := d.adjoint (ε_ X Y)
  evaluation' := d.adjoint (η_ X Y)
  coevaluation_evaluation' := by
    have h := congrArg (fun f => d.adjoint f) (ExactPairing.evaluation_coevaluation X Y)
    simpa only [d.adjoint_comp, d.adjoint_whiskerLeft, d.adjoint_whiskerRight, d.adjoint_associator,
      d.adjoint_leftUnitor, adjoint_rightUnitor_inv d, Category.assoc] using h
  evaluation_coevaluation' := by
    have h := congrArg (fun f => d.adjoint f) (ExactPairing.coevaluation_evaluation X Y)
    simpa only [d.adjoint_comp, d.adjoint_whiskerLeft, d.adjoint_whiskerRight, adjoint_associator_inv d,
      adjoint_leftUnitor_inv d, d.adjoint_rightUnitor, Category.assoc] using h

variable [Preadditive S] [Linear ℂ S] [RightRigidCategory S] (dS : MonoidalDagger S)

/-- The right dual of the right dual, compared with the adjoint pairing. -/
def adjointDoubleDualIso (A : S) : A ≅ (Aᘁ)ᘁ :=
  rightDualIso (adjointExactPairing dS A (Aᘁ)) HasRightDual.exact

private theorem double_dual_evaluation (A : S) :
    (adjointDoubleDualIso dS A).hom ▷ (Aᘁ) ≫ ε_ (Aᘁ) ((Aᘁ)ᘁ) =
      dS.adjoint (η_ A (Aᘁ)) := by
  refine (@rightAdjointMate_comp_evaluation S _ _ (Aᘁ) (Aᘁ) (RightRigidCategory.rightDual (Aᘁ))
    { rightDual := A, exact := adjointExactPairing dS A (Aᘁ) } (𝟙 _)).trans ?_
  change A ◁ 𝟙 (Aᘁ) ≫ dS.adjoint (η_ A (Aᘁ)) = _
  rw [whiskerLeft_id, Category.id_comp]

variable [MonoidalPreadditive C] [MonoidalLinear ℂ C]
  {F : S ⥤ ModuleCat.{0} ℂ} {X Y : C}
variable (V : ConjugateFibre F dS.toComplexDagger)
  (preserves : ∀ {A B : S} (f : A ⟶ B), d.adjoint (I.map f) = I.map (dS.adjoint f))
  (tensorUnitary : ∀ B A, d.adjoint (δ I B A) = μ I B A)
  (unitUnitary : d.adjoint (ε I) = η I)

include preserves tensorUnitary unitUnitary in
omit [RightRigidCategory S] [MonoidalPreadditive C] [MonoidalLinear ℂ C] in
private theorem adjoint_transportedCup {A B : S} (cup : 𝟙_ S ⟶ A ⊗ B) :
    d.adjoint (transportedCup (I := I) cup) = transportedCap (dS.adjoint cup) := by
  simp only [transportedCup, transportedCap, d.adjoint_comp, tensorUnitary, unitUnitary, preserves, Category.assoc]

include preserves tensorUnitary unitUnitary in
/-- The descended adjoint is involutive when double conjugation of
fibre vectors is the comparison induced by the adjoint dual pairing. -/
theorem openedAdjoint_adjoint
    (doubleVector : ∀ (A : S) (x : F.obj A),
      V.conjugate (Aᘁ) (V.conjugate A x) = F.map (adjointDoubleDualIso dS A).hom x)
    (f : Hom I F X Y) :
    openedAdjoint d V preserves (openedAdjoint d V preserves f) = f := by
  induction f using hom_induction with
  | zero => simp
  | add f g hf hg => simp only [map_add, hf, hg]
  | pure A s x =>
    let : ExactPairing (I.obj A) (I.obj (Aᘁ)) := transportedExactPairing A (Aᘁ)
    let : ExactPairing (I.obj (Aᘁ)) (I.obj A) := adjointExactPairing d (I.obj A) (I.obj (Aᘁ))
    have eval : (I.map (adjointDoubleDualIso dS A).hom ▷ I.obj (Aᘁ)) ≫
        transportedCap (ε_ (Aᘁ) ((Aᘁ)ᘁ)) = ε_ (I.obj (Aᘁ)) (I.obj A) := by
      change _ = d.adjoint (transportedCup (I := I) (η_ A (Aᘁ)))
      rw [adjoint_transportedCup d dS preserves tensorUnitary unitUnitary]
      simp only [transportedCap, Functor.LaxMonoidal.μ_natural_left_assoc, ← I.map_comp_assoc, double_dual_evaluation]
    have bend : d.adjoint (capCoefficient (ε_ A (Aᘁ)) (d.adjoint s)) =
        tensorLeftHomEquiv X (I.obj (Aᘁ)) (I.obj A) Y s := by
      change _ = (λ_ X).inv ≫ d.adjoint (transportedCap (I := I) (ε_ A (Aᘁ))) ▷ X ≫
        (α_ (I.obj (Aᘁ)) (I.obj A) X).hom ≫ I.obj (Aᘁ) ◁ s
      simp only [capCoefficient, d.adjoint_comp, d.adjoint_leftUnitor, d.adjoint_whiskerLeft,
        d.adjoint_whiskerRight, adjoint_associator_inv d, d.adjoint_adjoint, Category.assoc]
    rw [openedAdjoint_of, openedAdjoint_of, doubleVector, ← of_balance (adjointDoubleDualIso dS A).hom,
      precompose_capCoefficient, eval, bend]
    change of A ((tensorLeftHomEquiv X (I.obj (Aᘁ)) (I.obj A) Y).symm
      (tensorLeftHomEquiv X (I.obj (Aᘁ)) (I.obj A) Y s)) x = _
    rw [Equiv.symm_apply_apply]

end SymPlGH.CompactOpening
