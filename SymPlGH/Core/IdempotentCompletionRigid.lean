module

public import SymPlGH.Core.IdempotentCompletionMonoidal
public import Mathlib.CategoryTheory.Monoidal.Rigid.Braided
public import Mathlib.Tactic.ApplyFun

/-!
# Pairings on idempotent corners

If two idempotents are mates for an exact pairing, the cup and
cap restrict to their two images. The restricted snakes follow
by sliding the idempotents along the cup and cap.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.IdempotentCompletion

open CategoryTheory CategoryTheory.Idempotents CategoryTheory.ExactPairing MonoidalCategory

variable {C : Type*} [Category C] [MonoidalCategory C]

theorem projected_right_snake {A B : C} [ExactPairing A B]
    (q : B ⟶ B) (idem : q ≫ q = q) :
    (q ⊗ₘ (η_ A B ≫ A ◁ q)) ≫ (α_ B A B).inv ≫ ((q ▷ A ≫ ε_ A B) ⊗ₘ q) =
      (q ⊗ₘ 𝟙 (𝟙_ C)) ≫ (ρ_ B).hom ≫ (λ_ B).inv := by
  rw [tensorHom_def q, tensorHom_def (q ▷ A ≫ ε_ A B)]
  simp only [whiskerLeft_comp, comp_whiskerRight, Category.assoc]
  rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc (q ▷ A) q,
    whisker_exchange_assoc (ε_ A B) q, ← associator_inv_naturality_left_assoc,
    whisker_exchange_assoc q (η_ A B), ← comp_whiskerRight_assoc, idem, ← whiskerLeft_comp, idem]
  rw [coevaluation_evaluation_assoc, ← leftUnitor_inv_naturality, rightUnitor_naturality_assoc,
    ← Category.assoc q q, idem, tensorHom_id]
  exact (rightUnitor_naturality_assoc q (λ_ B).inv).symm

theorem projected_left_snake {A B : C} [ExactPairing A B]
    (p : A ⟶ A) (idem : p ≫ p = p) :
    ((η_ A B ≫ p ▷ B) ⊗ₘ p) ≫ (α_ A B A).hom ≫ (p ⊗ₘ (B ◁ p ≫ ε_ A B)) =
      (𝟙 (𝟙_ C) ⊗ₘ p) ≫ (λ_ A).hom ≫ (ρ_ A).inv := by
  rw [tensorHom_def' (η_ A B ≫ p ▷ B), tensorHom_def' p]
  simp only [whiskerLeft_comp, comp_whiskerRight, Category.assoc]
  rw [associator_naturality_left_assoc, ← whisker_exchange_assoc p (B ◁ p),
    ← whisker_exchange_assoc p (ε_ A B), ← associator_naturality_right_assoc,
    ← whisker_exchange_assoc (η_ A B) p, ← whiskerLeft_comp_assoc, idem,
    ← comp_whiskerRight, idem]
  rw [evaluation_coevaluation_assoc, ← rightUnitor_inv_naturality, leftUnitor_naturality_assoc,
    ← Category.assoc p p, idem, id_tensorHom]
  exact (leftUnitor_naturality_assoc p (ρ_ A).inv).symm

def IdempotentCompletionRigid.projectedCup (X Y : Karoubi C) [ExactPairing X.X Y.X] :
    tensorUnit ⟶ tensorObj X Y :=
  cornerHom (η_ X.X Y.X ≫ (X.p ⊗ₘ Y.p)) (by
    change 𝟙 _ ≫ (η_ X.X Y.X ≫ (X.p ⊗ₘ Y.p)) =
      (η_ X.X Y.X ≫ (X.p ⊗ₘ Y.p)) ≫ (X.p ⊗ₘ Y.p)
    rw [Category.id_comp, Category.assoc, tensorHom_comp_tensorHom, X.idem, Y.idem])
open IdempotentCompletionRigid

def projectedCap (X Y : Karoubi C) [ExactPairing X.X Y.X] :
    tensorObj Y X ⟶ tensorUnit :=
  cornerHom ((Y.p ⊗ₘ X.p) ≫ ε_ X.X Y.X) (by
    change (Y.p ⊗ₘ X.p) ≫ (Y.p ⊗ₘ X.p) ≫ ε_ X.X Y.X =
      ((Y.p ⊗ₘ X.p) ≫ ε_ X.X Y.X) ≫ 𝟙 _
    rw [Category.comp_id, ← Category.assoc, tensorHom_comp_tensorHom, Y.idem, X.idem])

variable {X Y : Karoubi C} [ExactPairing X.X Y.X]

theorem projectedCup_left
    (slide : η_ X.X Y.X ≫ X.X ◁ Y.p = η_ X.X Y.X ≫ X.p ▷ Y.X) :
    (projectedCup X Y).f = η_ X.X Y.X ≫ X.p ▷ Y.X := by
  change 𝟙 _ ≫ η_ X.X Y.X ≫ (X.p ⊗ₘ Y.p) = _
  rw [Category.id_comp, tensorHom_def', ← Category.assoc, slide, Category.assoc,
    ← comp_whiskerRight, X.idem]

theorem projectedCup_right
    (slide : η_ X.X Y.X ≫ X.X ◁ Y.p = η_ X.X Y.X ≫ X.p ▷ Y.X) :
    (projectedCup X Y).f = η_ X.X Y.X ≫ X.X ◁ Y.p :=
  (projectedCup_left slide).trans slide.symm

theorem projectedCap_left
    (slide : Y.p ▷ X.X ≫ ε_ X.X Y.X = Y.X ◁ X.p ≫ ε_ X.X Y.X) :
    (projectedCap X Y).f = Y.p ▷ X.X ≫ ε_ X.X Y.X := by
  change (Y.p ⊗ₘ X.p) ≫ (Y.p ⊗ₘ X.p) ≫ ε_ X.X Y.X = _
  rw [← Category.assoc, tensorHom_comp_tensorHom, Y.idem, X.idem, tensorHom_def,
    Category.assoc, ← slide, ← Category.assoc, ← comp_whiskerRight, Y.idem]

theorem projectedCap_right
    (slide : Y.p ▷ X.X ≫ ε_ X.X Y.X = Y.X ◁ X.p ≫ ε_ X.X Y.X) :
    (projectedCap X Y).f = Y.X ◁ X.p ≫ ε_ X.X Y.X :=
  (projectedCap_left slide).trans slide

/-- Restrict the base exact pairing to two compatible idempotent corners. -/
@[instance_reducible]
def exactPairing
    (cupSlide : η_ X.X Y.X ≫ X.X ◁ Y.p = η_ X.X Y.X ≫ X.p ▷ Y.X)
    (capSlide : Y.p ▷ X.X ≫ ε_ X.X Y.X = Y.X ◁ X.p ≫ ε_ X.X Y.X) :
    letI := monoidal (C := C)
    ExactPairing X Y :=
  letI := monoidal (C := C)
  { coevaluation' := projectedCup X Y
    evaluation' := projectedCap X Y
    coevaluation_evaluation' := by
      change tensorHom (𝟙 Y) (projectedCup X Y) ≫ (associator Y X Y).inv ≫
        tensorHom (projectedCap X Y) (𝟙 Y) = (rightUnitor Y).hom ≫ (leftUnitor Y).inv
      apply Karoubi.hom_ext
      rw [← Category.assoc, Karoubi.comp_f]
      simp only [associator, cornerIso]
      rw [comp_cornerHom_f]
      simp only [rightUnitor, leftUnitor, cornerIso, cornerHom_comp, tensorHom_f, Karoubi.id_f,
        projectedCup_right cupSlide, projectedCap_left capSlide, cornerHom_f, Category.assoc]
      exact projected_right_snake (A := X.X) Y.p Y.idem
    evaluation_coevaluation' := by
      change tensorHom (projectedCup X Y) (𝟙 X) ≫ (associator X Y X).hom ≫
        tensorHom (𝟙 X) (projectedCap X Y) = (leftUnitor X).hom ≫ (rightUnitor X).inv
      apply Karoubi.hom_ext
      rw [← Category.assoc, Karoubi.comp_f]
      simp only [associator, cornerIso]
      rw [comp_cornerHom_f]
      simp only [leftUnitor, rightUnitor, cornerIso, cornerHom_comp, tensorHom_f, Karoubi.id_f,
        projectedCup_left cupSlide, projectedCap_right capSlide, cornerHom_f, Category.assoc]
      exact projected_left_snake (B := Y.X) X.p X.idem }

/-- An included base pairing uses the original cup and cap in the
identity corners. -/
@[instance_reducible]
def includePairing (A B : C) [ExactPairing A B] :
    letI := monoidal (C := C)
    ExactPairing ((toKaroubi C).obj A) ((toKaroubi C).obj B) := by
  letI : ExactPairing ((toKaroubi C).obj A).X ((toKaroubi C).obj B).X :=
    inferInstanceAs (ExactPairing A B)
  exact exactPairing (by simp) (by simp)

open HasRightDual in
@[reducible] def dualObject (X : Karoubi C) [HasRightDual X.X] : Karoubi C :=
  ⟨X.Xᘁ, (X.p)ᘁ, by rw [← comp_rightAdjointMate, X.idem]⟩

/-- Right duals in the base give right duals in the idempotent completion. -/
@[instance_reducible]
def rightRigid [RightRigidCategory C] :
    letI := monoidal (C := C)
    RightRigidCategory (Karoubi C) :=
  letI := monoidal (C := C)
  { rightDual := fun X =>
      { rightDual := dualObject X
        exact := exactPairing (coevaluation_comp_rightAdjointMate X.p)
          (rightAdjointMate_comp_evaluation X.p) } }

open HasLeftDual in
@[reducible] def leftDualObject (X : Karoubi C) [HasLeftDual X.X] : Karoubi C :=
  ⟨ᘁ X.X, ᘁ (X.p), by rw [← comp_leftAdjointMate, X.idem]⟩

/-- The chosen left duals and their mate idempotents give left duals in
the idempotent completion. -/
@[instance_reducible]
def leftRigid [LeftRigidCategory C] :
    letI := monoidal (C := C)
    LeftRigidCategory (Karoubi C) :=
  letI := monoidal (C := C)
  { leftDual := fun X =>
      { leftDual := leftDualObject X
        exact := exactPairing (coevaluation_comp_leftAdjointMate X.p).symm
          (leftAdjointMate_comp_evaluation X.p).symm } }

end SymPlGH.IdempotentCompletion
