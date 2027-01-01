module

public import SymPlGH.Decision.Spaces.Pair.HalfBraided
public import SymPlGH.Literature.CompactOpeningDaggerKaroubi
public import SymPlGH.Core.IdempotentCompletionMonoidal

/-!
# Half-braidings restricted to central ranges

See Section 43 (ranges) and Lemma 43.6. If an object `A` of `C` has a unitary half-braiding `h` and `p` is a
self-adjoint idempotent commuting with it (`p ▷ Y ≫ h Y = h Y ≫ Y ◁ p`), the range `(A, p)`
in the self-adjoint ranges of `C` has the half-braiding `(p ⊗ e) ≫ h Y` at a range `(Y, e)`
(`liftHalfBraiding`). The proof writes every map of ranges as a corner map `p ≫ f` and
reduces each axiom to the corresponding equation of `h` in `C`.
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Spaces.Pair

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.CompactOpening SymPlGH.ComplexDagger SymPlGH.IdempotentCompletion

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]

attribute [local instance] karoubiLinear
attribute [local instance] IdempotentCompletion.monoidal
attribute [local instance] CompactOpening.karoubi_monoidal_preadditive
attribute [local instance] CompactOpening.karoubi_monoidal_linear

section Corner

/-- Every map of the idempotent completion is the corner map of its underlying map. -/
theorem eq_cornerHom {X Y : Karoubi C} (g : X ⟶ Y) : g = cornerHom g.f (Karoubi.p_comm g) :=
  Karoubi.hom_ext _ _ (by simp)

/-- Corner maps agreeing after the source projection are equal. -/
theorem cornerHom_congr {X Y : Karoubi C} {f f' : X.X ⟶ Y.X} (bf : X.p ≫ f = f ≫ Y.p)
    (bf' : X.p ≫ f' = f' ≫ Y.p) (h : X.p ≫ f = X.p ≫ f') : cornerHom f bf = cornerHom f' bf' :=
  Karoubi.hom_ext _ _ (by simpa using h)

/-- The tensor of corner maps is the corner map of the tensor. -/
theorem tensor_cornerHom {X Y X' Y' : Karoubi C} {f : X.X ⟶ Y.X} {g : X'.X ⟶ Y'.X}
    (bf : X.p ≫ f = f ≫ Y.p) (bg : X'.p ≫ g = g ≫ Y'.p) :
    cornerHom f bf ⊗ₘ cornerHom g bg = cornerHom (X := X ⊗ X') (Y := Y ⊗ Y') (f ⊗ₘ g) (by
      change (X.p ⊗ₘ X'.p) ≫ (f ⊗ₘ g) = (f ⊗ₘ g) ≫ (Y.p ⊗ₘ Y'.p)
      rw [tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, bf, bg]) :=
  Karoubi.hom_ext _ _ (by
    change (X.p ≫ f) ⊗ₘ (X'.p ≫ g) = (X.p ⊗ₘ X'.p) ≫ (f ⊗ₘ g)
    rw [tensorHom_comp_tensorHom])

end Corner

variable (d : MonoidalDagger C)

instance : (projectionProperty d.toComplexDagger).IsMonoidal := DaggerKaroubi.projection_monoidal d

local notation "P" => DaggerKaroubi d.toComplexDagger

variable {d}

/-- The range of a self-adjoint idempotent as an object of the self-adjoint ranges. -/
def rangeObj {A : C} (p : A ⟶ A) (hp : p ≫ p = p) (hps : d.adjoint p = p) : P := ⟨⟨A, p, hp⟩, hps⟩

section LiftHb

variable {A : C} (h : HalfBraiding d A) (p : A ⟶ A) (hp : p ≫ p = p) (hps : d.adjoint p = p)
  (hpc : ∀ Y : C, p ▷ Y ≫ h.hb Y = h.hb Y ≫ Y ◁ p)

include hpc in
/-- A natural map is balanced against the half braiding of the lift. -/
theorem lift_balance {Y Y' : C} (e : Y ⟶ Y') : (p ⊗ₘ e) ≫ h.hb Y' = h.hb Y ≫ (e ⊗ₘ p) := by
  rw [tensorHom_def, Category.assoc, h.natural e, ← Category.assoc, hpc,
    Category.assoc, whisker_exchange, tensorHom_def]

/-- The restricted half-braiding as a corner map of the Karoubi envelope. -/
def liftHbK (Y : P) : (rangeObj p hp hps).obj ⊗ Y.obj ⟶ Y.obj ⊗ (rangeObj p hp hps).obj :=
  cornerHom (X := (rangeObj p hp hps).obj ⊗ Y.obj) (Y := Y.obj ⊗ (rangeObj p hp hps).obj)
    (h.hb Y.obj.X) (lift_balance h p hpc Y.obj.p)

/-- **The half-braiding of a central range** of a half-braided object. -/
def liftHalfBraiding : HalfBraiding (DaggerKaroubi.monoidalDagger d) (rangeObj p hp hps) where
  hb Y := ObjectProperty.homMk (liftHbK h p hp hps hpc Y)
  natural {Y Y'} g := by
    apply ObjectProperty.hom_ext
    change (𝟙 (rangeObj p hp hps).obj ⊗ₘ g.hom) ≫ liftHbK h p hp hps hpc Y' =
      liftHbK h p hp hps hpc Y ≫ (g.hom ⊗ₘ 𝟙 (rangeObj p hp hps).obj)
    rw [eq_cornerHom g.hom, ← cornerHom_id, tensor_cornerHom, tensor_cornerHom, liftHbK,
      liftHbK]
    erw [cornerHom_comp, cornerHom_comp]
    apply cornerHom_congr
    rw [id_tensorHom, tensorHom_id]
    exact congrArg (((rangeObj p hp hps).obj ⊗ Y.obj).p ≫ ·) (h.natural g.hom.f)
  tensor Y Y' := by
    apply ObjectProperty.hom_ext
    change liftHbK h p hp hps hpc (Y ⊗ Y') = (IdempotentCompletion.associator _ _ _).inv ≫
      (liftHbK h p hp hps hpc Y ⊗ₘ 𝟙 Y'.obj) ≫ (IdempotentCompletion.associator _ _ _).hom ≫
      (𝟙 Y.obj ⊗ₘ liftHbK h p hp hps hpc Y') ≫ (IdempotentCompletion.associator _ _ _).inv
    rw [← cornerHom_id, ← cornerHom_id, liftHbK, liftHbK, liftHbK]
    erw [tensor_cornerHom, tensor_cornerHom]
    rw [IdempotentCompletion.associator, IdempotentCompletion.associator, cornerIso, cornerIso]
    erw [cornerHom_comp, cornerHom_comp, cornerHom_comp, cornerHom_comp]
    · apply cornerHom_congr
      exact congrArg (((rangeObj p hp hps).obj ⊗ (Y ⊗ Y').obj).p ≫ ·)
        ((h.tensor Y.obj.X Y'.obj.X).trans (by rw [← tensorHom_id, ← id_tensorHom]; rfl))
    all_goals first
      | exact associator_inv_naturality _ _ _
      | exact associator_naturality _ _ _
  unit := by
    apply ObjectProperty.hom_ext
    change liftHbK h p hp hps hpc (𝟙_ P) = (IdempotentCompletion.rightUnitor _).hom ≫
      (IdempotentCompletion.leftUnitor _).inv
    rw [liftHbK, IdempotentCompletion.rightUnitor, IdempotentCompletion.leftUnitor, cornerIso,
      cornerIso]
    erw [cornerHom_comp]
    · apply cornerHom_congr
      exact congrArg (((rangeObj p hp hps).obj ⊗ (𝟙_ P).obj).p ≫ ·) h.unit
    all_goals first
      | exact (show ((rangeObj p hp hps).obj.p ⊗ₘ 𝟙 (𝟙_ C)) ≫ (ρ_ A).hom = (ρ_ A).hom ≫ p by
          rw [tensorHom_id]; exact rightUnitor_naturality p)
      | exact (show p ≫ (λ_ A).inv = (λ_ A).inv ≫ (𝟙 (𝟙_ C) ⊗ₘ p) by
          rw [id_tensorHom]; exact leftUnitor_inv_naturality p)
  unitary Y := by
    apply ObjectProperty.hom_ext
    apply Karoubi.hom_ext
    have hY : d.adjoint Y.obj.p = Y.obj.p := Y.property
    have hP0 : d.adjoint (p ⊗ₘ Y.obj.p) = p ⊗ₘ Y.obj.p := by
      rw [DaggerKaroubi.adjoint_tensor, hps, hY]
    have idem : (p ⊗ₘ Y.obj.p) ≫ (p ⊗ₘ Y.obj.p) = p ⊗ₘ Y.obj.p := by
      rw [tensorHom_comp_tensorHom, hp, Y.obj.idem]
    change d.adjoint ((p ⊗ₘ Y.obj.p) ≫ h.hb Y.obj.X) ≫ (p ⊗ₘ Y.obj.p) ≫ h.hb Y.obj.X =
      Y.obj.p ⊗ₘ p
    rw [d.adjoint_comp, hP0, Category.assoc, ← Category.assoc (p ⊗ₘ Y.obj.p), idem,
      lift_balance h p hpc, ← Category.assoc, h.unitary, Category.id_comp]
  unitary' Y := by
    apply ObjectProperty.hom_ext
    apply Karoubi.hom_ext
    have hY : d.adjoint Y.obj.p = Y.obj.p := Y.property
    have hP0 : d.adjoint (p ⊗ₘ Y.obj.p) = p ⊗ₘ Y.obj.p := by
      rw [DaggerKaroubi.adjoint_tensor, hps, hY]
    have idem : (p ⊗ₘ Y.obj.p) ≫ (p ⊗ₘ Y.obj.p) = p ⊗ₘ Y.obj.p := by
      rw [tensorHom_comp_tensorHom, hp, Y.obj.idem]
    change ((p ⊗ₘ Y.obj.p) ≫ h.hb Y.obj.X) ≫ d.adjoint ((p ⊗ₘ Y.obj.p) ≫ h.hb Y.obj.X) =
      p ⊗ₘ Y.obj.p
    rw [d.adjoint_comp, hP0, Category.assoc, ← Category.assoc (h.hb Y.obj.X), h.unitary',
      Category.id_comp, idem]

end LiftHb

end SymPlGH.Decision.Spaces.Pair
