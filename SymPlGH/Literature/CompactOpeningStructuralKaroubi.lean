module

public import SymPlGH.Core.IdempotentCompletionMonoidal
public import SymPlGH.Literature.CompactOpeningGradeProjectors

/-!
# Structural natural transformations on idempotent summands

Natural endomorphisms of the identity commute with each idempotent and
restrict to its image. The finite grade projectors retain all their
multiplication and splitting identities under this restriction.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CompactOpening

open CategoryTheory MonoidalCategory Idempotents

universe u v w

variable {C : Type u} [Category.{v} C]

/-- Restriction of an identity natural endomorphism to the Karoubi envelope. -/
def karoubiNaturalEnd (t : 𝟭 C ⟶ 𝟭 C) : 𝟭 (Karoubi C) ⟶ 𝟭 (Karoubi C) where
  app X := IdempotentCompletion.cornerHom (t.app X.X) (t.naturality X.p)
  naturality {X Y} f := by
    apply Karoubi.hom_ext
    change (f ≫ IdempotentCompletion.cornerHom (t.app Y.X) (t.naturality Y.p)).f =
      (IdempotentCompletion.cornerHom (t.app X.X) (t.naturality X.p) ≫ f).f
    rw [IdempotentCompletion.comp_cornerHom_f, IdempotentCompletion.cornerHom_comp_f]
    exact t.naturality f.f

/-- The component of the Karoubi natural endomorphism at `X` is `X.p ≫ t.app X.X`. -/
@[simp]
theorem karoubiNaturalEnd_app_f (t : 𝟭 C ⟶ 𝟭 C) (X : Karoubi C) :
    ((karoubiNaturalEnd t).app X).f = X.p ≫ t.app X.X := rfl

/-- The underlying map of `f` followed by the natural endomorphism at `Y` is `f.f` followed by `t`
    at `Y.X`. -/
theorem comp_karoubiNaturalEnd_app_f (t : 𝟭 C ⟶ 𝟭 C) {X Y : Karoubi C} (f : X ⟶ Y) :
    (f ≫ (karoubiNaturalEnd t).app Y).f = f.f ≫ t.app Y.X :=
  IdempotentCompletion.comp_cornerHom_f f (t.app Y.X) (t.naturality Y.p)

/-- An identity component restricts to the identity of every corresponding cut. -/
theorem karoubiNaturalEnd_app_eq_id (t : 𝟭 C ⟶ 𝟭 C) (X : Karoubi C)
    (h : t.app X.X = 𝟙 X.X) : (karoubiNaturalEnd t).app X = 𝟙 X := by
  apply Karoubi.hom_ext
  change X.p ≫ t.app X.X = X.p
  rw [h, Category.comp_id]

variable [MonoidalCategory C] [Preadditive C] {Γ : Type w} [Group Γ] [Fintype Γ]

/-- The monoidal structure on `Karoubi C`. -/
local instance structuralKaroubiMonoidal : MonoidalCategory (Karoubi C) := IdempotentCompletion.monoidal

/-- The grade projectors remain natural orthogonal projectors, with the same
multiplication law, in the idempotent completion. -/
def GradeProjectors.karoubi (D : GradeProjectors C Γ) : GradeProjectors (Karoubi C) Γ where
  projection g := karoubiNaturalEnd (D.projection g)
  idempotent X g := by
    apply Karoubi.hom_ext
    let q : X.X ⟶ X.X := (D.projection g).app X.X
    let a : X ⟶ X := (karoubiNaturalEnd (D.projection g)).app X
    change (a ≫ a).f = a.f
    calc
      _ = (X.p ≫ q) ≫ q := comp_karoubiNaturalEnd_app_f (D.projection g) a
      _ = X.p ≫ q := by rw [Category.assoc, show q ≫ q = q from D.idempotent X.X g]
      _ = a.f := rfl
  orthogonal X {g h} ne := by
    apply Karoubi.hom_ext
    let q : X.X ⟶ X.X := (D.projection g).app X.X
    let r : X.X ⟶ X.X := (D.projection h).app X.X
    let a : X ⟶ X := (karoubiNaturalEnd (D.projection g)).app X
    let b : X ⟶ X := (karoubiNaturalEnd (D.projection h)).app X
    change (a ≫ b).f = 0
    calc
      _ = (X.p ≫ q) ≫ r := comp_karoubiNaturalEnd_app_f (D.projection h) a
      _ = 0 := by rw [Category.assoc, show q ≫ r = 0 from D.orthogonal X.X ne, Limits.comp_zero]
  total X := by
    apply Karoubi.hom_ext
    rw [Karoubi.sum_hom]
    change ∑ g, X.p ≫ (D.projection g).app X.X = X.p
    rw [← Preadditive.comp_sum, D.total, Category.comp_id]
  unit := karoubiNaturalEnd_app_eq_id _ (𝟙_ (Karoubi C)) D.unit
  tensor X Y g h := by
    apply Karoubi.hom_ext
    let q : X.X ⟶ X.X := (D.projection g).app X.X
    let r : Y.X ⟶ Y.X := (D.projection h).app Y.X
    let s : X.X ⊗ Y.X ⟶ X.X ⊗ Y.X := (D.projection (g * h)).app (X.X ⊗ Y.X)
    let a : X ⟶ X := (karoubiNaturalEnd (D.projection g)).app X
    let b : Y ⟶ Y := (karoubiNaturalEnd (D.projection h)).app Y
    let t : X ⊗ Y ⟶ X ⊗ Y := IdempotentCompletion.tensorHom a b
    change (t ≫ (karoubiNaturalEnd (D.projection (g * h))).app (X ⊗ Y)).f = t.f
    calc
      _ = ((X.p ≫ q) ⊗ₘ (Y.p ≫ r)) ≫ s := comp_karoubiNaturalEnd_app_f (D.projection (g * h)) t
      _ = (X.p ≫ q) ⊗ₘ (Y.p ≫ r) := by
        rw [← tensorHom_comp_tensorHom, Category.assoc,
          show (q ⊗ₘ r) ≫ s = q ⊗ₘ r from D.tensor X.X Y.X g h, tensorHom_comp_tensorHom]
      _ = t.f := rfl

/-- A grade on a Karoubi object is the support of its defining idempotent. -/
theorem GradeProjectors.karoubi_homogeneous_iff (D : GradeProjectors C Γ) (X : Karoubi C) (g : Γ) :
    D.karoubi.Homogeneous X g ↔ X.p ≫ (D.projection g).app X.X = X.p :=
  Karoubi.hom_ext_iff

end SymPlGH.CompactOpening
