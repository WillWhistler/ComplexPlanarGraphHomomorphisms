module

public import SymPlGH.Core.IdempotentCompletionInclusionMonoidal
public import SymPlGH.Core.CentralPassageWords

/-!
# Half-braidings at split host objects

At a host idempotent the forward and reverse passages are
compressed by that idempotent. Naturality and tensor coherence
are the original equations on the same underlying carriers.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.IdempotentCompletion

open CategoryTheory Idempotents MonoidalCategory

variable {C : Type*} [Category* C] [MonoidalCategory C]
variable {X Y : C}

local instance : MonoidalCategory (Karoubi C) := monoidal

local notation "J" => toKaroubi C

set_option backward.isDefEq.respectTransparency.types false

/-- Tensoring a corner morphism of `f` with the identity of `V` is the corner morphism of `f ▷
    V.X`. -/
theorem corner_whiskerRight {A B : Karoubi C} (V : Karoubi C)
    {f : A.X ⟶ B.X} (balance : A.p ≫ f = f ≫ B.p) :
    tensorHom (cornerHom f balance) (𝟙 V) =
      cornerHom (X := tensorObj A V) (Y := tensorObj B V) (f ▷ V.X) (by
        change (A.p ⊗ₘ V.p) ≫ f ▷ V.X = f ▷ V.X ≫ (B.p ⊗ₘ V.p)
        simp only [← tensorHom_id, tensorHom_comp_tensorHom, balance, Category.comp_id, Category.id_comp]) := by
  apply Karoubi.hom_ext
  simp only [tensorHom_f, cornerHom_f, Karoubi.id_f, tensorObj, ← tensorHom_id,
    tensorHom_comp_tensorHom, Category.comp_id]

/-- Tensoring the identity of `V` with a corner morphism of `f` is the corner morphism of `V.X ◁
    f`. -/
theorem corner_whiskerLeft {A B : Karoubi C} (V : Karoubi C)
    {f : A.X ⟶ B.X} (balance : A.p ≫ f = f ≫ B.p) :
    tensorHom (𝟙 V) (cornerHom f balance) =
      cornerHom (X := tensorObj V A) (Y := tensorObj V B) (V.X ◁ f) (by
        change (V.p ⊗ₘ A.p) ≫ V.X ◁ f = V.X ◁ f ≫ (V.p ⊗ₘ B.p)
        simp only [← id_tensorHom, tensorHom_comp_tensorHom, balance, Category.comp_id, Category.id_comp]) := by
  apply Karoubi.hom_ext
  simp only [tensorHom_f, cornerHom_f, Karoubi.id_f, tensorObj, ← id_tensorHom,
    tensorHom_comp_tensorHom, Category.comp_id]

/-- The passage through a split host object is the exact original
passage restricted on the host leg at its named idempotent. -/
def includePassageIso (b : HalfBraiding X) (U : Karoubi C) :
    tensorObj ((J).obj X) U ≅ tensorObj U ((J).obj X) :=
  cornerIso (b.β U.X) (by
    change (𝟙 X ⊗ₘ U.p) ≫ (b.β U.X).hom = (b.β U.X).hom ≫ (U.p ⊗ₘ 𝟙 X)
    rw [id_tensorHom, tensorHom_id]
    exact b.naturality U.p)

omit [MonoidalCategory C] in
/-- The inverse of a corner isomorphism is the corner morphism of the inverse. -/
theorem inverse_corner {A B : Karoubi C} (e : A.X ≅ B.X)
    (balance : A.p ≫ e.hom = e.hom ≫ B.p) :
    (cornerIso e balance).inv = cornerHom (X := B) (Y := A) e.inv (by
      apply (cancel_mono e.hom).mp
      simp only [Category.assoc, balance, Iso.inv_hom_id, Iso.inv_hom_id_assoc, Category.comp_id]) := rfl

omit [MonoidalCategory C] in
/-- The corner isomorphism is the corner morphism of the isomorphism. -/
theorem forward_corner {A B : Karoubi C} (e : A.X ≅ B.X)
    (balance : A.p ≫ e.hom = e.hom ≫ B.p) :
    (cornerIso e balance).hom = cornerHom e.hom balance := rfl

/-- The original half-braiding extends to every host corner. -/
def includeHalfBraiding (b : HalfBraiding X) :
    HalfBraiding ((J).obj X) where
  β := includePassageIso b
  naturality := by
    intro U V f
    apply Karoubi.hom_ext
    change (tensorHom (𝟙 ((J).obj X)) f ≫ (includePassageIso b V).hom).f =
      ((includePassageIso b U).hom ≫ tensorHom f (𝟙 ((J).obj X))).f
    simp only [includePassageIso, cornerIso, comp_cornerHom_f, cornerHom_comp_f, tensorHom_f,
      Karoubi.id_f, toKaroubi_obj_p]
    simpa only [← id_tensorHom, ← MonoidalCategory.tensorHom_id] using b.naturality f.f
  monoidal := by
    intro U V
    let K := (J).obj X
    change (includePassageIso b (tensorObj U V)).hom =
      (associator K U V).inv ≫ tensorHom (includePassageIso b U).hom (𝟙 V) ≫
        (associator U K V).hom ≫ tensorHom (𝟙 U) (includePassageIso b V).hom ≫
        (associator U V K).inv
    simp only [associator, includePassageIso, inverse_corner, forward_corner]
    simp only [corner_whiskerRight, corner_whiskerLeft, cornerHom_comp]
    apply Karoubi.hom_ext
    simp only [cornerHom_f]
    exact congrArg₂ (· ≫ ·) rfl (b.monoidal U.X V.X)

/-- Embed the original central object with the same passage through
the original host and its idempotent completions. -/
def includeCentral (B : Center C) : Center (Karoubi C) :=
  ⟨(J).obj B.1, includeHalfBraiding B.2⟩

/-- A morphism of central objects remains central after taking all
host corners. -/
theorem includeCentral_passage {B D : Center C} (f : B ⟶ D) (U : Karoubi C) :
    PassageEquation (includeCentral B) (includeCentral D) ((J).map f.f) U := by
  unfold PassageEquation
  apply Karoubi.hom_ext
  change (tensorHom ((J).map f.f) (𝟙 U) ≫ (includePassageIso D.2 U).hom).f =
    ((includePassageIso B.2 U).hom ≫ tensorHom (𝟙 U) ((J).map f.f)).f
  have raw := f.comm U.X
  rw [← tensorHom_id, ← id_tensorHom] at raw
  simp only [includePassageIso, cornerIso, comp_cornerHom_f, cornerHom_comp_f,
    tensorHom_f, Karoubi.id_f, toKaroubi_map_f, tensorObj, toKaroubi_obj_p]
  calc
    _ = (𝟙 B.1 ⊗ₘ U.p) ≫ (f.f ⊗ₘ 𝟙 U.X) ≫ (D.2.β U.X).hom := by
      erw [← Category.assoc, tensorHom_comp_tensorHom, Category.id_comp, Category.comp_id]
    _ = _ := by
      erw [raw, ← Category.assoc, show (𝟙 B.1 ⊗ₘ U.p) ≫ (B.2.β U.X).hom =
        (B.2.β U.X).hom ≫ (U.p ⊗ₘ 𝟙 B.1) from
        by simpa only [id_tensorHom, MonoidalCategory.tensorHom_id] using B.2.naturality U.p,
        Category.assoc, tensorHom_comp_tensorHom, Category.comp_id, Category.id_comp]

end SymPlGH.IdempotentCompletion
