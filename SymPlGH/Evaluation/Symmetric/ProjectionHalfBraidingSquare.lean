module

public import SymPlGH.Evaluation.Symmetric.ProjectionHalfBraiding
public import SymPlGH.Core.IdempotentCompletionCentralComparison

/-!
# The square and the self-passage of a fermion on projection corners

See Lemma 17.16. The centre condition of a square is carried to a monoidal full subcategory (`fullSubcategory_centre`),
to the idempotent completion through the strong monoidal inclusion of central objects (`includeHalfBraiding_centre`),
and so to the trivial projection corner (`cornerHalfBraiding_centre`). On a retract `(i, r)` of a half-braided
object, the square composed with `i ⊗ i` satisfies the centre condition, since `i` is a morphism of the centre
(`retractHalfBraiding_centre`); and if an idempotent `a` with `i a = i` has self-passage `-1` on `a ⊗ a`, the
self-passage of the retract is `-1` (`retractHalfBraiding_self`). The trivial corner keeps a self-passage `-1`
(`cornerHalfBraiding_sign`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Symmetric

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.ComplexDagger SymPlGH.CompactOpening

universe u v

section Restrict

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] (P : ObjectProperty C) [P.IsMonoidal]

/-- **The centre condition restricts to a monoidal full subcategory.** -/
theorem fullSubcategory_centre {X : P.FullSubcategory} {b : HalfBraiding X.obj} {e : X.obj ⊗ X.obj ⟶ 𝟙_ C}
    (h : CentreCondition b e) :
    CentreCondition (fullSubcategoryHalfBraiding P b) (ObjectProperty.homMk e : X ⊗ X ⟶ 𝟙_ P.FullSubcategory) :=
  fun U => ObjectProperty.hom_ext _ (h U.obj)

end Restrict

section Retract

variable {Q : Type u} [Category.{v} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q] [MonoidalPreadditive Q]
  [MonoidalLinear ℂ Q]
  {E : Q} (Zc : Center Q) (r : Retract E Zc.1)
  (comm : ∀ U : Q, ((r.r ≫ r.i) ▷ U) ≫ (Zc.2.β U).hom = (Zc.2.β U).hom ≫ (U ◁ (r.r ≫ r.i)))

/-- **The centre condition on a retract**: the square composed with `i ⊗ i`. -/
theorem retractHalfBraiding_centre {e : Zc.1 ⊗ Zc.1 ⟶ 𝟙_ Q} (h : CentreCondition Zc.2 e) :
    CentreCondition (retractHalfBraiding Zc r comm) ((r.i ⊗ₘ r.i) ≫ e) :=
  centreCondition_of_hom (retractHalfBraiding Zc r comm)
    ((centralRetractInclusion Zc r comm ⊗ₘ centralRetractInclusion Zc r comm) ≫ centreHom Zc.2 h)

/-- **The self-passage of a retract is `-1`** when an idempotent absorbed by the inclusion has self-passage `-1`. -/
theorem retractHalfBraiding_self {X : Q} {bX : HalfBraiding X} (r' : Retract E X)
    (comm' : ∀ U : Q, ((r'.r ≫ r'.i) ▷ U) ≫ (bX.β U).hom = (bX.β U).hom ≫ (U ◁ (r'.r ≫ r'.i)))
    {a : X ⟶ X} (hia : r'.i ≫ a = r'.i) (sign : (a ⊗ₘ a) ≫ (bX.β X).hom = -(a ⊗ₘ a)) :
    ((retractHalfBraiding (show Center Q from ⟨X, bX⟩) r' comm').β E).hom = -𝟙 (E ⊗ E) := by
  change (r'.i ▷ E) ≫ (bX.β E).hom ≫ (E ◁ r'.r) = -𝟙 (E ⊗ E)
  have nat : (X ◁ r'.i) ≫ (bX.β X).hom = (bX.β E).hom ≫ (r'.i ▷ X) := bX.naturality r'.i
  have hE : (bX.β E).hom = (X ◁ r'.i) ≫ (bX.β X).hom ≫ (r'.r ▷ X) := by
    rw [reassoc_of% nat, ← comp_whiskerRight, r'.retract, id_whiskerRight, Category.comp_id]
  have hii : (r'.i ⊗ₘ r'.i) = (r'.i ⊗ₘ r'.i) ≫ (a ⊗ₘ a) := by rw [tensorHom_comp_tensorHom, hia]
  have step : (r'.i ▷ E) ≫ (X ◁ r'.i) ≫ (bX.β X).hom = -(r'.i ⊗ₘ r'.i) := by
    rw [← Category.assoc, ← MonoidalCategory.tensorHom_def, hii, Category.assoc, sign, Preadditive.comp_neg,
      tensorHom_comp_tensorHom, hia]
  rw [hE, ← Category.assoc (X ◁ r'.i), ← Category.assoc (r'.i ▷ E), ← Category.assoc (r'.i ▷ E), step]
  simp only [Preadditive.neg_comp, Category.assoc]
  congr 1
  first | rw [← MonoidalCategory.tensorHom_def, tensorHom_comp_tensorHom, r'.retract, id_tensorHom_id] | (dsimp only; rw [← MonoidalCategory.tensorHom_def, tensorHom_comp_tensorHom, r'.retract, id_tensorHom_id])

end Retract

section Corner

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] (D : MonoidalDagger C)

/-- `Karoubi C` is a `ℂ`-linear category. -/
local instance projectionSqKaroubiLinear : Linear ℂ (Karoubi C) := karoubiLinear ℂ
/-- The monoidal structure on `Karoubi C`. -/
local instance projectionSqKaroubiMonoidal : MonoidalCategory (Karoubi C) := IdempotentCompletion.monoidal
/-- The tensor product on `Karoubi C` is additive in each variable. -/
local instance projectionSqKaroubiPreadditive : MonoidalPreadditive (Karoubi C) := karoubi_monoidal_preadditive
/-- The tensor product on `Karoubi C` is `ℂ`-linear in each variable. -/
local instance projectionSqKaroubiMonoidalLinear : MonoidalLinear ℂ (Karoubi C) := karoubi_monoidal_linear
/-- The property `projectionProperty D.toComplexDagger` contains the unit and is closed under the
    tensor product. -/
local instance projectionSqMonoidal : (projectionProperty D.toComplexDagger).IsMonoidal :=
  DaggerKaroubi.projection_monoidal D

variable {Z : C} (b : HalfBraiding Z)

/-- **The centre condition passes to the idempotent completion.** -/
theorem includeHalfBraiding_centre {e : Z ⊗ Z ⟶ 𝟙_ C} (h : CentreCondition b e) :
    CentreCondition (IdempotentCompletion.includeHalfBraiding b)
      ((IdempotentCompletion.includeTensorIso Z Z).hom ≫ (toKaroubi C).map e) := by
  let M := IdempotentCompletion.centralInclusionCoreMonoidal (C := C)
  have := centreCondition_of_hom (IdempotentCompletion.includeHalfBraiding b)
    ((M.μIso ⟨Z, b⟩ ⟨Z, b⟩).hom ≫ (IdempotentCompletion.centralInclusion).map (centreHom b h) ≫ M.εIso.inv)
  have e1 : ((M.μIso ⟨Z, b⟩ ⟨Z, b⟩).hom ≫ (IdempotentCompletion.centralInclusion).map (centreHom b h) ≫
      M.εIso.inv).f = (IdempotentCompletion.includeTensorIso Z Z).hom ≫ (toKaroubi C).map e := by
    have hε : M.εIso.inv.f = 𝟙 _ := by
      have h1 : M.εIso.hom.f = 𝟙 _ := rfl
      have h2 := congrArg Center.Hom.f M.εIso.hom_inv_id
      simp only [Center.comp_f, h1, Center.id_f] at h2
      erw [Category.id_comp] at h2
      exact h2
    rw [Center.comp_f, Center.comp_f, hε]
    erw [Category.comp_id]
    rfl
  exact cast (congrArg (CentreCondition (IdempotentCompletion.includeHalfBraiding b)) e1) this

/-- The square of the trivial corner, from a square of the object. -/
def cornerSquare (e : Z ⊗ Z ⟶ 𝟙_ C) :
    trivialCorner D Z ⊗ trivialCorner D Z ⟶ 𝟙_ (DaggerKaroubi D.toComplexDagger) :=
  ObjectProperty.homMk ((IdempotentCompletion.includeTensorIso Z Z).hom ≫ (toKaroubi C).map e)

/-- The underlying map of the corner square. -/
theorem cornerSquare_f (e : Z ⊗ Z ⟶ 𝟙_ C) : (cornerSquare D e).hom.f = e := by
  change (IdempotentCompletion.includeTensorIso Z Z).hom.f ≫ e = e
  rw [IdempotentCompletion.includeTensorIso_hom_f]
  erw [Category.id_comp]

/-- **The centre condition passes to the trivial projection corner.** -/
theorem cornerHalfBraiding_centre {e : Z ⊗ Z ⟶ 𝟙_ C} (h : CentreCondition b e) :
    CentreCondition (cornerHalfBraiding D b) (cornerSquare D e) :=
  fullSubcategory_centre (projectionProperty D.toComplexDagger) (includeHalfBraiding_centre b h)

/-- **A self-passage `-1` on `a ⊗ a` passes to the trivial corner.** -/
theorem cornerHalfBraiding_sign {a : Z ⟶ Z} (sign : (a ⊗ₘ a) ≫ (b.β Z).hom = -(a ⊗ₘ a)) :
    ((ObjectProperty.homMk ((toKaroubi C).map a) : trivialCorner D Z ⟶ trivialCorner D Z) ⊗ₘ
        (ObjectProperty.homMk ((toKaroubi C).map a) : trivialCorner D Z ⟶ trivialCorner D Z)) ≫
        ((cornerHalfBraiding D b).β (trivialCorner D Z)).hom =
      -((ObjectProperty.homMk ((toKaroubi C).map a) : trivialCorner D Z ⟶ trivialCorner D Z) ⊗ₘ
        (ObjectProperty.homMk ((toKaroubi C).map a) : trivialCorner D Z ⟶ trivialCorner D Z)) := by
  apply ObjectProperty.hom_ext
  apply Karoubi.hom_ext
  change (a ⊗ₘ a) ≫ (𝟙 Z ⊗ₘ 𝟙 Z) ≫ (b.β Z).hom = -(a ⊗ₘ a)
  rw [id_tensorHom_id, Category.id_comp, sign]

end Corner

end SymPlGH.Evaluation.Symmetric
