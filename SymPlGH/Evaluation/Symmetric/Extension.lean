module

public import SymPlGH.Evaluation.Symmetric.Ranges

/-!
# The ambient with the extras

See Section 17 and Theorem 17.5. The code is
opened in the palette that contains the extras of the odd side. The extras are literal matrices on
strand words (`extendAlphabet F₁ E t`: the generators of `F₁` and the extras, with the same
letter dimensions). Its generated maps contain those of `F₁` (`homSpan_le_extend`). Its ranges
(`ExtRanges`) form a monoidal dagger category with right duals from the letter duals of `F₁`; no
letter swap is used, the ambient stays planar. The ranges of a typed family `Φ` of `F₁` include into
it (`rangeInclusion`), monoidally and compatibly with the daggers.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Symmetric

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Word SymPlGH.CompactOpening SymPlGH.ComplexDagger
open OrderedCoordinateMatrix
open scoped Matrix Kronecker

variable {F₁ : Alphabet Unit}

/-- **The alphabet with the extras**: the generators of `F₁` and the extra matrices. -/
def extendAlphabet (F₁ : Alphabet Unit) (E : Word Unit → Word Unit → Type)
    (t : ∀ {X Y : Word Unit}, E X Y → Mat F₁.dim X Y) : Alphabet Unit where
  dim := F₁.dim
  Gen X Y := F₁.Gen X Y ⊕ E X Y
  read
    | .inl g => F₁.read g
    | .inr e => t e

variable {E : Word Unit → Word Unit → Type} {t : ∀ {X Y : Word Unit}, E X Y → Mat F₁.dim X Y}

/-- The generated maps of `F₁` are generated with the extras. -/
theorem homSpan_le_extend (X Y : Word Unit) :
    F₁.homSpan X Y ≤ (extendAlphabet F₁ E t).homSpan X Y :=
  F₁.homSpan_le (fun X Y => (extendAlphabet F₁ E t).homSpan X Y)
    (fun g => (extendAlphabet F₁ E t).gen_mem (Sum.inl g))
    (fun X => (extendAlphabet F₁ E t).one_mem X)
    (fun X Y Z => (extendAlphabet F₁ E t).read_mem (.assoc X Y Z))
    (fun X => (extendAlphabet F₁ E t).read_mem (.unitL X))
    (fun X => (extendAlphabet F₁ E t).read_mem (.unitR X))
    (fun hg hh => (extendAlphabet F₁ E t).comp_mem hg hh)
    (fun hg hh => (extendAlphabet F₁ E t).tensor_mem hg hh)
    (fun hg => (extendAlphabet F₁ E t).adjoint_mem hg) X Y

/-- An extra is a generated map with the extras. -/
theorem extra_mem {X Y : Word Unit} (e : E X Y) : t e ∈ (extendAlphabet F₁ E t).homSpan X Y :=
  (extendAlphabet F₁ E t).gen_mem (Sum.inr e)

variable (E t) in
/-- The letter duals of `F₁`, generated with the extras. -/
def extendDuals (D : LetterDuals F₁) : LetterDuals (extendAlphabet F₁ E t) where
  dual := D.dual
  pair := D.pair
  coev_mem a := homSpan_le_extend _ _ (D.coev_mem a)
  ev_mem a := homSpan_le_extend _ _ (D.ev_mem a)

section ExtRanges

variable (F₂ : Alphabet Unit) (D₂ : LetterDuals F₂)

/-- The monoidal structure on `Karoubi (Obj F₂)`. -/
instance extKaroubiMonoidal : MonoidalCategory (Karoubi (Obj F₂)) := IdempotentCompletion.monoidal

/-- `Karoubi (Obj F₂)` is a `ℂ`-linear category. -/
instance extKaroubiLinear : Linear ℂ (Karoubi (Obj F₂)) := karoubiLinear ℂ

/-- The tensor product on `Karoubi (Obj F₂)` is additive in each variable. -/
instance extKaroubiMonoidalPreadditive : MonoidalPreadditive (Karoubi (Obj F₂)) := CompactOpening.karoubi_monoidal_preadditive

/-- The tensor product on `Karoubi (Obj F₂)` is `ℂ`-linear in each variable. -/
instance extKaroubiMonoidalLinear : MonoidalLinear ℂ (Karoubi (Obj F₂)) := CompactOpening.karoubi_monoidal_linear

/-- The property `projectionProperty (Obj.complexDagger F₂)` contains the unit and is closed under
    the tensor product. -/
instance extRangeMonoidal : (projectionProperty (Obj.complexDagger F₂)).IsMonoidal :=
  DaggerKaroubi.projection_monoidal (Obj.monoidalDagger F₂)

/-- **The ranges of an alphabet with letter duals**: words with a generated self-adjoint
idempotent and the generated maps between their ranges. -/
abbrev ExtRanges : Type := DaggerKaroubi (Obj.complexDagger F₂)

/-- The conjugate transpose on the ranges. -/
abbrev extRangeDagger : MonoidalDagger (ExtRanges F₂) :=
  DaggerKaroubi.monoidalDagger (Obj.monoidalDagger F₂)

/-- The right duals of the ranges, from the letter duals. -/
@[instance_reducible]
def extRangeRigid : RightRigidCategory (ExtRanges F₂) :=
  let _ := Obj.rigidOfLetterDuals D₂
  let _ : RightRigidCategory (Karoubi (Obj F₂)) := IdempotentCompletion.rightRigid
  fullRightRigid _ fun X (h : (Obj.complexDagger F₂).adjoint X.p = X.p) => by
    change Obj.adjoint ((X.p)ᘁ) = (X.p)ᘁ
    rw [Obj.adjoint_letterMate]
    exact congrArg (fun q : X.X ⟶ X.X => qᘁ) h

/-- Every map of ranges has an algebraic square bound. -/
theorem extRange_squareBound {X Y : ExtRanges F₂} (f : X ⟶ Y) :
    ∃ r : ℝ, (extRangeDagger F₂).toComplexDagger.SquareBound f r :=
  ComplexDagger.squareBound_of_projectedMatrixRead (extRangeDagger F₂).toComplexDagger
    (fun X : ExtRanges F₂ => Word.Index F₂.dim X.obj.X.word)
    (fun _ _ =>
      { toFun := fun g => Obj.read g.hom.f
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl })
    (fun _ _ => rfl) (fun _ => rfl)
    (fun _ _ _ _ eq => ObjectProperty.hom_ext _ (Karoubi.hom_ext _ _ (Obj.read_injective eq))) f

end ExtRanges

section Inclusion

variable (Φ : TypedFamily F₁) (E t)

/-- A word of `F₁` as a word with the extras. -/
abbrev liftObj (X : Obj F₁) : Obj (extendAlphabet F₁ E t) := ⟨X.word⟩

/-- A generated map of `F₁` as a generated map with the extras. -/
def liftHom {X Y : Obj F₁} (f : X ⟶ Y) : liftObj E t X ⟶ liftObj E t Y :=
  Obj.ofMem (X := liftObj E t X) (Y := liftObj E t Y) (Obj.read f : Mat F₁.dim X.word Y.word)
    (homSpan_le_extend _ _ f.property)

/-- Lifting a map does not change its reading. -/
@[simp] theorem read_liftHom {X Y : Obj F₁} (f : X ⟶ Y) :
    Obj.read (liftHom E t f) = (Obj.read f : Mat F₁.dim X.word Y.word) := rfl

/-- **The inclusion of the ranges of `F₁` into the ranges with the extras.** -/
def rangeInclusion : Φ.Ranges ⥤ ExtRanges (extendAlphabet F₁ E t) where
  obj X := ⟨⟨liftObj E t X.obj.X, liftHom E t X.obj.p,
      Obj.read_injective (by
        rw [Obj.read_comp, read_liftHom]
        exact congrArg Obj.read X.obj.idem)⟩,
    Obj.read_injective (by
      change (Obj.read X.obj.p)ᴴ = Obj.read X.obj.p
      exact (Obj.read_adjoint X.obj.p).symm.trans (congrArg Obj.read X.property))⟩
  map {X Y} f := ObjectProperty.homMk ⟨liftHom E t f.hom.f, Obj.read_injective (by
    change (Obj.read Y.obj.p * Obj.read f.hom.f) * Obj.read X.obj.p = Obj.read f.hom.f
    exact congrArg Obj.read f.hom.comm)⟩
  map_id _ := ObjectProperty.hom_ext _ (Karoubi.hom_ext _ _ rfl)
  map_comp _ _ := ObjectProperty.hom_ext _ (Karoubi.hom_ext _ _ rfl)

/-- The inclusion carries the dagger of `F₁` to the dagger with the extras. -/
theorem rangeInclusion_adjoint {X Y : Φ.Ranges} (f : X ⟶ Y) :
    (extRangeDagger (extendAlphabet F₁ E t)).adjoint ((rangeInclusion E t Φ).map f) =
      (rangeInclusion E t Φ).map (Φ.rangeDagger.adjoint f) := rfl

/-- The inclusion is strictly monoidal. -/
@[instance_reducible]
def rangeInclusionCoreMonoidal : (rangeInclusion E t Φ).CoreMonoidal where
  εIso := Iso.refl _
  μIso _ _ := Iso.refl _
  μIso_hom_natural_left _ _ := by
    erw [Category.comp_id, Category.id_comp]
    exact ObjectProperty.hom_ext _ (Karoubi.hom_ext _ _ rfl)
  μIso_hom_natural_right _ _ := by
    erw [Category.comp_id, Category.id_comp]
    exact ObjectProperty.hom_ext _ (Karoubi.hom_ext _ _ rfl)
  associativity _ _ _ := by
    erw [id_whiskerRight, whiskerLeft_id, Category.id_comp, Category.id_comp, Category.comp_id,
      Category.comp_id]
    exact ObjectProperty.hom_ext _ (Karoubi.hom_ext _ _ rfl)
  left_unitality _ := by
    erw [id_whiskerRight, Category.id_comp, Category.id_comp]
    exact ObjectProperty.hom_ext _ (Karoubi.hom_ext _ _ rfl)
  right_unitality _ := by
    erw [whiskerLeft_id, Category.id_comp, Category.id_comp]
    exact ObjectProperty.hom_ext _ (Karoubi.hom_ext _ _ rfl)

/-- `rangeInclusion E t Φ` is a monoidal functor. -/
instance rangeInclusionMonoidal : (rangeInclusion E t Φ).Monoidal := (rangeInclusionCoreMonoidal E t Φ).toMonoidal

/-- `rangeInclusion E t Φ` is an additive functor. -/
instance rangeInclusionAdditive : (rangeInclusion E t Φ).Additive where
  map_add := ObjectProperty.hom_ext _ (Karoubi.hom_ext _ _ rfl)

/-- `rangeInclusion E t Φ` is a `ℂ`-linear functor. -/
instance rangeInclusionLinear : (rangeInclusion E t Φ).Linear ℂ where
  map_smul _ _ := ObjectProperty.hom_ext _ (Karoubi.hom_ext _ _ rfl)

end Inclusion

end SymPlGH.Evaluation.Symmetric
