module

public import SymPlGH.Evaluation.Symmetric.ReadingRealization
public import SymPlGH.Evaluation.Symmetric.ReadingComp

/-!
# A range of a range is a range

Lemma 17.16 and Section 17: the letters of a palette
read on its realized words are the ranges of read projections. When the realized words are already read in a
self-adjoint projection completion, a range of a range is a range of the same completion: a self-adjoint idempotent
`p` on an object `(X, e)` of the completion is a self-adjoint idempotent on `X`, and an arrow between two such ranges is
an arrow between the underlying objects (`RangeCollapse.functor`). This functor is monoidal with identity comparisons
(`RangeCollapse.functorMonoidal`), additive, linear, commutes with the adjoints and is faithful. So a reading followed
by it is a reading (`GeneratedReading.collapse`), and a reading in a self-adjoint projection completion through a typed
realization is a reading in the same completion (`GeneratedReading.ofRealizationIn`), each word on the range of its
chart.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Symmetric

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.Decision.Spaces SymPlGH.CompactOpening SymPlGH.ComplexDagger SymPlGH.IdempotentCompletion
open SymPlGH.Evaluation.Odd (TypedRealization)

universe u v

variable {Q : Type u} [Category.{v} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
  [MonoidalPreadditive Q] [MonoidalLinear ℂ Q]

attribute [local instance] karoubiLinear IdempotentCompletion.monoidal
  CompactOpening.karoubi_monoidal_preadditive CompactOpening.karoubi_monoidal_linear

namespace RangeCollapse

variable (d : MonoidalDagger Q)

/-- **The range of a range**, as a range of the original category: the inner projection read on the underlying
object. -/
def obj (X : DaggerKaroubi (DaggerKaroubi.monoidalDagger d).toComplexDagger) : DaggerKaroubi d.toComplexDagger :=
  ⟨⟨X.obj.X.obj.X, X.obj.p.hom.f, congrArg (fun g => g.hom.f) X.obj.idem⟩,
    show d.adjoint X.obj.p.hom.f = X.obj.p.hom.f from congrArg (fun g => g.hom.f) X.property⟩

/-- **An arrow between ranges of ranges**, as an arrow between the ranges of the underlying objects. -/
def map {X Y : DaggerKaroubi (DaggerKaroubi.monoidalDagger d).toComplexDagger} (f : X ⟶ Y) : obj d X ⟶ obj d Y :=
  ObjectProperty.homMk ⟨f.hom.f.hom.f, congrArg (fun g => g.hom.f) f.hom.comm⟩

/-- **The collapse of ranges of ranges onto ranges.** -/
def functor : DaggerKaroubi (DaggerKaroubi.monoidalDagger d).toComplexDagger ⥤ DaggerKaroubi d.toComplexDagger where
  obj := obj d
  map := map d
  map_id _ := DaggerKaroubi.underlying_injective _ rfl
  map_comp _ _ := DaggerKaroubi.underlying_injective _ rfl

/-- The collapse functor is faithful. -/
theorem functor_faithful {X Y : DaggerKaroubi (DaggerKaroubi.monoidalDagger d).toComplexDagger}
    {f g : X ⟶ Y} (h : (functor d).map f = (functor d).map g) : f = g :=
  DaggerKaroubi.underlying_injective _ (DaggerKaroubi.underlying_injective _
    (congrArg (fun g => g.hom.f) h))

/-- `functor d` is an additive functor. -/
instance functor_additive : (functor d).Additive where
  map_add := DaggerKaroubi.underlying_injective _ rfl

/-- `functor d` is a `ℂ`-linear functor. -/
instance functor_linear : (functor d).Linear ℂ where
  map_smul _ _ := DaggerKaroubi.underlying_injective _ rfl

/-- The collapse functor carries associators to associators. -/
theorem functor_associator (X Y Z : DaggerKaroubi (DaggerKaroubi.monoidalDagger d).toComplexDagger) :
    (functor d).map (α_ X Y Z).hom = (α_ ((functor d).obj X) ((functor d).obj Y) ((functor d).obj Z)).hom := by
  apply DaggerKaroubi.underlying_injective
  change ((X.obj.p.hom.f ⊗ₘ Y.obj.p.hom.f) ⊗ₘ Z.obj.p.hom.f) ≫
      (((X.obj.X.obj.p ⊗ₘ Y.obj.X.obj.p) ⊗ₘ Z.obj.X.obj.p) ≫ (α_ X.obj.X.obj.X Y.obj.X.obj.X Z.obj.X.obj.X).hom) =
    ((X.obj.p.hom.f ⊗ₘ Y.obj.p.hom.f) ⊗ₘ Z.obj.p.hom.f) ≫ (α_ X.obj.X.obj.X Y.obj.X.obj.X Z.obj.X.obj.X).hom
  simp only [← Category.assoc, tensorHom_comp_tensorHom, Karoubi.comp_p]

/-- The collapse functor carries left unitors to left unitors. -/
theorem functor_leftUnitor (X : DaggerKaroubi (DaggerKaroubi.monoidalDagger d).toComplexDagger) :
    (functor d).map (λ_ X).hom = (λ_ ((functor d).obj X)).hom := by
  apply DaggerKaroubi.underlying_injective
  change (𝟙 (𝟙_ Q) ⊗ₘ X.obj.p.hom.f) ≫ ((𝟙 (𝟙_ Q) ⊗ₘ X.obj.X.obj.p) ≫ (λ_ X.obj.X.obj.X).hom) =
    (𝟙 (𝟙_ Q) ⊗ₘ X.obj.p.hom.f) ≫ (λ_ X.obj.X.obj.X).hom
  simp only [← Category.assoc, tensorHom_comp_tensorHom, Karoubi.comp_p, Category.id_comp]

/-- The collapse functor carries right unitors to right unitors. -/
theorem functor_rightUnitor (X : DaggerKaroubi (DaggerKaroubi.monoidalDagger d).toComplexDagger) :
    (functor d).map (ρ_ X).hom = (ρ_ ((functor d).obj X)).hom := by
  apply DaggerKaroubi.underlying_injective
  change (X.obj.p.hom.f ⊗ₘ 𝟙 (𝟙_ Q)) ≫ ((X.obj.X.obj.p ⊗ₘ 𝟙 (𝟙_ Q)) ≫ (ρ_ X.obj.X.obj.X).hom) =
    (X.obj.p.hom.f ⊗ₘ 𝟙 (𝟙_ Q)) ≫ (ρ_ X.obj.X.obj.X).hom
  simp only [← Category.assoc, tensorHom_comp_tensorHom, Karoubi.comp_p, Category.id_comp]

/-- **The collapse is monoidal with identity comparisons.** -/
@[instance_reducible]
def functorMonoidal : (functor d).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl _
      μIso _ _ := Iso.refl _
      μIso_hom_natural_left := by
        intro X Y f Z
        simp only [Iso.refl_hom]
        erw [Category.comp_id, Category.id_comp]
        rfl
      μIso_hom_natural_right := by
        intro X Y Z f
        simp only [Iso.refl_hom]
        erw [Category.comp_id, Category.id_comp]
        rfl
      associativity X Y Z := by
        simp only [Iso.refl_hom]
        erw [id_whiskerRight, whiskerLeft_id, Category.id_comp, Category.id_comp, Category.id_comp,
          Category.comp_id]
        exact functor_associator d X Y Z
      left_unitality X := by
        simp only [Iso.refl_hom]
        erw [id_whiskerRight, Category.id_comp, Category.id_comp]
        exact (functor_leftUnitor d X).symm
      right_unitality X := by
        simp only [Iso.refl_hom]
        erw [whiskerLeft_id, Category.id_comp, Category.id_comp]
        exact (functor_rightUnitor d X).symm }

/-- The collapse functor commutes with adjoints. -/
theorem functor_map_adjoint {X Y : DaggerKaroubi (DaggerKaroubi.monoidalDagger d).toComplexDagger} (f : X ⟶ Y) :
    (functor d).map ((DaggerKaroubi.monoidalDagger (DaggerKaroubi.monoidalDagger d)).adjoint f) =
      (DaggerKaroubi.monoidalDagger d).adjoint ((functor d).map f) :=
  DaggerKaroubi.underlying_injective _ rfl

attribute [local instance] functorMonoidal

/-- The tensor comparison of the collapse functor is the identity. -/
theorem functor_μIso_hom (X Y : DaggerKaroubi (DaggerKaroubi.monoidalDagger d).toComplexDagger) :
    (Functor.Monoidal.μIso (functor d) X Y).hom = 𝟙 _ :=
  rfl

/-- The inverse tensor comparison of the collapse functor is the identity. -/
theorem functor_μIso_inv (X Y : DaggerKaroubi (DaggerKaroubi.monoidalDagger d).toComplexDagger) :
    (Functor.Monoidal.μIso (functor d) X Y).inv = 𝟙 _ :=
  rfl

/-- The unit comparison of the collapse functor is the identity. -/
theorem functor_εIso_hom : (Functor.Monoidal.εIso (functor d)).hom = 𝟙 _ :=
  rfl

/-- The inverse unit comparison of the collapse functor is the identity. -/
theorem functor_εIso_inv : (Functor.Monoidal.εIso (functor d)).inv = 𝟙 _ :=
  rfl

/-- The tensor comparisons of the collapse functor are unitary. -/
theorem functor_μ_unitary (X Y : DaggerKaroubi (DaggerKaroubi.monoidalDagger d).toComplexDagger) :
    (DaggerKaroubi.monoidalDagger d).adjoint (Functor.Monoidal.μIso (functor d) X Y).hom =
      (Functor.Monoidal.μIso (functor d) X Y).inv := by
  rw [functor_μIso_hom, functor_μIso_inv]
  exact (DaggerKaroubi.monoidalDagger d).adjoint_id _

/-- The unit comparison of the collapse functor is unitary. -/
theorem functor_ε_unitary :
    (DaggerKaroubi.monoidalDagger d).adjoint (Functor.Monoidal.εIso (functor d)).hom =
      (Functor.Monoidal.εIso (functor d)).inv := by
  rw [functor_εIso_hom, functor_εIso_inv]
  exact (DaggerKaroubi.monoidalDagger d).adjoint_id _

end RangeCollapse

namespace GeneratedReading

variable {d : MonoidalDagger Q} {L : Type} {F : Alphabet L}

attribute [local instance] RangeCollapse.functorMonoidal

/-- **A reading in the ranges of the ranges, read in the ranges** (Lemma 17.16): the reading followed by the
collapse of ranges of ranges. -/
def collapse (R : GeneratedReading (DaggerKaroubi.monoidalDagger (DaggerKaroubi.monoidalDagger d)) F) :
    GeneratedReading (DaggerKaroubi.monoidalDagger d) F :=
  R.comp (RangeCollapse.functor d) (RangeCollapse.functor_map_adjoint d) (RangeCollapse.functor_μ_unitary d)
    (RangeCollapse.functor_ε_unitary d)
    (fun _ h => RangeCollapse.functor_faithful d (h.trans (Functor.map_zero _ _ _).symm))

variable {M : Type} {B : Alphabet M}

/-- **A reading in a self-adjoint projection completion through a typed realization is a reading in the same
completion** (Lemma 17.16 and Section 17): each word on the range of the read projection of its chart, each generated
map read as its chart compression. -/
def ofRealizationIn (T : TypedRealization F B) (real : T.ExpandsGenerated)
    (R : GeneratedReading (DaggerKaroubi.monoidalDagger d) B) : GeneratedReading (DaggerKaroubi.monoidalDagger d) F :=
  (R.ofRealization T real).collapse

end GeneratedReading

end SymPlGH.Evaluation.Symmetric
