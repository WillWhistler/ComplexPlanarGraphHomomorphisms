module

public import SymPlGH.Tensor.Symmetry.LiftMonoidal
public import SymPlGH.Tensor.Symmetry.Changed
public import SymPlGH.Decision.Spaces.General.Bases
public import SymPlGH.Decision.Spaces.General.Sectors
public import SymPlGH.Decision.Spaces.Fibres.Ranges
public import SymPlGH.Core.IdempotentCompletionFunctorBraided
public import SymPlGH.Literature.CompactOpeningUnitaryFibreInputs

/-!
# The central functor of a realization of ranges

Section 13, setting: a unitary central functor `i` to `𝒞`, taking the symmetry to the passage
between its images. A realization of a range alphabet `A` in a symmetric monoidal dagger category
`C` is a braided functor `Φ` on the words of `A` that commutes with the adjoint and has unitary
tensor comparisons (`StrictDaggerReal`). It extends to the self-adjoint ranges: a range of a word
goes to the range of the image projection, which is self-adjoint since `Φ` commutes with the
adjoint (`realRangeFunctor`). With the symmetry as passage it is a braided central functor
(`realCentral`), unitary for the daggers (`realCentral_preserves`, `realCentral_unitUnitary`,
`realCentral_tensorUnitary`). Its conjugate fibre comes from the orthonormal coordinates of the
ranges (`realDaggerFibre`, `real_fibre_positive`).
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Tensor.Symmetry

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.General SymPlGH.CompactOpening
open SymPlGH.IdempotentCompletion SymPlGH.ComplexDagger SymPlGH.NeutralReconstruction

universe u v

/-- The ambient symmetry makes the inclusion into the center braided. -/
@[instance_reducible]
def centerOfBraidedBraided (E : Type*) [Category E] [MonoidalCategory E] [BraidedCategory E] :
    (Center.ofBraided E).Braided where
  braided X Y := by
    apply Center.ext
    change 𝟙 (X ⊗ Y) ≫ (β_ X Y).hom = (β_ X Y).hom ≫ 𝟙 (Y ⊗ X)
    rw [Category.id_comp, Category.comp_id]

variable {L : Type} {A : RangeAlphabet L}
variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]
  [Preadditive C] [Linear ℂ C] [MonoidalPreadditive C] [MonoidalLinear ℂ C]

variable (A) in
/-- **A realization of a range alphabet**: a braided functor on its words commuting with the
adjoint, with unitary tensor comparisons. -/
structure StrictDaggerReal (d : MonoidalDagger C) where
  /-- The functor on words. -/
  Φ : Obj A.F ⥤ C
  /-- It is braided. -/
  [braided : Φ.Braided]
  /-- It is additive. -/
  [additive : Φ.Additive]
  /-- It is linear. -/
  [linear : Φ.Linear ℂ]
  adjoint : ∀ {X Y : Obj A.F} (f : X ⟶ Y),
    Φ.map ((Obj.monoidalDagger A.F).adjoint f) = d.adjoint (Φ.map f)
  δ_unitary : ∀ X Y : Obj A.F,
    d.adjoint (Functor.OplaxMonoidal.δ Φ X Y) = Functor.LaxMonoidal.μ Φ X Y
  ε_unitary : d.adjoint (Functor.LaxMonoidal.ε Φ) = Functor.OplaxMonoidal.η Φ

attribute [instance] StrictDaggerReal.braided StrictDaggerReal.additive StrictDaggerReal.linear

attribute [local instance] karoubiLinear
attribute [local instance] IdempotentCompletion.monoidal
attribute [local instance] CompactOpening.karoubi_monoidal_preadditive
attribute [local instance] CompactOpening.karoubi_monoidal_linear
attribute [local instance] IdempotentCompletion.symmetric

variable (d : MonoidalDagger C) in
/-- The projection property of the dagger category is monoidal. -/
instance rangeOfDaggerMonoidal : (projectionProperty d.toComplexDagger).IsMonoidal :=
  DaggerKaroubi.projection_monoidal d

variable {d : MonoidalDagger C} (R : StrictDaggerReal A d)

/-- The realization extended to idempotents. -/
abbrev realKaroubi : Ranges A ⥤ Karoubi C :=
  (projectionProperty (Obj.complexDagger A.F)).ι ⋙ liftFunctor R.Φ

/-- The lift of the realization functor is braided. -/
instance realLiftBraided : (liftFunctor R.Φ).Braided :=
  liftFunctorBraided R.Φ

instance : (realKaroubi R).Braided := inferInstance

/-- The real Karoubi objects are self-adjoint projections. -/
theorem realKaroubi_selfAdjoint (X : Ranges A) :
    projectionProperty d.toComplexDagger ((realKaroubi R).obj X) := by
  change d.adjoint (R.Φ.map X.obj.p) = R.Φ.map X.obj.p
  exact (R.adjoint X.obj.p).symm.trans (congrArg R.Φ.map X.property)

variable (d) in
/-- **The self-adjoint ranges of the old category**, with the structure of its idempotent
completion. -/
def OldRanges : Type (max u v) := DaggerKaroubi d.toComplexDagger

instance : Category (OldRanges d) := inferInstanceAs (Category (DaggerKaroubi d.toComplexDagger))
instance : Preadditive (OldRanges d) := inferInstanceAs (Preadditive (DaggerKaroubi d.toComplexDagger))
instance : Linear ℂ (OldRanges d) := inferInstanceAs (Linear ℂ (DaggerKaroubi d.toComplexDagger))
instance : MonoidalCategory (OldRanges d) :=
  inferInstanceAs (MonoidalCategory (DaggerKaroubi d.toComplexDagger))
instance : SymmetricCategory (OldRanges d) :=
  inferInstanceAs (SymmetricCategory (DaggerKaroubi d.toComplexDagger))
instance : MonoidalPreadditive (OldRanges d) :=
  inferInstanceAs (MonoidalPreadditive (DaggerKaroubi d.toComplexDagger))
instance : MonoidalLinear ℂ (OldRanges d) :=
  inferInstanceAs (MonoidalLinear ℂ (DaggerKaroubi d.toComplexDagger))

variable (d) in
/-- If the unit is scalar simple, so is the unit of the old ranges. -/
theorem oldRanges_scalarSimple (unit : ScalarSimple (𝟙_ C)) : ScalarSimple (𝟙_ (OldRanges d)) :=
  Fibres.range_unit_scalarSimple d unit

variable (d) in
/-- The dagger of the self-adjoint ranges. -/
abbrev oldDagger : MonoidalDagger (OldRanges d) := DaggerKaroubi.monoidalDagger d

/-- **The realization on ranges**, into the self-adjoint ranges of the old category. -/
abbrev realRangeFunctor : Ranges A ⥤ OldRanges d :=
  (projectionProperty d.toComplexDagger).lift (realKaroubi R) (realKaroubi_selfAdjoint R)

instance : (realRangeFunctor R).Braided :=
  inferInstanceAs ((projectionProperty d.toComplexDagger).lift (realKaroubi R)
    (realKaroubi_selfAdjoint R)).Braided

/-- **The central realization on ranges**: the symmetry is its passage. -/
abbrev realCentral : Ranges A ⥤ Center (OldRanges d) :=
  realRangeFunctor R ⋙ Center.ofBraided _

instance : (realCentral R).Braided := by
  letI := centerOfBraidedBraided (OldRanges d)
  infer_instance

/-- The central image functor commutes with adjoints. -/
theorem realCentral_preserves {X Y : Ranges A} (f : X ⟶ Y) :
    (oldDagger d).adjoint ((centralImage (realCentral R)).map f) =
      (centralImage (realCentral R)).map ((rangeDagger A).adjoint f) := by
  apply DaggerKaroubi.underlying_injective d.toComplexDagger
  exact (R.adjoint f.hom.f).symm

/-- The unit comparison of the central image functor is unitary. -/
theorem realCentral_unitUnitary :
    (oldDagger d).adjoint (Functor.LaxMonoidal.ε (centralImage (realCentral R))) =
      Functor.OplaxMonoidal.η (centralImage (realCentral R)) := by
  apply DaggerKaroubi.underlying_injective d.toComplexDagger
  simp [centralImage, Functor.LaxMonoidal.comp_ε, Functor.OplaxMonoidal.comp_η]
  erw [Category.id_comp, Category.id_comp, Category.comp_id, Category.comp_id]
  change d.adjoint ((projectionProperty d.toComplexDagger).ι.map
      (Functor.LaxMonoidal.ε ((projectionProperty d.toComplexDagger).lift (realKaroubi R)
        (realKaroubi_selfAdjoint R)))).f =
    ((projectionProperty d.toComplexDagger).ι.map (Functor.OplaxMonoidal.η
      ((projectionProperty d.toComplexDagger).lift (realKaroubi R) (realKaroubi_selfAdjoint R)))).f
  rw [lift_ε, lift_η]
  simp [Functor.LaxMonoidal.comp_ε, Functor.OplaxMonoidal.comp_η, liftFunctorUnitIso]
  have h1 : (Functor.LaxMonoidal.ε (liftFunctor R.Φ)).f = Functor.LaxMonoidal.ε R.Φ :=
    Category.id_comp _
  have h2 : (Functor.OplaxMonoidal.η (Obj.complexDagger A.F).projectionProperty.ι).f = 𝟙 _ := rfl
  have h3 : (Functor.OplaxMonoidal.η (liftFunctor R.Φ)).f = Functor.OplaxMonoidal.η R.Φ :=
    (congrArg (· ≫ Functor.OplaxMonoidal.η R.Φ) (R.Φ.map_id _)).trans (Category.id_comp _)
  have e := (congrArg₂ (· ≫ ·) ((congrArg R.Φ.map h2).trans (R.Φ.map_id _)) h3).trans
    (Category.id_comp (Functor.OplaxMonoidal.η R.Φ))
  exact (congrArg d.adjoint h1).trans (R.ε_unitary.trans h3.symm)

/-- The tensor comparisons of the central image functor are unitary. -/
theorem realCentral_tensorUnitary (X Y : Ranges A) :
    (oldDagger d).adjoint
        (Functor.OplaxMonoidal.δ (centralImage (realCentral R)) X Y) =
      Functor.LaxMonoidal.μ (centralImage (realCentral R)) X Y := by
  apply DaggerKaroubi.underlying_injective d.toComplexDagger
  simp [centralImage, Functor.LaxMonoidal.comp_μ, Functor.OplaxMonoidal.comp_δ]
  erw [Category.id_comp, Category.id_comp, Category.comp_id, Category.comp_id]
  change d.adjoint ((projectionProperty d.toComplexDagger).ι.map
      (Functor.OplaxMonoidal.δ ((projectionProperty d.toComplexDagger).lift (realKaroubi R)
        (realKaroubi_selfAdjoint R)) X Y)).f =
    ((projectionProperty d.toComplexDagger).ι.map (Functor.LaxMonoidal.μ
      ((projectionProperty d.toComplexDagger).lift (realKaroubi R) (realKaroubi_selfAdjoint R)) X Y)).f
  rw [lift_δ, lift_μ]
  simp [Functor.LaxMonoidal.comp_μ, Functor.OplaxMonoidal.comp_δ, liftFunctorTensorIso]
  have h1 : (Functor.OplaxMonoidal.δ (liftFunctor R.Φ) X.obj Y.obj).f =
      R.Φ.map (X.obj.p ⊗ₘ Y.obj.p) ≫ Functor.OplaxMonoidal.δ R.Φ X.obj.X Y.obj.X := rfl
  have h2 : (Functor.LaxMonoidal.μ (liftFunctor R.Φ) X.obj Y.obj).f =
      (R.Φ.map X.obj.p ⊗ₘ R.Φ.map Y.obj.p) ≫ Functor.LaxMonoidal.μ R.Φ X.obj.X Y.obj.X := rfl
  have hp : (Obj.monoidalDagger A.F).adjoint (X.obj.p ⊗ₘ Y.obj.p) = X.obj.p ⊗ₘ Y.obj.p :=
    (adjoint_tensorHom _ _ _).trans (congrArg₂ (· ⊗ₘ ·) X.property Y.property)
  exact (congrArg d.adjoint h1).trans ((d.adjoint_comp _ _).trans
    ((congrArg₂ (· ≫ ·) (R.δ_unitary _ _) ((R.adjoint _).symm.trans (congrArg R.Φ.map hp))).trans
      ((Functor.LaxMonoidal.μ_natural R.Φ X.obj.p Y.obj.p).symm.trans h2.symm)))

/-- The comparison map of the central realization at two ranges is the image of the tensor
product of their projections followed by the comparison of `Φ`. -/
theorem underlying_δ (X Y : Ranges A) :
    DaggerKaroubi.underlying d.toComplexDagger
        (Functor.OplaxMonoidal.δ (centralImage (realCentral R)) X Y) =
      R.Φ.map (X.obj.p ⊗ₘ Y.obj.p) ≫ Functor.OplaxMonoidal.δ R.Φ X.obj.X Y.obj.X := by
  simp [centralImage, Functor.OplaxMonoidal.comp_δ]
  erw [Category.comp_id, Category.comp_id]
  change ((projectionProperty d.toComplexDagger).ι.map
      (Functor.OplaxMonoidal.δ ((projectionProperty d.toComplexDagger).lift (realKaroubi R)
        (realKaroubi_selfAdjoint R)) X Y)).f = _
  rw [lift_δ]
  simp [Functor.OplaxMonoidal.comp_δ, liftFunctorTensorIso]
  rfl

/-- The unit comparison of the central realization is that of `Φ`. -/
theorem underlying_ε :
    DaggerKaroubi.underlying d.toComplexDagger
        (Functor.LaxMonoidal.ε (centralImage (realCentral R))) =
      Functor.LaxMonoidal.ε R.Φ := by
  simp [centralImage, Functor.LaxMonoidal.comp_ε]
  erw [Category.id_comp, Category.id_comp]
  change ((projectionProperty d.toComplexDagger).ι.map
      (Functor.LaxMonoidal.ε ((projectionProperty d.toComplexDagger).lift (realKaroubi R)
        (realKaroubi_selfAdjoint R)))).f = _
  rw [lift_ε]
  simp [Functor.LaxMonoidal.comp_ε, liftFunctorUnitIso]
  exact Category.id_comp _

end SymPlGH.Tensor.Symmetry
