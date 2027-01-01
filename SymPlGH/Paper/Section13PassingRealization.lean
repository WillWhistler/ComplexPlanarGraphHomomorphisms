module

public import SymPlGH.Tensor.Symmetry.RealRealization
public import SymPlGH.Evaluation.Symmetric.ProjectionHalfBraiding
public import SymPlGH.Core.IdempotentCompletionCentralComparison

/-!
# A realization of ranges that passes a calculus which need not be symmetric

The setting of Lemma 13.33 with one-sided passages. The small calculus is the calculus of the words
of a range alphabet `A`; the large calculus is a monoidal linear dagger category `C`, which need
not be braided. The small calculus *passes* the large one when every word `U` has a unitary passage
`P_{U X} : U X ⟶ X U` through every object `X` of `C`, which passes a string one wire after the
other in either argument, commutes with the maps of both calculi, and is the symmetry of the small
calculus when `X` is a word. This is exactly a braided functor from the words into the centre of
`C`, together with the unitarity of the passages (`PassingRealization`).

The realization extends to the self-adjoint ranges of the words: a range `(U, p)` goes to the
range of the image of `p` among the self-adjoint ranges of `C`, and its passage through a range of
`C` is the passage of `U` compressed by the two projections (`passingObj`). These passages are
natural in both arguments, monoidal, unitary, and restrict to the symmetry of the ranges, so the
extension is a braided central functor (`passingCentral`), unitary for the daggers
(`passingCentral_preserves`, `passingCentral_unitUnitary`, `passingCentral_tensorUnitary`,
`passingCentral_passageUnitary`). It is used with the self-adjoint ranges of `C` as a category of
their own (`LargeRanges`, `largeCentral`), and its passage through a range `Z` of `C` is the passage
of the word through the carrier of `Z`, compressed by the two projections (`largeCentral_passage`).
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Paper.OneSided

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.General SymPlGH.CompactOpening
open SymPlGH.IdempotentCompletion SymPlGH.ComplexDagger SymPlGH.Tensor.Symmetry
open SymPlGH.Evaluation.Symmetric
open Functor.LaxMonoidal (ε μ)
open Functor.OplaxMonoidal (η δ)

universe u v

/-! ## Central objects of a monoidal full subcategory -/

section Restrict

variable {E : Type u} [Category.{v} E] [MonoidalCategory E] (P : ObjectProperty E) [P.IsMonoidal]

/-- A central object whose carrier lies in a monoidal full subcategory, as a central object of the
subcategory. -/
def restrictCentral (X : Center E) (hX : P X.1) : Center P.FullSubcategory :=
  ⟨⟨X.1, hX⟩, fullSubcategoryHalfBraiding P X.2⟩

/-- A central map between central objects with carriers in the subcategory is central there. -/
def restrictCentralHom {X Y : Center E} (hX : P X.1) (hY : P Y.1) (f : X ⟶ Y) :
    restrictCentral P X hX ⟶ restrictCentral P Y hY :=
  ⟨ObjectProperty.homMk f.f, fun U => ObjectProperty.hom_ext _ (f.comm U.obj)⟩

/-- The unit of the centre of the subcategory is the restriction of the unit of the centre. -/
def restrictCentralUnit : 𝟙_ (Center P.FullSubcategory) ⟶ restrictCentral P (𝟙_ (Center E)) P.prop_unit :=
  ⟨𝟙 _, fun U => ObjectProperty.hom_ext _ (by
    change (𝟙 (𝟙_ E) ▷ U.obj) ≫ ((λ_ U.obj).hom ≫ (ρ_ U.obj).inv) =
      ((λ_ U.obj).hom ≫ (ρ_ U.obj).inv) ≫ (U.obj ◁ 𝟙 (𝟙_ E))
    simp)⟩

/-- The tensor product of two restricted central objects is the restriction of their tensor product. -/
def restrictCentralTensor (X Y : Center E) (hX : P X.1) (hY : P Y.1) :
    restrictCentral P X hX ⊗ restrictCentral P Y hY ⟶
      restrictCentral P (X ⊗ Y) (P.prop_tensor hX hY) :=
  ⟨𝟙 _, fun U => ObjectProperty.hom_ext _ (by
    change (𝟙 (X.1 ⊗ Y.1) ▷ U.obj) ≫ ((X ⊗ Y).2.β U.obj).hom =
      ((α_ X.1 Y.1 U.obj).hom ≫ (X.1 ◁ (Y.2.β U.obj).hom) ≫ (α_ X.1 U.obj Y.1).inv ≫
        ((X.2.β U.obj).hom ▷ Y.1) ≫ (α_ U.obj X.1 Y.1).hom) ≫ (U.obj ◁ 𝟙 (X.1 ⊗ Y.1))
    simp)⟩

/-- A central map with an inverse is a central isomorphism: the inverse is central. -/
def centralIso {X Y : Center E} (f : X ⟶ Y) (g : Y.1 ⟶ X.1) (hfg : f.f ≫ g = 𝟙 _) (hgf : g ≫ f.f = 𝟙 _) :
    X ≅ Y where
  hom := f
  inv := ⟨g, fun U => by
    calc (g ▷ U) ≫ (X.2.β U).hom = (g ▷ U) ≫ (X.2.β U).hom ≫ (U ◁ f.f) ≫ (U ◁ g) := by
          rw [← MonoidalCategory.whiskerLeft_comp, hfg, MonoidalCategory.whiskerLeft_id, Category.comp_id]
      _ = (g ▷ U) ≫ (f.f ▷ U) ≫ (Y.2.β U).hom ≫ (U ◁ g) := by rw [← f.comm_assoc]
      _ = (Y.2.β U).hom ≫ (U ◁ g) := by
          rw [← comp_whiskerRight_assoc, hgf, id_whiskerRight, Category.id_comp]⟩
  hom_inv_id := Center.ext _ _ hfg
  inv_hom_id := Center.ext _ _ hgf

end Restrict

/-! ## The realization with passages -/

variable {L : Type} {A : RangeAlphabet L}
variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [Preadditive C] [Linear ℂ C] [MonoidalPreadditive C] [MonoidalLinear ℂ C]

variable (A) in
/-- **A realization of a range alphabet that passes a calculus.** The words of `A` are realized in
the monoidal dagger category `C` together with their passages through every object of `C`: a
braided functor `Ψ` into the centre of `C`. Its half-braidings `P_{U X}` pass a string one wire
after the other in either argument (the half-braiding is monoidal in `X`, and `Ψ` is monoidal), they
commute with the maps of both calculi (naturality in `X`, and the maps `Ψ a` are central), and at a
word `X` they are the symmetry of the words (`Ψ` is braided). The underlying functor is linear and
commutes with the adjoint, its tensor comparisons are unitary, and so are the passages. -/
structure PassingRealization (d : MonoidalDagger C) where
  /-- The words with their passages. -/
  Ψ : Obj A.F ⥤ Center C
  /-- At two words the passage is the symmetry. -/
  [braided : Ψ.Braided]
  /-- The underlying functor is additive. -/
  [additive : (Ψ ⋙ Center.forget C).Additive]
  /-- The underlying functor is linear. -/
  [linear : (Ψ ⋙ Center.forget C).Linear ℂ]
  adjoint : ∀ {X Y : Obj A.F} (f : X ⟶ Y),
    (Ψ.map ((Obj.monoidalDagger A.F).adjoint f)).f = d.adjoint (Ψ.map f).f
  δ_unitary : ∀ X Y : Obj A.F, d.adjoint (δ Ψ X Y).f = (μ Ψ X Y).f
  ε_unitary : d.adjoint (ε Ψ).f = (η Ψ).f
  passage_unitary : ∀ (X : Obj A.F) (Z : C), d.adjoint ((Ψ.obj X).2.β Z).hom = ((Ψ.obj X).2.β Z).inv

attribute [instance] PassingRealization.braided PassingRealization.additive PassingRealization.linear

attribute [local instance] karoubiLinear
attribute [local instance] IdempotentCompletion.monoidal
attribute [local instance] CompactOpening.karoubi_monoidal_preadditive
attribute [local instance] CompactOpening.karoubi_monoidal_linear

variable {d : MonoidalDagger C} (R : PassingRealization A d)

/-- The underlying realization of the words. -/
abbrev PassingRealization.Φ : Obj A.F ⥤ C := R.Ψ ⋙ Center.forget C

instance passingLiftMonoidal : (liftFunctor R.Φ).Monoidal := liftFunctorMonoidal R.Φ

/-- The realization extended to the idempotents of the words. -/
abbrev passingKaroubi : Ranges A ⥤ Karoubi C :=
  (projectionProperty (Obj.complexDagger A.F)).ι ⋙ liftFunctor R.Φ

theorem passingKaroubi_selfAdjoint (X : Ranges A) :
    projectionProperty d.toComplexDagger ((passingKaroubi R).obj X) := by
  change d.adjoint (R.Ψ.map X.obj.p).f = (R.Ψ.map X.obj.p).f
  exact (R.adjoint X.obj.p).symm.trans (congrArg (fun f => (R.Ψ.map f).f) X.property)

/-- **The realization on ranges**, into the self-adjoint ranges of `C`. -/
abbrev passingRange : Ranges A ⥤ DaggerKaroubi d.toComplexDagger :=
  (projectionProperty d.toComplexDagger).lift (passingKaroubi R) (passingKaroubi_selfAdjoint R)

/-! ## The passage of a range -/

theorem passing_adjoint_p (X : Ranges A) :
    d.adjoint (R.Φ.map X.obj.p) = R.Φ.map X.obj.p :=
  passingKaroubi_selfAdjoint R X

theorem passing_p_idem (X : Ranges A) :
    R.Φ.map X.obj.p ≫ R.Φ.map X.obj.p = R.Φ.map X.obj.p := by
  rw [← R.Φ.map_comp, X.obj.idem]

theorem passing_hw (X : Ranges A) :
    ((passingRange R).obj X).obj.p ≫ R.Φ.map X.obj.p = R.Φ.map X.obj.p :=
  passing_p_idem R X

theorem passing_hww (X : Ranges A) :
    R.Φ.map X.obj.p ≫ d.adjoint (R.Φ.map X.obj.p) = ((passingRange R).obj X).obj.p := by
  rw [passing_adjoint_p]
  exact passing_p_idem R X

theorem passing_he (X : Ranges A) (U : C) :
    ((d.adjoint (R.Φ.map X.obj.p) ≫ R.Φ.map X.obj.p) ▷ U) ≫ ((R.Ψ.obj X.obj.X).2.β U).hom =
      ((R.Ψ.obj X.obj.X).2.β U).hom ≫ (U ◁ (d.adjoint (R.Φ.map X.obj.p) ≫ R.Φ.map X.obj.p)) := by
  have e : d.adjoint (R.Φ.map X.obj.p) ≫ R.Φ.map X.obj.p = (R.Ψ.map X.obj.p).f := by
    rw [passing_adjoint_p, passing_p_idem]
    rfl
  have h := (R.Ψ.map X.obj.p).comm U
  rw [← e] at h
  exact h

/-- The isometric retract of the trivial corner of a word onto a range. -/
abbrev passingRetract (X : Ranges A) :
    Retract ((passingRange R).obj X) (trivialCorner d (R.Ψ.obj X.obj.X).1) :=
  isometryRetract (P := (passingRange R).obj X) (Z := (R.Ψ.obj X.obj.X).1) d (R.Φ.map X.obj.p) (passing_hw R X) (passing_hww R X)

theorem passingRetract_comm (X : Ranges A) (V : DaggerKaroubi d.toComplexDagger) :
    (((passingRetract R X).r ≫ (passingRetract R X).i) ▷ V) ≫
        ((cornerCentral d (R.Ψ.obj X.obj.X).2).2.β V).hom =
      ((cornerCentral d (R.Ψ.obj X.obj.X).2).2.β V).hom ≫
        (V ◁ ((passingRetract R X).r ≫ (passingRetract R X).i)) :=
  isometryRetract_comm (P := (passingRange R).obj X) (Z := (R.Ψ.obj X.obj.X).1) d (R.Ψ.obj X.obj.X).2 (R.Φ.map X.obj.p)
    (passing_hw R X) (passing_hww R X) (passing_he R X) V

/-- **The passage of a range**: the passage of its word compressed by its projection. -/
abbrev passingObj (X : Ranges A) : Center (DaggerKaroubi d.toComplexDagger) :=
  ⟨(passingRange R).obj X,
    retractHalfBraiding (cornerCentral d (R.Ψ.obj X.obj.X).2) (passingRetract R X) (passingRetract_comm R X)⟩

/-- The trivial corner of the carrier of a word, with the passage of the word. -/
abbrev wordCorner (U : Obj A.F) : Center (DaggerKaroubi d.toComplexDagger) :=
  cornerCentral d (R.Ψ.obj U).2

/-- A central map is central between the trivial corners. -/
def cornerCentralHom {B D : Center C} (f : B ⟶ D) : cornerCentral d B.2 ⟶ cornerCentral d D.2 :=
  restrictCentralHom (projectionProperty d.toComplexDagger) (trivialCorner d B.1).property
    (trivialCorner d D.1).property ((centralInclusion (C := C)).map f)

/-- A map of words is central between their trivial corners. -/
abbrev wordCornerHom {U W : Obj A.F} (f : R.Ψ.obj U ⟶ R.Ψ.obj W) : wordCorner R U ⟶ wordCorner R W :=
  cornerCentralHom f

theorem cornerCentralHom_f {B D : Center C} (f : B ⟶ D) :
    (cornerCentralHom (d := d) f).f.hom.f = f.f := rfl

/-- The inclusion of a range into the trivial corner of its word is central. -/
def passingIncl (X : Ranges A) : passingObj R X ⟶ wordCorner R X.obj.X :=
  centralRetractInclusion (cornerCentral d (R.Ψ.obj X.obj.X).2) (passingRetract R X) (passingRetract_comm R X)

/-- The retraction of the trivial corner of a word onto a range is central. -/
def passingRetr (X : Ranges A) : wordCorner R X.obj.X ⟶ passingObj R X :=
  centralRetractRetraction (cornerCentral d (R.Ψ.obj X.obj.X).2) (passingRetract R X) (passingRetract_comm R X)

theorem passingIncl_f (X : Ranges A) :
    (passingIncl R X).f.hom.f = R.Φ.map X.obj.p := rfl

theorem passingRetr_f (X : Ranges A) :
    (passingRetr R X).f.hom.f = R.Φ.map X.obj.p :=
  passing_adjoint_p R X

theorem wordCornerHom_f {U W : Obj A.F} (f : R.Ψ.obj U ⟶ R.Ψ.obj W) :
    (wordCornerHom R f).f.hom.f = f.f := rfl

/-- The map of ranges, as the composite of central maps. -/
theorem passing_map_eq {X Y : Ranges A} (f : X ⟶ Y) :
    (passingIncl R X ≫ wordCornerHom R (R.Ψ.map f.hom.f) ≫ passingRetr R Y).f =
      (passingRange R).map f := by
  apply ObjectProperty.hom_ext
  apply Karoubi.hom_ext
  change (passingIncl R X).f.hom.f ≫ (wordCornerHom R (R.Ψ.map f.hom.f)).f.hom.f ≫
    (passingRetr R Y).f.hom.f = R.Φ.map f.hom.f
  rw [passingIncl_f, wordCornerHom_f, passingRetr_f]
  change R.Φ.map X.obj.p ≫ R.Φ.map f.hom.f ≫ R.Φ.map Y.obj.p = R.Φ.map f.hom.f
  rw [← R.Φ.map_comp, ← R.Φ.map_comp, Karoubi.comp_p, Karoubi.p_comp]

/-- The map of a range is central. -/
def passingMap {X Y : Ranges A} (f : X ⟶ Y) : passingObj R X ⟶ passingObj R Y :=
  ⟨(passingRange R).map f, fun V => by
    have h := (passingIncl R X ≫ wordCornerHom R (R.Ψ.map f.hom.f) ≫ passingRetr R Y).comm V
    rwa [passing_map_eq] at h⟩

/-- **The central realization of the ranges.** -/
abbrev passingCentral : Ranges A ⥤ Center (DaggerKaroubi d.toComplexDagger) where
  obj := passingObj R
  map := passingMap R
  map_id X := Center.ext _ _ ((passingRange R).map_id X)
  map_comp f g := Center.ext _ _ ((passingRange R).map_comp f g)

/-! ## The tensor structure -/

/-- The trivial corner of the unit with the passage of the unit. -/
def cornerUnit : 𝟙_ (Center (DaggerKaroubi d.toComplexDagger)) ⟶ cornerCentral d (𝟙_ (Center C)).2 :=
  restrictCentralUnit (projectionProperty d.toComplexDagger) ≫
    restrictCentralHom (projectionProperty d.toComplexDagger) _ (trivialCorner d (𝟙_ C)).property
      (ε (centralInclusion (C := C)))

/-- The trivial corners of two central objects tensor to the trivial corner of their tensor product. -/
def cornerTensor (B D : Center C) :
    cornerCentral d B.2 ⊗ cornerCentral d D.2 ⟶ cornerCentral d (B ⊗ D).2 :=
  restrictCentralTensor (projectionProperty d.toComplexDagger) (includeCentral B) (includeCentral D)
      (trivialCorner d B.1).property (trivialCorner d D.1).property ≫
    restrictCentralHom (projectionProperty d.toComplexDagger) _ (trivialCorner d (B ⊗ D).1).property
      (μ (centralInclusion (C := C)) B D)

theorem cornerUnit_f : (cornerUnit (d := d)).f.hom.f = 𝟙 (𝟙_ C) := by
  change 𝟙 (𝟙_ C) ≫ 𝟙 (𝟙_ C) = 𝟙 (𝟙_ C)
  exact Category.id_comp _

theorem cornerTensor_f (B D : Center C) : (cornerTensor (d := d) B D).f.hom.f = 𝟙 (B.1 ⊗ D.1) := by
  change (𝟙 B.1 ⊗ₘ 𝟙 D.1) ≫ (includeTensorIso B.1 D.1).hom.f = 𝟙 (B.1 ⊗ D.1)
  rw [includeTensorIso_hom_f, id_tensorHom_id, Category.comp_id]

theorem passing_Φ_ε : ε R.Φ = (ε R.Ψ).f := by
  simp only [Functor.LaxMonoidal.comp_ε, Center.forget_ε]
  exact Category.id_comp _

theorem passing_Φ_μ (U W : Obj A.F) : μ R.Φ U W = (μ R.Ψ U W).f := by
  simp only [Functor.LaxMonoidal.comp_μ, Center.forget_μ]
  exact Category.id_comp _

theorem passing_Φ_η : η R.Φ = (η R.Ψ).f := by
  simp only [Functor.OplaxMonoidal.comp_η, Center.forget_η]
  exact Category.comp_id _

theorem passing_Φ_δ (U W : Obj A.F) : δ R.Φ U W = (δ R.Ψ U W).f := by
  simp only [Functor.OplaxMonoidal.comp_δ, Center.forget_δ]
  exact Category.comp_id _

theorem passing_ε_f : (ε (passingRange R)).hom.f = ε R.Φ := by
  change ((projectionProperty d.toComplexDagger).ι.map (ε (passingRange R))).f = _
  rw [lift_ε]
  change (ε (liftFunctor R.Φ)).f ≫ R.Φ.map (𝟙 _) = _
  erw [R.Φ.map_id, Category.comp_id]
  exact Category.id_comp _

theorem passing_μ_f (X Y : Ranges A) :
    (μ (passingRange R) X Y).hom.f = (R.Φ.map X.obj.p ⊗ₘ R.Φ.map Y.obj.p) ≫ μ R.Φ X.obj.X Y.obj.X := by
  change ((projectionProperty d.toComplexDagger).ι.map (μ (passingRange R) X Y)).f = _
  rw [lift_μ]
  change ((R.Φ.map X.obj.p ⊗ₘ R.Φ.map Y.obj.p) ≫ μ R.Φ X.obj.X Y.obj.X) ≫
    R.Φ.map (X.obj.p ⊗ₘ Y.obj.p) = _
  rw [Category.assoc, ← Functor.LaxMonoidal.μ_natural, ← Category.assoc, tensorHom_comp_tensorHom,
    ← R.Φ.map_comp, ← R.Φ.map_comp, X.obj.idem, Y.obj.idem]

theorem passingObj_β_f (X : Ranges A) (V : DaggerKaroubi d.toComplexDagger) :
    ((passingObj R X).2.β V).hom.hom.f =
      (R.Φ.map X.obj.p ⊗ₘ V.obj.p) ≫ ((R.Ψ.obj X.obj.X).2.β V.obj.X).hom ≫ (V.obj.p ⊗ₘ R.Φ.map X.obj.p) := by
  change (R.Φ.map X.obj.p ⊗ₘ V.obj.p) ≫ ((𝟙 _ ⊗ₘ V.obj.p) ≫ ((R.Ψ.obj X.obj.X).2.β V.obj.X).hom) ≫
    (V.obj.p ⊗ₘ d.adjoint (R.Φ.map X.obj.p)) = _
  erw [passing_adjoint_p]
  simp only [Category.assoc]
  rw [← Category.assoc (R.Φ.map X.obj.p ⊗ₘ V.obj.p), tensorHom_comp_tensorHom,
    Category.comp_id, V.obj.idem]

/-- The unit comparison of the ranges is a composite of central maps. -/
theorem passing_unit_eq :
    (cornerUnit ≫ cornerCentralHom (ε R.Ψ) ≫ passingRetr R (𝟙_ (Ranges A))).f = ε (passingRange R) := by
  apply ObjectProperty.hom_ext
  apply Karoubi.hom_ext
  change (cornerUnit (d := d)).f.hom.f ≫ (cornerCentralHom (d := d) (ε R.Ψ)).f.hom.f ≫
    (passingRetr R (𝟙_ (Ranges A))).f.hom.f = (ε (passingRange R)).hom.f
  rw [cornerUnit_f, cornerCentralHom_f, passingRetr_f, passing_ε_f, passing_Φ_ε]
  erw [Category.id_comp]
  change (ε R.Ψ).f ≫ R.Φ.map (𝟙 _) = _
  erw [R.Φ.map_id, Category.comp_id]

/-- The tensor comparison of the ranges is a composite of central maps. -/
theorem passing_tensor_eq (X Y : Ranges A) :
    ((passingIncl R X ⊗ₘ passingIncl R Y) ≫ cornerTensor (R.Ψ.obj X.obj.X) (R.Ψ.obj Y.obj.X) ≫
      cornerCentralHom (μ R.Ψ X.obj.X Y.obj.X) ≫ passingRetr R (X ⊗ Y)).f = μ (passingRange R) X Y := by
  apply ObjectProperty.hom_ext
  apply Karoubi.hom_ext
  change (R.Φ.map X.obj.p ⊗ₘ R.Φ.map Y.obj.p) ≫ (cornerTensor (d := d) (R.Ψ.obj X.obj.X)
      (R.Ψ.obj Y.obj.X)).f.hom.f ≫ (cornerCentralHom (d := d) (μ R.Ψ X.obj.X Y.obj.X)).f.hom.f ≫
    (passingRetr R (X ⊗ Y)).f.hom.f = (μ (passingRange R) X Y).hom.f
  rw [cornerTensor_f, cornerCentralHom_f, passingRetr_f, passing_μ_f, ← passing_Φ_μ]
  erw [Category.id_comp]
  change (R.Φ.map X.obj.p ⊗ₘ R.Φ.map Y.obj.p) ≫ μ R.Φ X.obj.X Y.obj.X ≫ R.Φ.map (X.obj.p ⊗ₘ Y.obj.p) = _
  erw [← Functor.LaxMonoidal.μ_natural, ← Category.assoc, tensorHom_comp_tensorHom,
    ← R.Φ.map_comp, ← R.Φ.map_comp, X.obj.idem, Y.obj.idem]

/-- The unit comparison of the central realization. -/
def passingεIso : 𝟙_ (Center (DaggerKaroubi d.toComplexDagger)) ≅ passingObj R (𝟙_ (Ranges A)) :=
  let f : 𝟙_ (Center (DaggerKaroubi d.toComplexDagger)) ⟶ passingObj R (𝟙_ (Ranges A)) :=
    ⟨ε (passingRange R), fun V => by
      have h := (cornerUnit ≫ cornerCentralHom (ε R.Ψ) ≫ passingRetr R (𝟙_ (Ranges A))).comm V
      rwa [passing_unit_eq] at h⟩
  centralIso f (η (passingRange R)) (Functor.Monoidal.ε_η _) (Functor.Monoidal.η_ε _)

/-- The tensor comparison of the central realization. -/
def passingμIso (X Y : Ranges A) : passingObj R X ⊗ passingObj R Y ≅ passingObj R (X ⊗ Y) :=
  let f : passingObj R X ⊗ passingObj R Y ⟶ passingObj R (X ⊗ Y) :=
    ⟨μ (passingRange R) X Y, fun V => by
      have h := ((passingIncl R X ⊗ₘ passingIncl R Y) ≫ cornerTensor (R.Ψ.obj X.obj.X) (R.Ψ.obj Y.obj.X) ≫
        cornerCentralHom (μ R.Ψ X.obj.X Y.obj.X) ≫ passingRetr R (X ⊗ Y)).comm V
      rwa [passing_tensor_eq] at h⟩
  centralIso f (δ (passingRange R) X Y) (Functor.Monoidal.μ_δ _ _ _) (Functor.Monoidal.δ_μ _ _ _)

/-- The central realization preserves the unit and the tensor product. -/
def passingCoreMonoidal : (passingCentral R).CoreMonoidal where
  εIso := passingεIso R
  μIso := passingμIso R
  μIso_hom_natural_left f X' := by
    apply Center.ext
    exact Functor.LaxMonoidal.μ_natural_left (passingRange R) f X'
  μIso_hom_natural_right X' f := by
    apply Center.ext
    exact Functor.LaxMonoidal.μ_natural_right (passingRange R) X' f
  associativity X Y Z := by
    apply Center.ext
    exact Functor.LaxMonoidal.associativity (passingRange R) X Y Z
  left_unitality X := by
    apply Center.ext
    exact Functor.LaxMonoidal.left_unitality (passingRange R) X
  right_unitality X := by
    apply Center.ext
    exact Functor.LaxMonoidal.right_unitality (passingRange R) X

instance passingCentralMonoidal : (passingCentral R).Monoidal := (passingCoreMonoidal R).toMonoidal

/-- The passages of two words restrict to their symmetry. -/
theorem passing_braided (U W : Obj A.F) :
    μ R.Φ U W ≫ R.Φ.map (β_ U W).hom = ((R.Ψ.obj U).2.β (R.Φ.obj W)).hom ≫ μ R.Φ W U := by
  rw [passing_Φ_μ, passing_Φ_μ]
  exact congrArg Center.Hom.f (Functor.Braided.braided (F := R.Ψ) U W)

instance passingCentralBraided : (passingCentral R).Braided where
  braided X Y := by
    apply Center.ext
    apply ObjectProperty.hom_ext
    apply Karoubi.hom_ext
    change (μ (passingRange R) X Y).hom.f ≫ R.Φ.map (β_ X Y).hom.hom.f =
      ((passingObj R X).2.β (passingObj R Y).1).hom.hom.f ≫ (μ (passingRange R) Y X).hom.f
    rw [passing_μ_f, passing_μ_f, passingObj_β_f]
    change ((R.Φ.map X.obj.p ⊗ₘ R.Φ.map Y.obj.p) ≫ μ R.Φ X.obj.X Y.obj.X) ≫
        R.Φ.map ((X.obj.p ⊗ₘ Y.obj.p) ≫ (β_ X.obj.X Y.obj.X).hom) =
      ((R.Φ.map X.obj.p ⊗ₘ R.Φ.map Y.obj.p) ≫ ((R.Ψ.obj X.obj.X).2.β (R.Φ.obj Y.obj.X)).hom ≫
        (R.Φ.map Y.obj.p ⊗ₘ R.Φ.map X.obj.p)) ≫
          (R.Φ.map Y.obj.p ⊗ₘ R.Φ.map X.obj.p) ≫ μ R.Φ Y.obj.X X.obj.X
    have e1 : (R.Φ.map Y.obj.p ⊗ₘ R.Φ.map X.obj.p) ≫ (R.Φ.map Y.obj.p ⊗ₘ R.Φ.map X.obj.p) =
        R.Φ.map Y.obj.p ⊗ₘ R.Φ.map X.obj.p := by
      rw [tensorHom_comp_tensorHom, passing_p_idem, passing_p_idem]
    have e2 := Functor.LaxMonoidal.μ_natural R.Φ Y.obj.p X.obj.p
    have e3 := BraidedCategory.braiding_naturality X.obj.p Y.obj.p
    simp only [Category.assoc]
    rw [← Category.assoc (R.Φ.map Y.obj.p ⊗ₘ R.Φ.map X.obj.p) (R.Φ.map Y.obj.p ⊗ₘ R.Φ.map X.obj.p), e1, e2,
      ← Category.assoc ((R.Ψ.obj X.obj.X).2.β (R.Φ.obj Y.obj.X)).hom, ← passing_braided, Category.assoc,
      ← R.Φ.map_comp, ← e3]

theorem passingCentral_ε_f : (ε (passingCentral R)).f = ε (passingRange R) := rfl

theorem passingCentral_μ_f (X Y : Ranges A) : (μ (passingCentral R) X Y).f = μ (passingRange R) X Y := rfl

theorem passingCentral_η_f : (η (passingCentral R)).f = η (passingRange R) := rfl

theorem passingCentral_δ_f (X Y : Ranges A) : (δ (passingCentral R) X Y).f = δ (passingRange R) X Y := rfl

/-! ## Unitarity -/

theorem passing_η_f : (η (passingRange R)).hom.f = η R.Φ := by
  change ((projectionProperty d.toComplexDagger).ι.map (η (passingRange R))).f = _
  rw [lift_η]
  change R.Φ.map (𝟙 _) ≫ (η (liftFunctor R.Φ)).f = _
  erw [R.Φ.map_id, Category.id_comp]
  exact (congrArg (· ≫ η R.Φ) (R.Φ.map_id _)).trans (Category.id_comp _)

theorem passing_δ_f (X Y : Ranges A) :
    (δ (passingRange R) X Y).hom.f = R.Φ.map (X.obj.p ⊗ₘ Y.obj.p) ≫ δ R.Φ X.obj.X Y.obj.X := by
  change ((projectionProperty d.toComplexDagger).ι.map (δ (passingRange R) X Y)).f = _
  rw [lift_δ]
  change R.Φ.map (X.obj.p ⊗ₘ Y.obj.p) ≫ R.Φ.map (X.obj.p ⊗ₘ Y.obj.p) ≫ δ R.Φ X.obj.X Y.obj.X = _
  erw [← Category.assoc, ← R.Φ.map_comp, tensorHom_comp_tensorHom, X.obj.idem, Y.obj.idem]

theorem passingCentral_preserves {X Y : Ranges A} (f : X ⟶ Y) :
    (DaggerKaroubi.monoidalDagger d).adjoint ((centralImage (passingCentral R)).map f) =
      (centralImage (passingCentral R)).map ((rangeDagger A).adjoint f) := by
  apply DaggerKaroubi.underlying_injective d.toComplexDagger
  exact (R.adjoint f.hom.f).symm

theorem passingCentral_unitUnitary :
    (DaggerKaroubi.monoidalDagger d).adjoint (ε (centralImage (passingCentral R))) =
      η (centralImage (passingCentral R)) := by
  apply DaggerKaroubi.underlying_injective d.toComplexDagger
  change d.adjoint (𝟙 _ ≫ (ε (passingCentral R)).f.hom.f) = (η (passingCentral R)).f.hom.f ≫ 𝟙 _
  rw [Category.id_comp, Category.comp_id, passingCentral_ε_f, passingCentral_η_f, passing_ε_f, passing_η_f,
    passing_Φ_ε]
  erw [R.ε_unitary, passing_Φ_η]

theorem passingCentral_tensorUnitary (X Y : Ranges A) :
    (DaggerKaroubi.monoidalDagger d).adjoint (δ (centralImage (passingCentral R)) X Y) =
      μ (centralImage (passingCentral R)) X Y := by
  apply DaggerKaroubi.underlying_injective d.toComplexDagger
  simp only [centralImage, Functor.LaxMonoidal.comp_μ, Functor.OplaxMonoidal.comp_δ, Center.forget_μ,
    Center.forget_δ]
  erw [Category.id_comp, Category.comp_id]
  change d.adjoint (δ (passingCentral R) X Y).f.hom.f = (μ (passingCentral R) X Y).f.hom.f
  rw [passingCentral_μ_f, passingCentral_δ_f, passing_μ_f, passing_δ_f, d.adjoint_comp, passing_Φ_δ]
  erw [R.δ_unitary]
  rw [← passing_Φ_μ]
  have hp : (Obj.monoidalDagger A.F).adjoint (X.obj.p ⊗ₘ Y.obj.p) = X.obj.p ⊗ₘ Y.obj.p :=
    (adjoint_tensorHom _ _ _).trans (congrArg₂ (· ⊗ₘ ·) X.property Y.property)
  have ha : d.adjoint (R.Φ.map (X.obj.p ⊗ₘ Y.obj.p)) = R.Φ.map (X.obj.p ⊗ₘ Y.obj.p) :=
    (R.adjoint _).symm.trans (congrArg (fun f => (R.Ψ.map f).f) hp)
  erw [ha]
  exact (Functor.LaxMonoidal.μ_natural R.Φ X.obj.p Y.obj.p).symm

/-- **The passages of the ranges are unitary.** -/
theorem passingCentral_passageUnitary (X : Ranges A) (V : DaggerKaroubi d.toComplexDagger) :
    (DaggerKaroubi.monoidalDagger d).adjoint (centralPassage (passingCentral R) X V).hom =
      (centralPassage (passingCentral R) X V).inv :=
  retractHalfBraiding_unitary (DaggerKaroubi.monoidalDagger d) (cornerCentral d (R.Ψ.obj X.obj.X).2)
    (cornerHalfBraiding_unitary d (R.Ψ.obj X.obj.X).2 (R.passage_unitary X.obj.X))
    (passingRetract R X) (passingRetract_comm R X) rfl V

/-! ## The self-adjoint ranges of the large calculus -/

variable (d) in
/-- **The self-adjoint ranges of the large calculus**, with the structure of its idempotent
completion. -/
def LargeRanges : Type (max u v) := DaggerKaroubi d.toComplexDagger

instance : Category (LargeRanges d) := inferInstanceAs (Category (DaggerKaroubi d.toComplexDagger))
instance : Preadditive (LargeRanges d) := inferInstanceAs (Preadditive (DaggerKaroubi d.toComplexDagger))
instance : Linear ℂ (LargeRanges d) := inferInstanceAs (Linear ℂ (DaggerKaroubi d.toComplexDagger))
instance : MonoidalCategory (LargeRanges d) :=
  inferInstanceAs (MonoidalCategory (DaggerKaroubi d.toComplexDagger))
instance : MonoidalPreadditive (LargeRanges d) :=
  inferInstanceAs (MonoidalPreadditive (DaggerKaroubi d.toComplexDagger))
instance : MonoidalLinear ℂ (LargeRanges d) :=
  inferInstanceAs (MonoidalLinear ℂ (DaggerKaroubi d.toComplexDagger))

variable (d) in
/-- The dagger of the self-adjoint ranges of the large calculus. -/
abbrev largeDagger : MonoidalDagger (LargeRanges d) := DaggerKaroubi.monoidalDagger d

/-- **The central realization of the ranges**, into the centre of the self-adjoint ranges of the
large calculus: a range goes to the range of its image projection, with the compressed passages. -/
def largeCentral : Ranges A ⥤ Center (LargeRanges d) := passingCentral R

instance largeCentralBraided : (largeCentral R).Braided := inferInstanceAs ((passingCentral R).Braided)

theorem largeCentral_preserves {X Y : Ranges A} (f : X ⟶ Y) :
    (largeDagger d).adjoint ((centralImage (largeCentral R)).map f) =
      (centralImage (largeCentral R)).map ((rangeDagger A).adjoint f) :=
  passingCentral_preserves R f

theorem largeCentral_unitUnitary :
    (largeDagger d).adjoint (ε (centralImage (largeCentral R))) = η (centralImage (largeCentral R)) :=
  passingCentral_unitUnitary R

theorem largeCentral_tensorUnitary (X Y : Ranges A) :
    (largeDagger d).adjoint (δ (centralImage (largeCentral R)) X Y) = μ (centralImage (largeCentral R)) X Y :=
  passingCentral_tensorUnitary R X Y

/-- **The passages of the ranges are unitary.** -/
theorem largeCentral_passageUnitary (X : Ranges A) (V : LargeRanges d) :
    (largeDagger d).adjoint (centralPassage (largeCentral R) X V).hom = (centralPassage (largeCentral R) X V).inv :=
  passingCentral_passageUnitary R X V

/-- **The passage of a range through a self-adjoint range `Z` of the large calculus** is the passage
of its word through the carrier of `Z`, compressed by the projections of the range and of `Z`. -/
theorem largeCentral_passage (X : Ranges A) (Z : DaggerKaroubi d.toComplexDagger) :
    DaggerKaroubi.underlying d.toComplexDagger (centralPassage (largeCentral R) X Z).hom =
      (R.Φ.map X.obj.p ⊗ₘ Z.obj.p) ≫ ((R.Ψ.obj X.obj.X).2.β Z.obj.X).hom ≫ (Z.obj.p ⊗ₘ R.Φ.map X.obj.p) :=
  passingObj_β_f R X Z

theorem largeCentral_map {X Y : Ranges A} (f : X ⟶ Y) :
    DaggerKaroubi.underlying d.toComplexDagger ((centralImage (largeCentral R)).map f) = R.Φ.map f.hom.f :=
  rfl

end SymPlGH.Paper.OneSided
