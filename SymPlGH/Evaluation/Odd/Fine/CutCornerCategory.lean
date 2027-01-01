module

public import SymPlGH.Evaluation.Odd.Fine.CutCornerCore
public import SymPlGH.Decision.Spaces.Pair.Corner

@[expose] public section

attribute [local simp] Function.swap

/-!
# The corner of the natural category of a cut at a component Lemma 15.17; Section 44

On every simple component of the endomorphisms of the unit the symmetric
family has a simple unit (Lemma 15.16), on one common unit component (Lemma 15.17); the natural category
`Tc` and its simple-unit corners, and in the actual corner at `o` the full target `T = o T_c o`,
which has simple unit (Section 44).

* `Corner.und`: the underlying arrow of an arrow of the corner of a projection of the unit, with its values on
  composites, identities, tensor products, whiskerings, the associator, the restricted unitors, adjoints, sums and
  scalar multiples (`Corner.und_comp`, …); `Corner.homMk`: the arrow of the corner with a given underlying arrow
  absorbing the two projections.
* `natural_of_unitCommutes`: a closed arrow acting equally on both sides of the object of a detector is natural for
  it (`VacuumCrossingsCore.natural_unit_iff` with the converse at the strands of a cut).
* For the crossings of the vacua of a cut up to the closed arrows (`VacuumCrossingsCore`) and a component `o`
  (`VacuumCrossingsCore.Component`): `compNat`, the component as a closed arrow of the natural category of the two
  strands (`NaturalCat`); `CutCorner`, the corner of the natural category at it; `cund`, the ambient arrow of an
  arrow of the corner; `cutObj`, the range `(X, o X)` of an object on which `o` acts equally on both sides, and
  `cutHom`, the cut `o f` of an arrow natural for both strands between such objects.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

/-! ### The underlying arrows of the corner of a projection of the unit -/

namespace SymPlGH.Decision.Spaces.Pair.Corner

open CategoryTheory MonoidalCategory Idempotents SymPlGH.CompactOpening SymPlGH.ComplexDagger
  SymPlGH.IdempotentCompletion

universe u v

variable {B : Type u} [Category.{v} B] [MonoidalCategory B] [Preadditive B] [Linear ℂ B]
  [MonoidalPreadditive B] [MonoidalLinear ℂ B] {d : MonoidalDagger B} {o : 𝟙_ B ⟶ 𝟙_ B} [Fact (UnitProj d o)]

attribute [local instance] karoubiLinear IdempotentCompletion.monoidal CompactOpening.karoubi_monoidal_preadditive
  CompactOpening.karoubi_monoidal_linear Corner.monoidal

/-- The underlying arrow of an arrow of the corner. -/
abbrev und {X Y : Corner d o} (f : X ⟶ Y) : X.obj.obj.X ⟶ Y.obj.obj.X := f.hom.hom.f

/-- Corner maps are determined by their underlying maps. -/
theorem und_ext {X Y : Corner d o} {f g : X ⟶ Y} (h : und f = und g) : f = g := hom_ext' h

/-- The projection of the source fixes the underlying map of a corner map. -/
theorem p_und {X Y : Corner d o} (f : X ⟶ Y) : X.obj.obj.p ≫ und f = und f := Karoubi.p_comp f.hom.hom

/-- The projection of the target fixes the underlying map of a corner map. -/
theorem und_p {X Y : Corner d o} (f : X ⟶ Y) : und f ≫ Y.obj.obj.p = und f := Karoubi.comp_p f.hom.hom

/-- The underlying map of a composite in the corner is the composite. -/
theorem und_comp {X Y Z : Corner d o} (f : X ⟶ Y) (g : Y ⟶ Z) : und (f ≫ g) = und f ≫ und g := rfl

/-- The underlying map of an identity in the corner is the projection. -/
theorem und_id (X : Corner d o) : und (𝟙 X) = X.obj.obj.p := rfl

/-- The underlying map of a tensor product in the corner is the tensor product. -/
theorem und_tensorHom {X Y X' Y' : Corner d o} (f : X ⟶ Y) (g : X' ⟶ Y') : und (f ⊗ₘ g) = und f ⊗ₘ und g := rfl

/-- The underlying map of a left whiskering in the corner is the tensor of the projection with the
    underlying map. -/
theorem und_whiskerLeft (X : Corner d o) {Y Z : Corner d o} (f : Y ⟶ Z) :
    und (X ◁ f) = X.obj.obj.p ⊗ₘ und f := rfl

/-- The underlying map of a right whiskering in the corner is the tensor of the underlying map with
    the projection. -/
theorem und_whiskerRight {Y Z : Corner d o} (f : Y ⟶ Z) (X : Corner d o) :
    und (f ▷ X) = und f ⊗ₘ X.obj.obj.p := rfl

/-- The underlying map of the inverse associator in the corner is the tensor of the three
    projections followed by the inverse associator. -/
theorem und_associator_inv (X Y Z : Corner d o) :
    und (α_ X Y Z).inv = (X.obj.obj.p ⊗ₘ (Y.obj.obj.p ⊗ₘ Z.obj.obj.p)) ≫ (α_ _ _ _).inv := rfl

/-- The underlying map of the inverse left unitor in the corner is the projection followed by the
    inverse left unitor. -/
theorem und_leftUnitor_inv (X : Corner d o) : und (λ_ X).inv = X.obj.obj.p ≫ (λ_ _).inv := rfl

/-- The underlying map of the inverse right unitor in the corner is the projection followed by the
    inverse right unitor. -/
theorem und_rightUnitor_inv (X : Corner d o) : und (ρ_ X).inv = X.obj.obj.p ≫ (ρ_ _).inv := rfl

/-- The underlying map of an adjoint in the corner is the adjoint. -/
theorem und_adjoint {X Y : Corner d o} (f : X ⟶ Y) :
    und ((Corner.dagger (d := d) (o := o)).adjoint f) = d.adjoint (und f) := rfl

/-- The underlying map of a sum in the corner is the sum. -/
theorem und_add {X Y : Corner d o} (f g : X ⟶ Y) : und (f + g) = und f + und g := rfl

/-- The underlying map of a scalar multiple in the corner is the scalar multiple. -/
theorem und_smul {X Y : Corner d o} (c : ℂ) (f : X ⟶ Y) : und (c • f) = c • und f := rfl

/-- The projection of the unit of the corner is `o`. -/
theorem unit_p : (𝟙_ (Corner d o)).obj.obj.p = o := rfl

/-- **The arrow of the corner with a given underlying arrow** absorbing the two projections. -/
def homMk {X Y : Corner d o} (f : X.obj.obj.X ⟶ Y.obj.obj.X) (h : X.obj.obj.p ≫ f ≫ Y.obj.obj.p = f) : X ⟶ Y :=
  ObjectProperty.homMk (ObjectProperty.homMk ⟨f, h⟩)

/-- **The action of the projection on an object of the corner is absorbed on the left.** -/
theorem lact_p (X : Corner d o) : lact o X.obj.obj.X ≫ X.obj.obj.p = X.obj.obj.p := by
  have h := X.property.1
  have e : (o ⊗ₘ X.obj.obj.p) = (o ▷ X.obj.obj.X) ≫ (𝟙_ B ◁ X.obj.obj.p) := MonoidalCategory.tensorHom_def _ _
  rw [e, Category.assoc, leftUnitor_naturality] at h
  unfold lact
  rw [Category.assoc, Category.assoc, h, Iso.inv_hom_id_assoc]

/-- **The action of the projection on an object of the corner is absorbed on the right.** -/
theorem p_ract (X : Corner d o) : X.obj.obj.p ≫ ract o X.obj.obj.X = X.obj.obj.p := by
  have h := X.property.2
  have e : (X.obj.obj.p ⊗ₘ o) = (X.obj.obj.p ▷ 𝟙_ B) ≫ (X.obj.obj.X ◁ o) := MonoidalCategory.tensorHom_def _ _
  rw [e, Category.assoc] at h
  have h' : (X.obj.obj.p ▷ 𝟙_ B) ≫ (X.obj.obj.X ◁ o) ≫ (ρ_ X.obj.obj.X).hom =
      (ρ_ X.obj.obj.X).hom ≫ X.obj.obj.p ≫ ract o X.obj.obj.X := by
    unfold ract
    rw [← Category.assoc (ρ_ X.obj.obj.X).hom, ← rightUnitor_naturality, Category.assoc, Iso.hom_inv_id_assoc]
  rw [h'] at h
  exact (cancel_epi (ρ_ X.obj.obj.X).hom).1 h

/-! ### Representatives of the arrows of the corner -/

/-- **A representative of an arrow of the corner**: an arrow `F` of the base whose cut by the projection of the
source is the underlying arrow. -/
def Rep {X Y : Corner d o} (φ : X ⟶ Y) (F : X.obj.obj.X ⟶ Y.obj.obj.X) : Prop := und φ = X.obj.obj.p ≫ F

/-- Corner maps represented by maps agreeing after the source projection are equal. -/
theorem Rep.eq {X Y : Corner d o} {φ ψ : X ⟶ Y} {F G : X.obj.obj.X ⟶ Y.obj.obj.X} (hφ : Rep φ F)
    (hψ : Rep ψ G) (h : X.obj.obj.p ≫ F = X.obj.obj.p ≫ G) : φ = ψ :=
  und_ext (hφ.trans (h.trans hψ.symm))

/-- Every corner map is represented by its underlying map. -/
theorem rep_und {X Y : Corner d o} (φ : X ⟶ Y) : Rep φ (und φ) := (p_und φ).symm

/-- Representations compose. -/
theorem rep_comp {X Y Z : Corner d o} {φ : X ⟶ Y} {ψ : Y ⟶ Z} {F : X.obj.obj.X ⟶ Y.obj.obj.X}
    {G : Y.obj.obj.X ⟶ Z.obj.obj.X} (hφ : Rep φ F) (hψ : Rep ψ G) : Rep (φ ≫ ψ) (F ≫ G) := by
  unfold Rep at *
  rw [und_comp, hψ, ← Category.assoc (und φ), und_p, hφ, Category.assoc]

/-- The identity of the corner is represented by the identity. -/
theorem rep_id (X : Corner d o) : Rep (𝟙 X) (𝟙 _) := by
  unfold Rep
  rw [und_id, Category.comp_id]

/-- Representations are preserved by tensor products. -/
theorem rep_tensorHom {X Y X' Y' : Corner d o} {φ : X ⟶ Y} {ψ : X' ⟶ Y'} {F : X.obj.obj.X ⟶ Y.obj.obj.X}
    {G : X'.obj.obj.X ⟶ Y'.obj.obj.X} (hφ : Rep φ F) (hψ : Rep ψ G) : Rep (φ ⊗ₘ ψ) (F ⊗ₘ G) := by
  unfold Rep at *
  rw [und_tensorHom, hφ, hψ]
  change _ = (X.obj.obj.p ⊗ₘ X'.obj.obj.p) ≫ (F ⊗ₘ G)
  rw [tensorHom_comp_tensorHom]

/-- Representations are preserved by left whiskering. -/
theorem rep_whiskerLeft (W : Corner d o) {Y Z : Corner d o} {ψ : Y ⟶ Z} {G : Y.obj.obj.X ⟶ Z.obj.obj.X}
    (hψ : Rep ψ G) : Rep (W ◁ ψ) (W.obj.obj.X ◁ G) := by
  unfold Rep at *
  rw [und_whiskerLeft, hψ]
  change _ = (W.obj.obj.p ⊗ₘ Y.obj.obj.p) ≫ (W.obj.obj.X ◁ G)
  rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.comp_id]

/-- Representations are preserved by right whiskering. -/
theorem rep_whiskerRight {Y Z : Corner d o} {φ : Y ⟶ Z} {F : Y.obj.obj.X ⟶ Z.obj.obj.X} (hφ : Rep φ F)
    (W : Corner d o) : Rep (φ ▷ W) (F ▷ W.obj.obj.X) := by
  unfold Rep at *
  rw [und_whiskerRight, hφ]
  change _ = (Y.obj.obj.p ⊗ₘ W.obj.obj.p) ≫ (F ▷ W.obj.obj.X)
  rw [← tensorHom_id, tensorHom_comp_tensorHom, Category.comp_id]

/-- The associator of the corner is represented by the associator. -/
theorem rep_associator_hom (X Y Z : Corner d o) : Rep (α_ X Y Z).hom (α_ _ _ _).hom := rfl

/-- The inverse associator of the corner is represented by the inverse associator. -/
theorem rep_associator_inv (X Y Z : Corner d o) : Rep (α_ X Y Z).inv (α_ _ _ _).inv := rfl

/-- The left unitor of the corner is represented by the left unitor. -/
theorem rep_leftUnitor_hom (X : Corner d o) : Rep (λ_ X).hom (λ_ _).hom := rfl

/-- The inverse left unitor of the corner is represented by the inverse left unitor. -/
theorem rep_leftUnitor_inv (X : Corner d o) : Rep (λ_ X).inv (λ_ _).inv := rfl

/-- The right unitor of the corner is represented by the right unitor. -/
theorem rep_rightUnitor_hom (X : Corner d o) : Rep (ρ_ X).hom (ρ_ _).hom := rfl

/-- The inverse right unitor of the corner is represented by the inverse right unitor. -/
theorem rep_rightUnitor_inv (X : Corner d o) : Rep (ρ_ X).inv (ρ_ _).inv := rfl

/-- Representations are preserved by scalar multiplication. -/
theorem rep_smul (c : ℂ) {X Y : Corner d o} {φ : X ⟶ Y} {F : X.obj.obj.X ⟶ Y.obj.obj.X} (hφ : Rep φ F) :
    Rep (c • φ) (c • F) := by
  unfold Rep at *
  rw [und_smul, hφ, Linear.comp_smul]

/-- Representations are preserved by addition. -/
theorem rep_add {X Y : Corner d o} {φ ψ : X ⟶ Y} {F G : X.obj.obj.X ⟶ Y.obj.obj.X} (hφ : Rep φ F)
    (hψ : Rep ψ G) : Rep (φ + ψ) (F + G) := by
  unfold Rep at *
  rw [und_add, hφ, hψ, Preadditive.comp_add]

/-- The adjoint of an arrow whose representative commutes with the two projections. -/
theorem rep_adjoint {X Y : Corner d o} {φ : X ⟶ Y} {F : X.obj.obj.X ⟶ Y.obj.obj.X} (hφ : Rep φ F)
    (hc : X.obj.obj.p ≫ F = F ≫ Y.obj.obj.p) : Rep ((Corner.dagger (d := d) (o := o)).adjoint φ) (d.adjoint F) := by
  unfold Rep at *
  rw [und_adjoint, hφ, hc, d.adjoint_comp, show d.adjoint Y.obj.obj.p = Y.obj.obj.p from Y.obj.property]

end SymPlGH.Decision.Spaces.Pair.Corner

/-! ### The corner of the natural category of a cut at a component -/

namespace SymPlGH.Evaluation.Odd.Fine

open CategoryTheory MonoidalCategory Idempotents SymPlGH SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains SymPlGH.CompactOpening SymPlGH.IdempotentCompletion

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {D : MonoidalDagger C} {K : CutVacua D}

attribute [local instance] karoubiLinear IdempotentCompletion.monoidal CompactOpening.karoubi_monoidal_preadditive
  CompactOpening.karoubi_monoidal_linear Corner.monoidal

/-- The action of an idempotent closed arrow is idempotent. -/
theorem lact_idem_of {e : 𝟙_ C ⟶ 𝟙_ C} (he : e ≫ e = e) (X : C) : lact e X ≫ lact e X = lact e X := by
  rw [lact_comp, he]

/-- The action of a self-adjoint closed arrow is self-adjoint. -/
theorem adjoint_lact_of {e : 𝟙_ C ⟶ 𝟙_ C} (he : D.adjoint e = e) (X : C) : D.adjoint (lact e X) = lact e X := by
  have hl : D.adjoint (λ_ X).inv = (λ_ X).hom := by rw [← D.adjoint_leftUnitor, D.adjoint_adjoint]
  unfold lact
  rw [D.adjoint_comp, D.adjoint_comp, D.adjoint_leftUnitor, hl, D.adjoint_whiskerRight, he, Category.assoc]

/-- The action of an idempotent closed arrow on a tensor product with a factor commuting with it. -/
theorem lact_tensorHom_of {e : 𝟙_ C ⟶ 𝟙_ C} (he : e ≫ e = e) {X : C} (hX : lact e X = ract e X) (Y : C) :
    lact e X ⊗ₘ lact e Y = lact e (X ⊗ Y) := by
  rw [MonoidalCategory.tensorHom_def, whiskerLeft_lact, ← hX, ← comp_whiskerRight, lact_idem_of he, lact_tensor]

/-- **The cut by an idempotent closed arrow absorbs its action on both ends.** -/
theorem lact_cut_absorb {e : 𝟙_ C ⟶ 𝟙_ C} (he : e ≫ e = e) {X Y : C} (f : X ⟶ Y) :
    lact e X ≫ (lact e X ≫ f) ≫ lact e Y = lact e X ≫ f := by
  simp only [Category.assoc]
  rw [← lact_natural e f, reassoc_of% (lact_idem_of he X), reassoc_of% (lact_idem_of he X)]

/-- An arrow commuting with two idempotents absorbs them. -/
theorem absorb_of_comm {X Y : C} {a : X ⟶ X} {b : Y ⟶ Y} {f : X ⟶ Y} (ha : a ≫ a = a) (hb : b ≫ b = b)
    (h : a ≫ f = f ≫ b) : a ≫ (a ≫ f) ≫ b = a ≫ f := by
  calc a ≫ (a ≫ f) ≫ b = (a ≫ a) ≫ f ≫ b := by simp only [Category.assoc]
    _ = (a ≫ f) ≫ b := by rw [ha, Category.assoc]
    _ = f ≫ b ≫ b := by rw [h, Category.assoc]
    _ = a ≫ f := by rw [hb, h]

/-- **A closed arrow acting equally on both sides of the object of a detector is natural for it.** -/
theorem natural_of_unitCommutes (Xd : DetectorPassage D) {z : 𝟙_ C ⟶ 𝟙_ C} (h : lact z Xd.obj = ract z Xd.obj) :
    Xd.Natural z := by
  have hu : Xd.pass (𝟙_ C) = (ρ_ _).hom ≫ (λ_ _).inv := Xd.unit
  unfold DetectorPassage.Natural
  rw [hu]
  unfold lact ract at h
  have h' := congrArg (fun g => (ρ_ Xd.obj).hom ≫ g ≫ (λ_ Xd.obj).inv) h
  simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id, Iso.hom_inv_id_assoc] at h'
  rw [← h']
  simp only [Category.assoc]

namespace VacuumCrossingsCore

variable (Cr : VacuumCrossingsCore K)

/-- A closed arrow is natural for a detector exactly when it acts equally on both sides of its object
(`natural_of_unitCommutes` for the backward direction). -/
theorem natural_unit_iff (p : Bool) (z : 𝟙_ C ⟶ 𝟙_ C) :
    (Cr.Xs p).Natural z ↔ lact z (Cr.Xs p).obj = ract z (Cr.Xs p).obj := by
  refine ⟨fun h => ?_, natural_of_unitCommutes (Cr.Xs p)⟩
  have hu : (Cr.Xs p).pass (𝟙_ C) = (ρ_ _).hom ≫ (λ_ _).inv := (Cr.Xs p).unit
  unfold DetectorPassage.Natural at h
  rw [hu] at h
  have h' := congrArg (fun g => (ρ_ (Cr.Xs p).obj).inv ≫ g ≫ (λ_ (Cr.Xs p).obj).hom) h
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, Iso.inv_hom_id_assoc] at h'
  unfold lact ract
  rw [← h']

variable {o : 𝟙_ C ⟶ 𝟙_ C} (hco : Cr.Component o)

include hco in
/-- **The action of a component on any object is natural for both strands.** -/
theorem lact_natural_of_component (p : Bool) (X : C) : (Cr.Xs p).Natural (lact o X) := by
  have hA : lact o (Cr.Xs p).obj = ract o (Cr.Xs p).obj := (Cr.natural_unit_iff p o).1 (hco.natural p)
  unfold DetectorPassage.Natural
  rw [whiskerLeft_lact, ← hA, ← lact_tensor, lact_natural, lact_tensor]

/-- **The component as a closed arrow of the natural category of the two strands.** -/
def compNat : 𝟙_ (NaturalCat Cr.Xs) ⟶ 𝟙_ (NaturalCat Cr.Xs) := ⟨o, hco.natural⟩

/-- The component unit is a projection in the natural category. -/
theorem compNat_proj : UnitProj (naturalDagger Cr.Xs) (Cr.compNat hco) :=
  ⟨WideSubcategory.hom_ext _ hco.proj.idem, WideSubcategory.hom_ext _ hco.proj.sa⟩

/-- The fact `UnitProj (naturalDagger Cr.Xs) (Cr.compNat hco)`. -/
instance compNat_fact : Fact (UnitProj (naturalDagger Cr.Xs) (Cr.compNat hco)) := ⟨Cr.compNat_proj hco⟩

/-- **The corner of the natural category of the two strands at a component** Section 44. -/
abbrev CutCorner := Corner (naturalDagger Cr.Xs) (Cr.compNat hco)

/-- The ambient arrow of an arrow of the corner. -/
abbrev cund {X Y : Cr.CutCorner hco} (f : X ⟶ Y) : X.obj.obj.X.obj ⟶ Y.obj.obj.X.obj := (Corner.und f).hom

/-- The action of the component on an object, as an arrow of the natural category. -/
def natLact (X : C) : (⟨X⟩ : NaturalCat Cr.Xs) ⟶ ⟨X⟩ := ⟨lact o X, fun p => Cr.lact_natural_of_component hco p X⟩

/-- **The range `(X, o X)`** of an object on which the component acts equally on both sides. -/
def cutObj (X : C) (hX : lact o X = ract o X) : Cr.CutCorner hco where
  obj := ⟨⟨⟨X⟩, Cr.natLact hco X, WideSubcategory.hom_ext _ (lact_idem_of hco.proj.idem X)⟩,
    WideSubcategory.hom_ext _ (adjoint_lact_of hco.proj.sa X)⟩
  property := by
    constructor
    · apply WideSubcategory.hom_ext
      change (o ⊗ₘ lact o X) ≫ (λ_ X).hom = (λ_ X).hom ≫ lact o X
      have h1 : (o ▷ X) ≫ (λ_ X).hom = (λ_ X).hom ≫ lact o X := by
        unfold lact; simp only [Iso.hom_inv_id_assoc]
      rw [MonoidalCategory.tensorHom_def, Category.assoc, leftUnitor_naturality, ← Category.assoc, h1,
        Category.assoc, lact_idem_of hco.proj.idem X]
    · apply WideSubcategory.hom_ext
      change (lact o X ⊗ₘ o) ≫ (ρ_ X).hom = (ρ_ X).hom ≫ lact o X
      have h1 : (X ◁ o) ≫ (ρ_ X).hom = (ρ_ X).hom ≫ ract o X := by
        unfold ract; simp only [Iso.hom_inv_id_assoc]
      rw [MonoidalCategory.tensorHom_def', Category.assoc, rightUnitor_naturality, ← Category.assoc, h1,
        Category.assoc, ← hX, lact_idem_of hco.proj.idem X]

/-- **The cut `o f` of an arrow natural for both strands** between two ranges `(X, o X)`. -/
def cutHom {X Y : C} {hX : lact o X = ract o X} {hY : lact o Y = ract o Y} (f : X ⟶ Y)
    (hf : ∀ p, (Cr.Xs p).Natural f) : Cr.cutObj hco X hX ⟶ Cr.cutObj hco Y hY :=
  Corner.homMk ⟨lact o X ≫ f, fun p => DetectorPassage.natural_comp (Cr.lact_natural_of_component hco p X) (hf p)⟩
    (WideSubcategory.hom_ext _ (by
      change lact o X ≫ (lact o X ≫ f) ≫ lact o Y = lact o X ≫ f
      simp only [Category.assoc]
      rw [← lact_natural o f, reassoc_of% (lact_idem_of hco.proj.idem X),
        reassoc_of% (lact_idem_of hco.proj.idem X)]))

/-- Maps of the cut corner are determined by their underlying maps. -/
theorem cund_ext {X Y : Cr.CutCorner hco} {f g : X ⟶ Y} (h : Cr.cund hco f = Cr.cund hco g) : f = g :=
  Corner.und_ext (WideSubcategory.hom_ext _ h)

/-- The underlying maps of cut corner maps are natural. -/
theorem cund_natural {X Y : Cr.CutCorner hco} (f : X ⟶ Y) (p : Bool) : (Cr.Xs p).Natural (Cr.cund hco f) :=
  (Corner.und f).property p

/-! ### Arrows between ranges cut by the component -/

/-- **The cut of a natural arrow between two objects of the corner whose projections are the action of the
component.** -/
def cutMap {X Y : Cr.CutCorner hco} (hX : X.obj.obj.p.hom = lact o X.obj.obj.X.obj)
    (hY : Y.obj.obj.p.hom = lact o Y.obj.obj.X.obj) (f : X.obj.obj.X ⟶ Y.obj.obj.X) : X ⟶ Y :=
  Corner.homMk (X.obj.obj.p ≫ f) (WideSubcategory.hom_ext _ (by
    change X.obj.obj.p.hom ≫ (X.obj.obj.p.hom ≫ f.hom) ≫ Y.obj.obj.p.hom = X.obj.obj.p.hom ≫ f.hom
    rw [hX, hY]
    exact lact_cut_absorb hco.proj.idem f.hom))

/-- The cut map is represented by its underlying map. -/
theorem rep_cutMap {X Y : Cr.CutCorner hco} (hX : X.obj.obj.p.hom = lact o X.obj.obj.X.obj)
    (hY : Y.obj.obj.p.hom = lact o Y.obj.obj.X.obj) (f : X.obj.obj.X ⟶ Y.obj.obj.X) :
    Corner.Rep (Cr.cutMap hco hX hY f) f := rfl

include hco in
/-- A natural arrow commutes with the projections that are the action of the component. -/
theorem cutMap_comm {X Y : Cr.CutCorner hco} (hX : X.obj.obj.p.hom = lact o X.obj.obj.X.obj)
    (hY : Y.obj.obj.p.hom = lact o Y.obj.obj.X.obj) (f : X.obj.obj.X ⟶ Y.obj.obj.X) :
    X.obj.obj.p ≫ f = f ≫ Y.obj.obj.p := by
  apply WideSubcategory.hom_ext
  change X.obj.obj.p.hom ≫ f.hom = f.hom ≫ Y.obj.obj.p.hom
  rw [hX, hY, lact_natural]

include hco in
/-- The strand objects commute with the component. -/
theorem strand_comm (p : Bool) : lact o (K.strand p).A.obj = ract o (K.strand p).A.obj :=
  (Cr.natural_unit_iff p o).1 (hco.natural p)

/-- **The cut strand object** `(A, o A)`. -/
abbrev cutA (p : Bool) : Cr.CutCorner hco := Cr.cutObj hco (K.strand p).A.obj (Cr.strand_comm hco p)

/-- The projection of a cut strand is the left action of `o`. -/
theorem cutA_p (p : Bool) : (Cr.cutA hco p).obj.obj.p.hom = lact o (Cr.cutA hco p).obj.obj.X.obj := rfl

/-- The projection of a tensor of cut objects is the left action of `o`. -/
theorem tensor_p {X Y : Cr.CutCorner hco} (hX : X.obj.obj.p.hom = lact o X.obj.obj.X.obj)
    (hY : Y.obj.obj.p.hom = lact o Y.obj.obj.X.obj) (hc : lact o X.obj.obj.X.obj = ract o X.obj.obj.X.obj) :
    (X ⊗ Y).obj.obj.p.hom = lact o (X ⊗ Y).obj.obj.X.obj := by
  change X.obj.obj.p.hom ⊗ₘ Y.obj.obj.p.hom = lact o (X.obj.obj.X.obj ⊗ Y.obj.obj.X.obj)
  rw [hX, hY, lact_tensorHom_of hco.proj.idem hc]

/-- The projection of the unit of the cut corner is the left action of `o`. -/
theorem unit_p : (𝟙_ (Cr.CutCorner hco)).obj.obj.p.hom = lact o (𝟙_ (Cr.CutCorner hco)).obj.obj.X.obj :=
  (lact_unit o).symm

/-- The projection of a tensor of two cut strands is the left action of `o`. -/
theorem cutA2_p (p p' : Bool) :
    (Cr.cutA hco p ⊗ Cr.cutA hco p').obj.obj.p.hom = lact o (Cr.cutA hco p ⊗ Cr.cutA hco p').obj.obj.X.obj :=
  Cr.tensor_p hco (Cr.cutA_p hco p) (Cr.cutA_p hco p') (Cr.strand_comm hco p)

/-! ### The natural arrows of the strands -/

/-- The product of a strand as an arrow of the natural category. -/
def nMul (p : Bool) : (⟨(K.strand p).A.obj⟩ : NaturalCat Cr.Xs) ⊗ ⟨(K.strand p).A.obj⟩ ⟶ ⟨(K.strand p).A.obj⟩ :=
  ⟨(K.strand p).A.mul, fun x => Cr.natMul x p⟩

/-- The unit of a strand as an arrow of the natural category. -/
def nUnit (p : Bool) : 𝟙_ (NaturalCat Cr.Xs) ⟶ ⟨(K.strand p).A.obj⟩ := ⟨(K.strand p).A.unit, fun x => Cr.natUnit x p⟩

/-- The vacuum projection of a strand as an arrow of the natural category. -/
def nProj (p : Bool) : (⟨(K.strand p).A.obj⟩ : NaturalCat Cr.Xs) ⟶ ⟨(K.strand p).A.obj⟩ :=
  ⟨(K.strand p).P, fun x => Cr.natProj x p⟩

/-- The twist of the cut as an arrow of the natural category. -/
def nTau : (⟨(K.strand false).A.obj⟩ : NaturalCat Cr.Xs) ⊗ ⟨(K.strand true).A.obj⟩ ⟶
    ⟨(K.strand true).A.obj⟩ ⊗ ⟨(K.strand false).A.obj⟩ :=
  ⟨K.τ, fun x => Cr.natTau x⟩

/-- The passage of a strand through an object of the natural category. -/
def nPass (p : Bool) (T : NaturalCat Cr.Xs) :
    (⟨(K.strand p).A.obj⟩ : NaturalCat Cr.Xs) ⊗ T ⟶ T ⊗ ⟨(K.strand p).A.obj⟩ :=
  ⟨Cr.pass p T.obj, fun x => Cr.braid x p T.obj⟩

/-! ### The cut strands -/

/-- **The cut of the algebra of a strand** by the component. -/
def cutAlg (p : Bool) : FrobeniusAlgebra (Corner.dagger (d := naturalDagger Cr.Xs) (o := Cr.compNat hco)) where
  obj := Cr.cutA hco p
  mul := Cr.cutMap hco (Cr.cutA2_p hco p p) (Cr.cutA_p hco p) (Cr.nMul p)
  unit := Cr.cutMap hco (Cr.unit_p hco) (Cr.cutA_p hco p) (Cr.nUnit p)
  mul_assoc := Corner.Rep.eq
    (Corner.rep_comp (Corner.rep_whiskerRight (Cr.rep_cutMap hco _ _ _) _) (Cr.rep_cutMap hco _ _ _))
    (Corner.rep_comp (Corner.rep_associator_hom _ _ _)
      (Corner.rep_comp (Corner.rep_whiskerLeft _ (Cr.rep_cutMap hco _ _ _)) (Cr.rep_cutMap hco _ _ _)))
    (congrArg _ (WideSubcategory.hom_ext _ (K.strand p).A.mul_assoc))
  unit_mul := Corner.Rep.eq
    (Corner.rep_comp (Corner.rep_leftUnitor_inv _)
      (Corner.rep_comp (Corner.rep_whiskerRight (Cr.rep_cutMap hco _ _ _) _) (Cr.rep_cutMap hco _ _ _)))
    (Corner.rep_id _) (congrArg _ (WideSubcategory.hom_ext _ (K.strand p).A.unit_mul))
  mul_unit := Corner.Rep.eq
    (Corner.rep_comp (Corner.rep_rightUnitor_inv _)
      (Corner.rep_comp (Corner.rep_whiskerLeft _ (Cr.rep_cutMap hco _ _ _)) (Cr.rep_cutMap hco _ _ _)))
    (Corner.rep_id _) (congrArg _ (WideSubcategory.hom_ext _ (K.strand p).A.mul_unit))
  special := Corner.Rep.eq
    (Corner.rep_comp (Corner.rep_adjoint (Cr.rep_cutMap hco _ _ _)
        (Cr.cutMap_comm hco (Cr.cutA2_p hco p p) (Cr.cutA_p hco p) (Cr.nMul p)))
      (Cr.rep_cutMap hco _ _ _))
    (Corner.rep_id _) (congrArg _ (WideSubcategory.hom_ext _ (K.strand p).A.special))
  frobenius := Corner.Rep.eq
    (Corner.rep_comp (Corner.rep_whiskerLeft _ (Corner.rep_adjoint (Cr.rep_cutMap hco _ _ _)
      (Cr.cutMap_comm hco (Cr.cutA2_p hco p p) (Cr.cutA_p hco p) (Cr.nMul p))))
      (Corner.rep_comp (Corner.rep_associator_inv _ _ _)
        (Corner.rep_whiskerRight (Cr.rep_cutMap hco _ _ _) _)))
    (Corner.rep_comp (Cr.rep_cutMap hco _ _ _)
      (Corner.rep_adjoint (Cr.rep_cutMap hco _ _ _)
        (Cr.cutMap_comm hco (Cr.cutA2_p hco p p) (Cr.cutA_p hco p) (Cr.nMul p))))
    (congrArg _ (WideSubcategory.hom_ext _ (K.strand p).A.frobenius))

/-- The multiplication of the cut algebra is represented by the natural multiplication. -/
theorem rep_cutMul (p : Bool) : Corner.Rep (Cr.cutAlg hco p).mul (Cr.nMul p) := rfl

/-- The unit of the cut algebra is represented by the natural unit. -/
theorem rep_cutUnit (p : Bool) : Corner.Rep (Cr.cutAlg hco p).unit (Cr.nUnit p) := rfl

/-- The natural multiplication commutes with the corner projections. -/
theorem cutMul_comm (p : Bool) :
    (Cr.cutA hco p ⊗ Cr.cutA hco p).obj.obj.p ≫ Cr.nMul p = Cr.nMul p ≫ (Cr.cutA hco p).obj.obj.p :=
  Cr.cutMap_comm hco (Cr.cutA2_p hco p p) (Cr.cutA_p hco p) (Cr.nMul p)
/-- The natural unit commutes with the corner projections. -/
theorem cutUnit_comm (p : Bool) :
    (𝟙_ (Cr.CutCorner hco)).obj.obj.p ≫ Cr.nUnit p = Cr.nUnit p ≫ (Cr.cutA hco p).obj.obj.p :=
  Cr.cutMap_comm hco (Cr.unit_p hco) (Cr.cutA_p hco p) (Cr.nUnit p)


/-- The cut of the vacuum projection of a strand. -/
def cutProj (p : Bool) : Cr.cutA hco p ⟶ Cr.cutA hco p :=
  Cr.cutMap hco (Cr.cutA_p hco p) (Cr.cutA_p hco p) (Cr.nProj p)

/-- The cut projection is represented by the natural projection. -/
theorem rep_cutProj (p : Bool) : Corner.Rep (Cr.cutProj hco p) (Cr.nProj p) := rfl

/-- The natural projection commutes with the corner projection. -/
theorem cutProj_comm (p : Bool) :
    (Cr.cutA hco p).obj.obj.p ≫ Cr.nProj p = Cr.nProj p ≫ (Cr.cutA hco p).obj.obj.p :=
  Cr.cutMap_comm hco (Cr.cutA_p hco p) (Cr.cutA_p hco p) (Cr.nProj p)

/-- **The cut of the vacuum of a strand** by the component (Lemma 15.16 on the component). -/
def cutStrand (p : Bool) : VacuumStrand (Corner.dagger (d := naturalDagger Cr.Xs) (o := Cr.compNat hco)) where
  A := Cr.cutAlg hco p
  P := Cr.cutProj hco p
  s := (K.strand p).s
  s_pos := (K.strand p).s_pos
  adj := Corner.Rep.eq (Corner.rep_adjoint (Cr.rep_cutProj hco p) (Cr.cutProj_comm hco p)) (Cr.rep_cutProj hco p)
    (by congr 1; exact WideSubcategory.hom_ext _ (K.strand p).adj)
  idem := Corner.Rep.eq (Corner.rep_comp (Cr.rep_cutProj hco p) (Cr.rep_cutProj hco p)) (Cr.rep_cutProj hco p)
    (by congr 1; exact WideSubcategory.hom_ext _ (K.strand p).idem)
  ne_zero h := hco.vac_ne p (by
    have e := congrArg (fun φ => Cr.cund hco φ) h
    exact e)
  unit_vac := Corner.Rep.eq (Corner.rep_comp (Cr.rep_cutUnit hco p) (Cr.rep_cutProj hco p)) (Cr.rep_cutUnit hco p)
    (by congr 1; exact WideSubcategory.hom_ext _ (K.strand p).unit_vac)
  exposed := Corner.Rep.eq
    (Corner.rep_comp (Corner.rep_adjoint (Cr.rep_cutMul hco p) (Cr.cutMul_comm hco p))
      (Corner.rep_comp (Corner.rep_whiskerRight (Cr.rep_cutProj hco p) _) (Cr.rep_cutMul hco p)))
    (Corner.rep_smul _ (Corner.rep_id _)) (by congr 1; exact WideSubcategory.hom_ext _ (K.strand p).exposed)
  vacuum := Corner.Rep.eq
    (Corner.rep_comp (Corner.rep_adjoint (Cr.rep_cutMul hco p) (Cr.cutMul_comm hco p))
      (Corner.rep_comp (Corner.rep_tensorHom (Cr.rep_cutProj hco p) (Cr.rep_cutProj hco p)) (Cr.rep_cutMul hco p)))
    (Corner.rep_smul _ (Cr.rep_cutProj hco p))
    (by congr 1; exact WideSubcategory.hom_ext _ (K.strand p).vacuum)
  closed := Corner.Rep.eq
    (Corner.rep_comp (Corner.rep_tensorHom (Cr.rep_cutProj hco p) (Corner.rep_id _))
      (Corner.rep_comp (Cr.rep_cutMul hco p) (Cr.rep_cutProj hco p)))
    (Corner.rep_comp (Corner.rep_tensorHom (Cr.rep_cutProj hco p) (Cr.rep_cutProj hco p)) (Cr.rep_cutMul hco p))
    (by congr 1; exact WideSubcategory.hom_ext _ (K.strand p).closed)
  cupVacuum := Corner.Rep.eq
    (Corner.rep_comp (Corner.rep_comp (Cr.rep_cutUnit hco p)
      (Corner.rep_adjoint (Cr.rep_cutMul hco p) (Cr.cutMul_comm hco p)))
      (Corner.rep_whiskerRight (Cr.rep_cutProj hco p) _))
    (Corner.rep_comp (Corner.rep_comp (Cr.rep_cutUnit hco p)
      (Corner.rep_adjoint (Cr.rep_cutMul hco p) (Cr.cutMul_comm hco p)))
      (Corner.rep_whiskerLeft _ (Cr.rep_cutProj hco p)))
    (by congr 1; exact WideSubcategory.hom_ext _ (K.strand p).cupVacuum)

/-! ### The vacua of the cut strands and their passages -/

/-- The cut of the twist. -/
def cutTau : Cr.cutA hco false ⊗ Cr.cutA hco true ⟶ Cr.cutA hco true ⊗ Cr.cutA hco false :=
  Cr.cutMap hco (Cr.cutA2_p hco false true) (Cr.cutA2_p hco true false) Cr.nTau

/-- The cut twist is represented by the natural twist. -/
theorem rep_cutTau : Corner.Rep (Cr.cutTau hco) Cr.nTau := rfl

/-- The natural twist commutes with the corner projections. -/
theorem cutTau_comm : (Cr.cutA hco false ⊗ Cr.cutA hco true).obj.obj.p ≫ Cr.nTau =
    Cr.nTau ≫ (Cr.cutA hco true ⊗ Cr.cutA hco false).obj.obj.p :=
  Cr.cutMap_comm hco (Cr.cutA2_p hco false true) (Cr.cutA2_p hco true false) Cr.nTau

/-- **The vacua of the cut strands** (Lemma 15.17 on the component). -/
def cutVacua : CutVacua (Corner.dagger (d := naturalDagger Cr.Xs) (o := Cr.compNat hco)) where
  strand p := Cr.cutStrand hco p
  τ := Cr.cutTau hco
  τ_unitary := Corner.Rep.eq
    (Corner.rep_comp (Corner.rep_adjoint (Cr.rep_cutTau hco) (Cr.cutTau_comm hco)) (Cr.rep_cutTau hco))
    (Corner.rep_id _) (by congr 1; exact WideSubcategory.hom_ext _ K.τ_unitary)
  τ_cov := Corner.Rep.eq
    (Corner.rep_comp (Corner.rep_tensorHom (Cr.rep_cutProj hco false) (Cr.rep_cutProj hco true)) (Cr.rep_cutTau hco))
    (Corner.rep_comp (Cr.rep_cutTau hco) (Corner.rep_tensorHom (Cr.rep_cutProj hco true) (Cr.rep_cutProj hco false)))
    (by congr 1; exact WideSubcategory.hom_ext _ K.τ_cov)

/-- The left action of `o` fixes the corner projection. -/
theorem obj_lact_p (Y : Cr.CutCorner hco) : lact o Y.obj.obj.X.obj ≫ Y.obj.obj.p.hom = Y.obj.obj.p.hom :=
  congrArg (fun f => f.hom) (Corner.lact_p Y)

/-- The corner projection is fixed by the right action of `o`. -/
theorem obj_p_ract (Y : Cr.CutCorner hco) : Y.obj.obj.p.hom ≫ ract o Y.obj.obj.X.obj = Y.obj.obj.p.hom :=
  congrArg (fun f => f.hom) (Corner.p_ract Y)

/-- The corner projection is idempotent. -/
theorem obj_p_idem (Y : Cr.CutCorner hco) : Y.obj.obj.p.hom ≫ Y.obj.obj.p.hom = Y.obj.obj.p.hom :=
  congrArg (fun f => f.hom) Y.obj.obj.idem

/-- **The passage of a strand through an object of the corner commutes with the projections**: the projection of
the object is natural for the strand and absorbs the component on both sides. -/
theorem pass_comm (p : Bool) (Y : Cr.CutCorner hco) :
    (lact o (K.strand p).A.obj ⊗ₘ Y.obj.obj.p.hom) ≫ Cr.pass p Y.obj.obj.X.obj =
      Cr.pass p Y.obj.obj.X.obj ≫ (Y.obj.obj.p.hom ⊗ₘ lact o (K.strand p).A.obj) := by
  have hq : (K.strand p).A.obj ◁ Y.obj.obj.p.hom ≫ Cr.pass p Y.obj.obj.X.obj =
      Cr.pass p Y.obj.obj.X.obj ≫ Y.obj.obj.p.hom ▷ (K.strand p).A.obj := Y.obj.obj.p.property p
  have hL : (lact o (K.strand p).A.obj ⊗ₘ Y.obj.obj.p.hom) ≫ Cr.pass p Y.obj.obj.X.obj =
      Cr.pass p Y.obj.obj.X.obj ≫ (Y.obj.obj.p.hom ▷ (K.strand p).A.obj) := by
    rw [MonoidalCategory.tensorHom_def, Category.assoc, hq, ← Category.assoc, ← lact_tensor, lact_natural,
      lact_tensor, Category.assoc, ← comp_whiskerRight, Cr.obj_lact_p hco Y]
  have hR : Cr.pass p Y.obj.obj.X.obj ≫ (Y.obj.obj.p.hom ⊗ₘ lact o (K.strand p).A.obj) =
      Cr.pass p Y.obj.obj.X.obj ≫ (Y.obj.obj.p.hom ▷ (K.strand p).A.obj) := by
    rw [MonoidalCategory.tensorHom_def, whiskerLeft_lact, ← comp_whiskerRight, Cr.obj_p_ract hco Y]
  rw [hL, hR]

/-- **The passage of a cut strand through an object of the corner.** -/
def cutPass (p : Bool) (Y : Cr.CutCorner hco) : Cr.cutA hco p ⊗ Y ⟶ Y ⊗ Cr.cutA hco p :=
  Corner.homMk ((Cr.cutA hco p ⊗ Y).obj.obj.p ≫ Cr.nPass p Y.obj.obj.X) (WideSubcategory.hom_ext _ (by
    change (lact o (K.strand p).A.obj ⊗ₘ Y.obj.obj.p.hom) ≫
        ((lact o (K.strand p).A.obj ⊗ₘ Y.obj.obj.p.hom) ≫ Cr.pass p Y.obj.obj.X.obj) ≫
          (Y.obj.obj.p.hom ⊗ₘ lact o (K.strand p).A.obj) =
      (lact o (K.strand p).A.obj ⊗ₘ Y.obj.obj.p.hom) ≫ Cr.pass p Y.obj.obj.X.obj
    exact absorb_of_comm
      (by rw [tensorHom_comp_tensorHom, lact_idem_of hco.proj.idem, Cr.obj_p_idem hco Y])
      (by rw [tensorHom_comp_tensorHom, lact_idem_of hco.proj.idem, Cr.obj_p_idem hco Y])
      (Cr.pass_comm hco p Y)))

/-- The cut passage is represented by the natural passage. -/
theorem rep_cutPass (p : Bool) (Y : Cr.CutCorner hco) :
    Corner.Rep (Cr.cutPass hco p Y) (Cr.nPass p Y.obj.obj.X) := rfl

/-- The natural passage commutes with the corner projections. -/
theorem cutPass_comm (p : Bool) (Y : Cr.CutCorner hco) :
    (Cr.cutA hco p ⊗ Y).obj.obj.p ≫ Cr.nPass p Y.obj.obj.X =
      Cr.nPass p Y.obj.obj.X ≫ (Y ⊗ Cr.cutA hco p).obj.obj.p :=
  WideSubcategory.hom_ext _ (Cr.pass_comm hco p Y)

/-- **The passages of the cut strands through every object of the corner.** -/
def cutDetectors : VacuumDetectors (Cr.cutVacua hco) where
  pass p Y := Cr.cutPass hco p Y
  tensor p Y Y' := Corner.Rep.eq (Cr.rep_cutPass hco p (Y ⊗ Y'))
    (Corner.rep_comp (Corner.rep_associator_inv _ _ _)
      (Corner.rep_comp (Corner.rep_whiskerRight (Cr.rep_cutPass hco p Y) _)
        (Corner.rep_comp (Corner.rep_associator_hom _ _ _)
          (Corner.rep_comp (Corner.rep_whiskerLeft _ (Cr.rep_cutPass hco p Y'))
            (Corner.rep_associator_inv _ _ _)))))
    (by congr 1; exact WideSubcategory.hom_ext _ (Cr.toVacuumDetectors.tensor p _ _))
  unit p := Corner.Rep.eq (Cr.rep_cutPass hco p _)
    (Corner.rep_comp (Corner.rep_rightUnitor_hom _) (Corner.rep_leftUnitor_inv _))
    (by congr 1; exact WideSubcategory.hom_ext _ (Cr.toVacuumDetectors.unit p))
  unitary p Y := Corner.Rep.eq
    (Corner.rep_comp (Corner.rep_adjoint (Cr.rep_cutPass hco p Y) (Cr.cutPass_comm hco p Y))
      (Cr.rep_cutPass hco p Y))
    (Corner.rep_id _) (by congr 1; exact WideSubcategory.hom_ext _ (Cr.toVacuumDetectors.unitary p _))
  unitary' p Y := Corner.Rep.eq
    (Corner.rep_comp (Cr.rep_cutPass hco p Y)
      (Corner.rep_adjoint (Cr.rep_cutPass hco p Y) (Cr.cutPass_comm hco p Y)))
    (Corner.rep_id _) (by congr 1; exact WideSubcategory.hom_ext _ (Cr.toVacuumDetectors.unitary' p _))

/-- **Every arrow of the corner is natural for the cut strands**: its underlying arrow is natural for the
strands. -/
theorem natural_cut (p : Bool) {T T' : Cr.CutCorner hco} (φ : T ⟶ T') :
    ((Cr.cutDetectors hco).X p).Natural φ := by
  unfold DetectorPassage.Natural
  exact Corner.Rep.eq (Corner.rep_comp (Corner.rep_whiskerLeft _ (Corner.rep_und φ)) (Cr.rep_cutPass hco p T'))
    (Corner.rep_comp (Cr.rep_cutPass hco p T) (Corner.rep_whiskerRight (Corner.rep_und φ) _))
    (by congr 1; exact WideSubcategory.hom_ext _ ((Corner.und φ).property p))

/-! ### The crossings of the cut strands and the scalar closed arrows -/

/-- The component unit is nonzero. -/
theorem compNat_ne : Cr.compNat hco ≠ 0 := by
  intro h
  apply hco.vac_ne true
  have h0 : o = 0 := congrArg (fun f => f.hom) h
  rw [h0]
  unfold lact
  rw [MonoidalPreadditive.zero_whiskerRight, Limits.zero_comp, Limits.comp_zero, Limits.zero_comp]

/-- The component unit is minimal: every unit endomorphism cut by it is a scalar multiple. -/
theorem compNat_min (f : 𝟙_ (NaturalCat Cr.Xs) ⟶ 𝟙_ (NaturalCat Cr.Xs)) :
    ∃ c : ℂ, Cr.compNat hco ≫ f ≫ Cr.compNat hco = c • Cr.compNat hco := by
  obtain ⟨c, hc⟩ := hco.minimal f.hom f.property
  exact ⟨c, WideSubcategory.hom_ext _ hc⟩

/-- **The unit of the corner is simple** (Lemma 15.17): every closed arrow of the corner is the cut of a natural
closed arrow (`cornerUnit_und`), a multiple of the component by its minimality. -/
theorem cut_unitScalar : ScalarSimple (𝟙_ (Cr.CutCorner hco)) :=
  Corner.unit_scalarSimple (Cr.compNat_ne hco) (Cr.compNat_min hco)

/-- **The crossings of the vacua of the cut strands** (Lemma 15.17 on the component): the laws of the crossings of
the strands read through the corner, with the scalar closed arrows of the corner. -/
def cutCrossings : VacuumCrossings (Cr.cutVacua hco) where
  toVacuumDetectors := Cr.cutDetectors hco
  twist := Corner.Rep.eq (Cr.rep_cutPass hco false (Cr.cutA hco true)) (Cr.rep_cutTau hco)
    (WideSubcategory.hom_ext _ (by
      change (lact o (K.strand false).A.obj ⊗ₘ lact o (K.strand true).A.obj) ≫
          Cr.pass false (K.strand true).A.obj =
        (lact o (K.strand false).A.obj ⊗ₘ lact o (K.strand true).A.obj) ≫ K.τ
      rw [lact_tensorHom_of hco.proj.idem (Cr.strand_comm hco false)]
      exact hco.twist))
  twistBack := Corner.Rep.eq (Cr.rep_cutPass hco true (Cr.cutA hco false))
    (Corner.rep_adjoint (Cr.rep_cutTau hco) (Cr.cutTau_comm hco))
    (WideSubcategory.hom_ext _ (by
      change (lact o (K.strand true).A.obj ⊗ₘ lact o (K.strand false).A.obj) ≫
          Cr.pass true (K.strand false).A.obj =
        (lact o (K.strand true).A.obj ⊗ₘ lact o (K.strand false).A.obj) ≫ D.adjoint K.τ
      rw [lact_tensorHom_of hco.proj.idem (Cr.strand_comm hco true)]
      exact hco.twistBack))
  natMul p _ := Cr.natural_cut hco p _
  natUnit p _ := Cr.natural_cut hco p _
  natProj p _ := Cr.natural_cut hco p _
  braid p _ _ := Cr.natural_cut hco p _
  flipUnit p T := Corner.Rep.eq
    (Corner.rep_comp (Corner.rep_leftUnitor_inv _)
      (Corner.rep_comp (Corner.rep_whiskerRight (Cr.rep_cutUnit hco p) _) (Cr.rep_cutPass hco p T)))
    (Corner.rep_comp (Corner.rep_rightUnitor_inv _) (Corner.rep_whiskerLeft _ (Cr.rep_cutUnit hco p)))
    (by congr 1; exact WideSubcategory.hom_ext _ (Cr.flipUnit p T.obj.obj.X.obj))
  flipMul p T := by
    unfold DetectorPassage.MulFlip DetectorPassage.cablePass
    exact Corner.Rep.eq
      (Corner.rep_comp (Corner.rep_whiskerRight (Cr.rep_cutMul hco p) _) (Cr.rep_cutPass hco p T))
      (Corner.rep_comp (Corner.rep_comp (Corner.rep_associator_hom _ _ _)
        (Corner.rep_comp (Corner.rep_whiskerLeft _ (Cr.rep_cutPass hco p T))
          (Corner.rep_comp (Corner.rep_associator_inv _ _ _)
            (Corner.rep_comp (Corner.rep_whiskerRight (Cr.rep_cutPass hco p T) _)
              (Corner.rep_associator_hom _ _ _)))))
        (Corner.rep_whiskerLeft _ (Cr.rep_cutMul hco p)))
      (by congr 1; exact WideSubcategory.hom_ext _ (Cr.flipMul p T.obj.obj.X.obj))
  flipVac p T := Corner.Rep.eq
    (Corner.rep_comp (Corner.rep_whiskerRight (Cr.rep_cutProj hco p) _) (Cr.rep_cutPass hco p T))
    (Corner.rep_comp (Cr.rep_cutPass hco p T) (Corner.rep_whiskerLeft _ (Cr.rep_cutProj hco p)))
    (by congr 1; exact WideSubcategory.hom_ext _ (Cr.flipVac p T.obj.obj.X.obj))
  vacuumLeft p := Corner.Rep.eq
    (Corner.rep_comp (Corner.rep_whiskerRight (Cr.rep_cutProj hco p) _)
      (Corner.rep_comp (Cr.rep_cutPass hco p _) (Cr.rep_cutPass hco p _)))
    (Corner.rep_whiskerRight (Cr.rep_cutProj hco p) _)
    (by congr 1; exact WideSubcategory.hom_ext _ (Cr.vacuumLeft p))
  vacuumRight p := Corner.Rep.eq
    (Corner.rep_comp (Corner.rep_whiskerLeft _ (Cr.rep_cutProj hco p))
      (Corner.rep_comp (Cr.rep_cutPass hco p _) (Cr.rep_cutPass hco p _)))
    (Corner.rep_whiskerLeft _ (Cr.rep_cutProj hco p))
    (by congr 1; exact WideSubcategory.hom_ext _ (Cr.vacuumRight p))
  scalar z _ := (Cr.cut_unitScalar hco).scalar z

/-- **The equal closures of the cut strand cups** (Lemma 15.17 proof), from the equal closures of the strand cups
cut by the component. -/
theorem cutCupClosures (h : Cr.CutCupClosures o) : (Cr.cutCrossings hco).CupClosures := by
  intro p f _
  have hcup : Corner.Rep ((Cr.cutCrossings hco).strandCup p)
      (Cr.nUnit p ≫ (naturalDagger Cr.Xs).adjoint (Cr.nMul p)) :=
    Corner.rep_comp (Cr.rep_cutUnit hco p) (Corner.rep_adjoint (Cr.rep_cutMul hco p) (Cr.cutMul_comm hco p))
  have hcomm := Cr.cutMap_comm hco (Cr.unit_p hco) (Cr.cutA2_p hco p p)
    (Cr.nUnit p ≫ (naturalDagger Cr.Xs).adjoint (Cr.nMul p))
  exact Corner.Rep.eq
    (Corner.rep_comp hcup (Corner.rep_comp (Corner.rep_whiskerLeft _ (Corner.rep_und f))
      (Corner.rep_adjoint hcup hcomm)))
    (Corner.rep_comp hcup (Corner.rep_comp (Corner.rep_whiskerRight (Corner.rep_und f) _)
      (Corner.rep_adjoint hcup hcomm)))
    (WideSubcategory.hom_ext _ (h p (Cr.cund hco f) (fun p' => Cr.cund_natural hco f p')))

end VacuumCrossingsCore

end SymPlGH.Evaluation.Odd.Fine
