module

public import SymPlGH.Evaluation.Symmetric.OpenedHalfBraidingCentral
public import SymPlGH.Evaluation.Symmetric.FermionBraidingIso
public import SymPlGH.Literature.CompactOpeningDaggerStructure

/-!
# Central objects of the ambient category in the opening

See Section 17. An object of the centre of the ambient category whose
half-braiding is transparent to the central image is an object of the centre of the opening (`openedCenter`), with the
half-braiding read through the inclusion. The inclusion is strict monoidal on arrows, so a morphism of the centre of
the ambient category is one of the opening (`openedCenterHom`), and so are a morphism from a tensor product of two such
objects and a morphism to the unit (`openedCenterTensorHom`, `openedCenterUnitHom`): the tensor half-braiding of two
opened central objects is the inclusion of the tensor half-braiding (`openedCenter_tensor_β`). For a dagger on the
opening restricting to the ambient dagger, the opened half-braiding of a unitary half-braiding is unitary
(`openedHalfBraiding_unitary`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.CompactOpening

open CategoryTheory MonoidalCategory

universe uS vS uC vC

section Center

variable {S : Type uS} [Category.{vS} S] [MonoidalCategory S] [BraidedCategory S]
variable {C : Type uC} [Category.{vC} C] [MonoidalCategory C]
  [Preadditive C] [Linear ℂ C] [MonoidalPreadditive C] [MonoidalLinear ℂ C]
variable (J : S ⥤ Center C) [J.Braided] (F : S ⥤ ModuleCat.{0} ℂ) [F.LaxBraided]

/-- The monoidal structure on `Opened (centralImage J) F`. -/
local instance openedCenterSourceMonoidal : MonoidalCategory (Opened (centralImage J) F) := monoidalOpened J F

/-- **An object with a transparent half-braiding, in the centre of the opening.** -/
def openedCenter {X : C} (hX : HalfBraiding X)
    (t : ∀ A, (centralPassage J A X).inv = (hX.β ((centralImage J).obj A)).hom) :
    Center (Opened (centralImage J) F) :=
  ⟨(inclusion (centralImage J) F).obj X, openedHalfBraiding J F hX t⟩

variable {X X' X'' : C} {hX : HalfBraiding X} {hX' : HalfBraiding X'} {hX'' : HalfBraiding X''}
  (t : ∀ A, (centralPassage J A X).inv = (hX.β ((centralImage J).obj A)).hom)
  (t' : ∀ A, (centralPassage J A X').inv = (hX'.β ((centralImage J).obj A)).hom)
  (t'' : ∀ A, (centralPassage J A X'').inv = (hX''.β ((centralImage J).obj A)).hom)

/-- **A morphism of the centre is a morphism of the centre of the opening.** -/
def openedCenterHom (f : (SymPlGH.Evaluation.Symmetric.centerOf hX) ⟶ (SymPlGH.Evaluation.Symmetric.centerOf hX')) :
    openedCenter J F hX t ⟶ openedCenter J F hX' t' where
  f := (inclusion (centralImage J) F).map f.f
  comm U := by
    let u : C := U
    change comp (rightWhisker u (source (I := centralImage J) (F := F) f.f)) (source (hX'.β u).hom) =
      comp (source (hX.β u).hom) (leftWhisker J u (source (I := centralImage J) (F := F) f.f))
    rw [rightWhisker_source, leftWhisker_source, source_comp, source_comp]
    exact congrArg source (f.comm u)

/-- The inclusion preserves left whiskering. -/
theorem incl_whiskerLeft (W : C) {Y Y' : C} (f : Y ⟶ Y') :
    (inclusion (centralImage J) F).obj W ◁ (inclusion (centralImage J) F).map f =
      (inclusion (centralImage J) F).map (W ◁ f) :=
  leftWhisker_source J W f

/-- The inclusion preserves right whiskering. -/
theorem incl_whiskerRight {Y Y' : C} (f : Y ⟶ Y') (W : C) :
    (inclusion (centralImage J) F).map f ▷ (inclusion (centralImage J) F).obj W =
      (inclusion (centralImage J) F).map (f ▷ W) :=
  rightWhisker_source W f

/-- The half-braiding of a tensor product of opened central objects is the composite of their
    half-braidings. -/
theorem openedCenter_tensor_β (U : C) :
    ((openedCenter J F hX t ⊗ openedCenter J F hX' t').2.β ((inclusion (centralImage J) F).obj U)).hom =
      (inclusion (centralImage J) F).map ((α_ X X' U).hom ≫ (X ◁ (hX'.β U).hom) ≫ (α_ X U X').inv ≫
        ((hX.β U).hom ▷ X') ≫ (α_ U X X').hom) := by
  change comp (source (I := centralImage J) (F := F) (α_ X X' U).hom)
      (comp (leftWhisker J X (source (hX'.β U).hom)) (comp (source (α_ X U X').inv)
        (comp (rightWhisker X' (source (hX.β U).hom)) (source (α_ U X X').hom)))) = _
  rw [leftWhisker_source, rightWhisker_source]
  simp only [source_comp]
  rfl

/-- **A morphism from a tensor product commuting with the tensor half-braiding, in the centre of the opening.** -/
def openedCenterTensorHom (g : X ⊗ X' ⟶ X'')
    (hg : ∀ U, (g ▷ U) ≫ (hX''.β U).hom = ((α_ X X' U).hom ≫ (X ◁ (hX'.β U).hom) ≫ (α_ X U X').inv ≫
      ((hX.β U).hom ▷ X') ≫ (α_ U X X').hom) ≫ (U ◁ g)) :
    openedCenter J F hX t ⊗ openedCenter J F hX' t' ⟶ openedCenter J F hX'' t'' where
  f := (inclusion (centralImage J) F).map g
  comm U := by
    let u : C := U
    have e := openedCenter_tensor_β J F t t' u
    change comp (rightWhisker u (source (I := centralImage J) (F := F) g)) (source (hX''.β u).hom) =
      ((openedCenter J F hX t ⊗ openedCenter J F hX' t').2.β ((inclusion (centralImage J) F).obj u)).hom ≫
        leftWhisker J u (source (I := centralImage J) (F := F) g)
    rw [e]
    change comp (rightWhisker u (source (I := centralImage J) (F := F) g)) (source (hX''.β u).hom) =
      comp (source ((α_ X X' u).hom ≫ (X ◁ (hX'.β u).hom) ≫ (α_ X u X').inv ≫ ((hX.β u).hom ▷ X') ≫
        (α_ u X X').hom)) (leftWhisker J u (source (I := centralImage J) (F := F) g))
    rw [rightWhisker_source, leftWhisker_source, source_comp, source_comp]
    exact congrArg source (hg u)

/-- **A morphism to the unit commuting with the trivial half-braiding, in the centre of the opening.** -/
def openedCenterUnitHom (g : X ⟶ 𝟙_ C)
    (hg : ∀ U, (g ▷ U) ≫ (λ_ U).hom ≫ (ρ_ U).inv = (hX.β U).hom ≫ (U ◁ g)) :
    openedCenter J F hX t ⟶ 𝟙_ (Center (Opened (centralImage J) F)) where
  f := (inclusion (centralImage J) F).map g
  comm U := by
    let u : C := U
    change comp (rightWhisker u (source (I := centralImage J) (F := F) g))
        (comp (source (λ_ u).hom) (source (ρ_ u).inv)) =
      comp (source (hX.β u).hom) (leftWhisker J u (source (I := centralImage J) (F := F) g))
    rw [rightWhisker_source, leftWhisker_source, source_comp, source_comp, source_comp, ← Category.assoc]
    exact congrArg source (by rw [Category.assoc]; exact hg u)

end Center

section Dagger

variable {S : Type uS} [Category.{vS} S] [MonoidalCategory S] [Preadditive S] [Linear ℂ S]
  [RightRigidCategory S] [BraidedCategory S]
variable {C : Type uC} [Category.{vC} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]
variable {dS : MonoidalDagger S} {d : MonoidalDagger C}
variable {J : S ⥤ Center C} [J.Braided] {F : S ⥤ ModuleCat.{0} ℂ} [F.LaxBraided]
  (K : DaggerFibre dS d (centralImage J) F)
  (passageUnitary : ∀ (A : S) (X : C), d.adjoint (centralPassage J A X).hom = (centralPassage J A X).inv)

/-- The monoidal structure on `Opened (centralImage J) F`. -/
local instance openedCenterDaggerMonoidal : MonoidalCategory (Opened (centralImage J) F) := monoidalOpened J F

/-- **The opened half-braiding of a unitary half-braiding is unitary.** -/
theorem openedHalfBraiding_unitary {Z : C} (hb : HalfBraiding Z)
    (t : ∀ A, (centralPassage J A Z).inv = (hb.β ((centralImage J).obj A)).hom)
    (hu : ∀ U, d.adjoint (hb.β U).hom = (hb.β U).inv) (U : Opened (centralImage J) F) :
    (daggerMonoidalOpened K passageUnitary).adjoint ((openedHalfBraiding J F hb t).β U).hom =
      ((openedHalfBraiding J F hb t).β U).inv := by
  let u : C := U
  change K.daggerOpened.adjoint (source (hb.β u).hom) = source (hb.β u).inv
  rw [DaggerFibre.daggerOpened_source, hu]

end Dagger

end SymPlGH.CompactOpening
