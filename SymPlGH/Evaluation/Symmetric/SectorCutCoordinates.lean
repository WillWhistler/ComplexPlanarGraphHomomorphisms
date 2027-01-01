module

public import SymPlGH.Evaluation.Symmetric.ReadingOrbitCutSectors
public import SymPlGH.Evaluation.Symmetric.CentralPointsTensor
public import SymPlGH.Literature.CompactOpeningStateTensor
public import SymPlGH.Evaluation.Ordinary.Palette.StateOrbitCut

/-!
# Coordinates of maps of the central image on the opened points of a sector at the pointed cut category

See Lemmas 17.16 and 17.19 and Section 17.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Symmetric

open CategoryTheory MonoidalCategory Idempotents
open OpenedPoints (tensorPt tensorPt_tensorHom tensorPt_tensorHom_assoc)
open SymPlGH.Decision.Spaces SymPlGH.CompactOpening SymPlGH.ComplexDagger
open Functor.LaxMonoidal Functor.OplaxMonoidal

universe u v uS vS w

variable {P : Type u} [Category.{v} P] [Preadditive P] [Linear ℂ P] [MonoidalCategory P]
  [MonoidalPreadditive P] [MonoidalLinear ℂ P] {paletteDagger : MonoidalDagger P}
variable {E : Type uS} [Category.{vS} E] [MonoidalCategory E] [BraidedCategory E] [Preadditive E] [Linear ℂ E]
  [RightRigidCategory E] {dE : MonoidalDagger E}
  {J' : E ⥤ Center P} [J'.Braided] {F : E ⥤ ModuleCat.{0} ℂ} [F.Braided]
  (K : DaggerFibre dE paletteDagger (centralImage J') F)
  (passageUnitary : ∀ (X : E) (Y : P), paletteDagger.adjoint (centralPassage J' X Y).hom =
    (centralPassage J' X Y).inv)

attribute [local instance] readingCutOpenedMonoidal readingCutOpenedPreadditive readingCutOpenedLinear
  readingCutInclusion

variable (N : CStarNorm (daggerMonoidalOpened K passageUnitary).toComplexDagger) [T : N.TensorContractive]

attribute [local instance] readingCutCompletedMonoidal readingCutCompletedPreadditive readingCutCompletedLinear
  readingCutToCompleted readingCutNKaroubiLinear readingCutNKaroubiMonoidal readingCutNKaroubiPreadditive
  readingCutNKaroubiMonoidalLinear readingCutProjectionMonoidal readingCutProjectionIncl
  readingCutDCProjectionMonoidal readingCutProjectionContractive readingCutProjectionCompleted
  readingCutProjectionCompletedPreadditive readingCutProjectionCompletedLinear readingCutProjectionToCompleted

variable {Ab : Type w} [Group Ab] (S : CompletedOrbitSelection (completedProjectionNorm N) Ab)

attribute [local instance] readingCutResolves readingCutCongruence readingCutQuotientMonoidal
  readingCutQuotientProjection readingCutQuotientPreadditive readingCutQuotientLinear readingCutKaroubiMonoidal
  readingCutKaroubiLinear readingCutKaroubiPreadditive readingCutKaroubiMonoidalLinear
  readingCutCutProjectionMonoidal readingCutCutIncl paletteOrbitCutMonoidal

local notation "DC" => CStarNorm.monoidalDaggerCompleted (daggerMonoidalOpened K passageUnitary) N T
local notation "M" => completedProjectionNorm N
local notation "Jo" => completedOrbitIdeal (M) S.dagger S.dagger_eq S.labels.obj S.labels.inverse
  S.labels.unitIso S.labels.tensorIso S.point
local notation "Dq" => completedOrbitMonoidalDagger (M) S.dagger S.dagger_eq S.labels.obj S.labels.inverse
  S.labels.unitIso S.labels.tensorIso S.point
local notation "OCd" => orbitCutDagger (M) S.dagger S.dagger_eq S.labels.obj S.labels.inverse S.labels.unitIso
  S.labels.tensorIso S.point


attribute [local instance] openedOrbitCutMonoidal openedOrbitCut_additive

/-! ## Sector states and maps of the central image in the opening -/

omit [Preadditive E] [Linear ℂ E] [RightRigidCategory E] in
/-- **A sector state followed by the image of a map of sectors is the sector state of the image vector.** -/
theorem sectorState_comp_source_map {A B : E} (f : A ⟶ B) (x : F.obj A) :
    CompactOpening.comp (sectorState (I := centralImage J') A x) (source ((centralImage J').map f)) =
      sectorState (I := centralImage J') B (F.map f x) := by
  rw [sectorState, sectorState, comp_of_source, ← rightUnitor_naturality, of_balance]

omit [Preadditive E] [Linear ℂ E] [RightRigidCategory E] in
/-- **The unit of the central image followed by the image of a map out of the unit sector is a sector state.** -/
theorem source_unit_map {B : E} (g : 𝟙_ E ⟶ B) :
    source (I := centralImage J') (F := F) (Functor.LaxMonoidal.ε (centralImage J') ≫ (centralImage J').map g) =
      sectorState (I := centralImage J') B (F.map g (Functor.LaxMonoidal.ε F (1 : ℂ))) := by
  first | rw [source, sourceCoefficient, sectorState, ← of_balance] | (rw [source]; dsimp only; rw [sourceCoefficient, sectorState, ← of_balance])
  congr 1
  rw [unitors_equal, rightUnitor_naturality_assoc, Functor.Monoidal.η_ε_assoc, rightUnitor_naturality]

omit [Preadditive E] [Linear ℂ E] in
/-- **The tensor of two sector states followed by the image of a map of sectors, paired with a costate, is a
scalar**: the cap pairing of the costate vector with the image of the tensor vector. -/
theorem sector_tensor_map_costate {A B C : E} (f : A ⊗ B ⟶ C) (x : F.obj A) (y : F.obj B) (z : F.obj (Cᘁ)) :
    CompactOpening.comp (CompactOpening.comp (CompactOpening.comp (source (λ_ (𝟙_ P)).inv)
        (tensorArrow J' (sectorState (I := centralImage J') A x) (sectorState (I := centralImage J') B y)))
        (source (Functor.LaxMonoidal.μ (centralImage J') A B ≫ (centralImage J').map f)))
        (sectorCostate (I := centralImage J') (ε_ C (Cᘁ)) z) =
      source ((fibreCap (F := F) (ε_ C (Cᘁ)) z (F.map f (Functor.LaxMonoidal.μ F A B (x ⊗ₜ[ℂ] y)))) • 𝟙 (𝟙_ P)) := by
  rw [tensorArrow_sectorState, CompactOpening.comp_assoc (sectorState (I := centralImage J') (A ⊗ B) _), source_comp,
    Functor.Monoidal.δ_μ_assoc, sectorState_comp_source_map, sectorState_comp_costate]

omit [Preadditive E] [Linear ℂ E] in
/-- **The unit of the central image followed by the image of a map out of the unit sector, paired with a costate,
is a scalar.** -/
theorem sector_unit_map_costate {C : E} (g : 𝟙_ E ⟶ C) (z : F.obj (Cᘁ)) :
    CompactOpening.comp (source (I := centralImage J') (F := F)
        (Functor.LaxMonoidal.ε (centralImage J') ≫ (centralImage J').map g))
        (sectorCostate (I := centralImage J') (ε_ C (Cᘁ)) z) =
      source ((fibreCap (F := F) (ε_ C (Cᘁ)) z (F.map g (Functor.LaxMonoidal.ε F (1 : ℂ)))) • 𝟙 (𝟙_ P)) := by
  rw [source_unit_map, sectorState_comp_costate]

/-! ## Tensor points along a monoidal functor -/

section TensorMap

variable {Q₁ : Type*} [Category Q₁] [MonoidalCategory Q₁] {Q₂ : Type*} [Category Q₂] [MonoidalCategory Q₂]

omit [Preadditive P] [Linear ℂ P] [MonoidalPreadditive P] [MonoidalLinear ℂ P] in
/-- **A monoidal functor carries the tensor point of two points to the tensor point of their images**, read through
the comparisons. -/
@[reassoc]
theorem tensorPt_map_εIso (Φ : Q₁ ⥤ Q₂) [Φ.Monoidal] {X Y : Q₁} (p : 𝟙_ Q₁ ⟶ X) (q : 𝟙_ Q₁ ⟶ Y) :
    tensorPt ((Functor.Monoidal.εIso Φ).hom ≫ Φ.map p) ((Functor.Monoidal.εIso Φ).hom ≫ Φ.map q) ≫
        Functor.LaxMonoidal.μ Φ X Y = (Functor.Monoidal.εIso Φ).hom ≫ Φ.map (tensorPt p q) := by
  simp only [tensorPt, Functor.map_comp, Functor.Monoidal.map_leftUnitor_inv, Functor.Monoidal.map_tensor,
    Category.assoc, Functor.Monoidal.μ_δ_assoc, Functor.Monoidal.εIso_hom]
  rw [leftUnitor_inv_naturality_assoc, ← tensorHom_def'_assoc, tensorHom_comp_tensorHom_assoc]

end TensorMap

/-! ## Scalars at the pointed cut category -/

omit [MonoidalCategory E] [BraidedCategory E] [Preadditive E] [Linear ℂ E] [RightRigidCategory E] in
/-- Linear functors compose, with every instance found by unification. -/
alias linear_comp_unif := SymPlGH.Evaluation.Ordinary.Palette.linear_comp_of

/-- The functor from the opening to the pointed cut category is `ℂ`-linear. -/
theorem openedOrbitCut_linear : (openedOrbitCut K passageUnitary N S).Linear ℂ := by
  have h₂ : N.toCompleted.Linear ℂ := inferInstance
  have h₃ : (projectionIncl (DC)).Linear ℂ := inferInstance
  have h₄ : (M).toCompleted.Linear ℂ := inferInstance
  have h₅ : (CategoryTheory.Quotient.functor (closedOrbitRel (Jo))).Linear ℂ := inferInstance
  have h₆ : (projectionIncl (Dq)).Linear ℂ := inferInstance
  exact linear_comp_unif _ _ h₂ (linear_comp_unif _ _ h₃ (linear_comp_unif _ _ h₄ (linear_comp_unif _ _ h₅ h₆)))

attribute [local instance] openedOrbitCut_linear

omit [Preadditive E] [Linear ℂ E] [RightRigidCategory E] in
/-- A scalar placed in the trivial sector is the scalar of the opened unit. -/
theorem source_smul_one (c : ℂ) :
    source (I := centralImage J') (F := F) (c • 𝟙 (𝟙_ P)) = c • 𝟙 (𝟙_ (Opened (centralImage J') F)) := by
  rw [source_smul]
  rfl

/-- **A closed scalar of the opening is the same scalar at the pointed cut category.** -/
theorem openedOrbitCut_scalar (c : ℂ) :
    (Functor.Monoidal.εIso (openedOrbitCut K passageUnitary N S)).hom ≫
        (openedOrbitCut K passageUnitary N S).map (c • 𝟙 (𝟙_ (Opened (centralImage J') F))) ≫
        (Functor.Monoidal.εIso (openedOrbitCut K passageUnitary N S)).inv = c • 𝟙 _ := by
  have h₁ : (openedOrbitCut K passageUnitary N S).map (c • 𝟙 (𝟙_ (Opened (centralImage J') F))) =
      c • (openedOrbitCut K passageUnitary N S).map (𝟙 (𝟙_ (Opened (centralImage J') F))) :=
    Functor.map_smul _ _ _
  have h₂ : (openedOrbitCut K passageUnitary N S).map (𝟙 (𝟙_ (Opened (centralImage J') F))) = 𝟙 _ :=
    CategoryTheory.Functor.map_id _ _
  calc (Functor.Monoidal.εIso (openedOrbitCut K passageUnitary N S)).hom ≫
        (openedOrbitCut K passageUnitary N S).map (c • 𝟙 (𝟙_ (Opened (centralImage J') F))) ≫
        (Functor.Monoidal.εIso (openedOrbitCut K passageUnitary N S)).inv =
      (Functor.Monoidal.εIso (openedOrbitCut K passageUnitary N S)).hom ≫ (c • 𝟙 _) ≫
        (Functor.Monoidal.εIso (openedOrbitCut K passageUnitary N S)).inv :=
        congrArg (fun t => (Functor.Monoidal.εIso (openedOrbitCut K passageUnitary N S)).hom ≫ t ≫
          (Functor.Monoidal.εIso (openedOrbitCut K passageUnitary N S)).inv) (h₁.trans (congrArg (c • ·) h₂))
    _ = c • 𝟙 _ := by
        simp only [Linear.smul_comp, Category.id_comp, Linear.comp_smul, Iso.hom_inv_id]

/-! ## Coordinates on the opened points of a sector at the pointed cut category -/

/-- The unit comparison of the inclusion into the opening is the identity. -/
theorem inclusion_ε_eq : Functor.LaxMonoidal.ε (inclusion (centralImage J') F) = 𝟙 _ := by
  unfold readingCutInclusion inclusionMonoidal
  rw [Functor.CoreMonoidal.toMonoidal_toLaxMonoidal, Functor.CoreMonoidal.toLaxMonoidal_ε]
  rfl

/-- The unit comparison of the inclusion into the opening composes as the identity. -/
theorem inclusion_ε_comp {Z : Opened (centralImage J') F} (f : (inclusion (centralImage J') F).obj (𝟙_ P) ⟶ Z) :
    Functor.LaxMonoidal.ε (inclusion (centralImage J') F) ≫ f = f := by
  rw [inclusion_ε_eq]
  exact Category.id_comp f

/-- The tensor comparison of the inclusion into the opening followed by the functor to the pointed cut category,
followed by the image of a map, is that of the functor from the opening followed by the image of the map in the
opening. -/
@[reassoc]
theorem inclOrbitCut_μ_comp (X Y : P) {Z : P} (g : X ⊗ Y ⟶ Z) :
    Functor.LaxMonoidal.μ ((inclusion (centralImage J') F) ⋙ (openedOrbitCut K passageUnitary N S)) X Y ≫
        ((inclusion (centralImage J') F) ⋙ (openedOrbitCut K passageUnitary N S)).map g =
      Functor.LaxMonoidal.μ (openedOrbitCut K passageUnitary N S) ((inclusion (centralImage J') F).obj X)
          ((inclusion (centralImage J') F).obj Y) ≫ (openedOrbitCut K passageUnitary N S).map ((inclusion
              (centralImage J') F).map g) :=
  (Category.assoc _ _ _).trans (congrArg (Functor.LaxMonoidal.μ (openedOrbitCut K passageUnitary N S) ((inclusion
      (centralImage J') F).obj X) ((inclusion (centralImage J') F).obj Y) ≫ ·)
    (((openedOrbitCut K passageUnitary N S).map_comp _ _).symm.trans (congrArg
        (openedOrbitCut K passageUnitary N S).map (inclusion_μ_comp ((inclusion (centralImage J') F).map g)))))

/-- The unit comparison of the inclusion into the opening followed by the functor to the pointed cut category,
followed by the image of a map, is that of the functor from the opening followed by the image of the map in the
opening. -/
@[reassoc]
theorem inclOrbitCut_ε_comp {Z : P} (g : 𝟙_ P ⟶ Z) :
    Functor.LaxMonoidal.ε ((inclusion (centralImage J') F) ⋙ (openedOrbitCut K passageUnitary N S)) ≫ ((inclusion
        (centralImage J') F) ⋙ (openedOrbitCut K passageUnitary N S)).map g =
      Functor.LaxMonoidal.ε (openedOrbitCut K passageUnitary N S) ≫ (openedOrbitCut K passageUnitary N S).map
          ((inclusion (centralImage J') F).map g) :=
  (Category.assoc _ _ _).trans (congrArg (Functor.LaxMonoidal.ε (openedOrbitCut K passageUnitary N S) ≫ ·)
    (((openedOrbitCut K passageUnitary N S).map_comp _ _).symm.trans (congrArg
        (openedOrbitCut K passageUnitary N S).map (inclusion_ε_comp ((inclusion (centralImage J') F).map g)))))

/-- The inclusion into the opening followed by the functor to the pointed cut category preserves the adjoints. -/
theorem inclOrbitCut_map_adjoint {X Y : P} (f : X ⟶ Y) :
    ((inclusion (centralImage J') F) ⋙ (openedOrbitCut K passageUnitary N S)).map (paletteDagger.adjoint f) =
        (OCd).adjoint (((inclusion (centralImage J') F) ⋙ (openedOrbitCut K passageUnitary N S)).map f) :=
  (congrArg (openedOrbitCut K passageUnitary N S).map (openingInclusion_map_adjoint K passageUnitary f)).trans
    ((openedOrbitCut_daggerTensor K passageUnitary N S).map_adjoint _)

/-- The adjoint of an opened point of a sector at the pointed cut category is the image of the costate of the
conjugate vector. -/
theorem cutSector_adjoint (A : E) (z : F.obj A) :
    (OCd).adjoint ((Functor.Monoidal.εIso (openedOrbitCut K passageUnitary N S)).hom ≫
        (openedOrbitCut K passageUnitary N S).map (sectorState (I := centralImage J') A z)) =
      (openedOrbitCut K passageUnitary N S).map (sectorCostate (I := centralImage J') (ε_ A (Aᘁ))
        (K.vectors.conjugate A z)) ≫ (Functor.Monoidal.εIso (openedOrbitCut K passageUnitary N S)).inv :=
  ((OCd).adjoint_comp _ _).trans (congrArg₂ (· ≫ ·)
    (((openedOrbitCut_daggerTensor K passageUnitary N S).map_adjoint _).symm.trans
      (congrArg (openedOrbitCut K passageUnitary N S).map (sectorState_adjoint K passageUnitary A z)))
    (openedOrbitCut_daggerTensor K passageUnitary N S).ε_unitary)

/-- **The coordinates of the image of a map of sectors on the opened points of sectors at the pointed cut category are
scalars**: the cap pairings of the fibre (Lemma 17.19, the same maps on the neutral copies over each label). -/
theorem cutSector_tensor_coord {A B C : E} (f : A ⊗ B ⟶ C) (x : F.obj A) (y : F.obj B) (z : F.obj (Cᘁ)) :
    tensorPt ((Functor.Monoidal.εIso (openedOrbitCut K passageUnitary N S)).hom ≫
          (openedOrbitCut K passageUnitary N S).map (sectorState (I := centralImage J') A x))
        ((Functor.Monoidal.εIso (openedOrbitCut K passageUnitary N S)).hom ≫
          (openedOrbitCut K passageUnitary N S).map (sectorState (I := centralImage J') B y)) ≫
        Functor.LaxMonoidal.μ (openedOrbitCut K passageUnitary N S)
          ((inclusion (centralImage J') F).obj ((centralImage J').obj A))
          ((inclusion (centralImage J') F).obj ((centralImage J').obj B)) ≫
        (openedOrbitCut K passageUnitary N S).map ((inclusion (centralImage J') F).map
          (Functor.LaxMonoidal.μ (centralImage J') A B ≫ (centralImage J').map f)) ≫
        (openedOrbitCut K passageUnitary N S).map (sectorCostate (I := centralImage J') (ε_ C (Cᘁ)) z) ≫
        (Functor.Monoidal.εIso (openedOrbitCut K passageUnitary N S)).inv =
      fibreCap (F := F) (ε_ C (Cᘁ)) z (F.map f (Functor.LaxMonoidal.μ F A B (x ⊗ₜ[ℂ] y))) • 𝟙 _ := by
  have hO : (tensorPt (sectorState (I := centralImage J') A x) (sectorState (I := centralImage J') B y) ≫
      (inclusion (centralImage J') F).map (Functor.LaxMonoidal.μ (centralImage J') A B ≫ (centralImage J').map f)) ≫
      sectorCostate (I := centralImage J') (ε_ C (Cᘁ)) z =
      fibreCap (F := F) (ε_ C (Cᘁ)) z (F.map f (Functor.LaxMonoidal.μ F A B (x ⊗ₜ[ℂ] y))) •
        𝟙 (𝟙_ (Opened (centralImage J') F)) :=
    (sector_tensor_map_costate (J' := J') f x y z).trans (source_smul_one _)
  refine (tensorPt_map_εIso_assoc (openedOrbitCut K passageUnitary N S) (sectorState (I := centralImage J') A x)
    (sectorState (I := centralImage J') B y) _).trans ?_
  refine (congrArg ((Functor.Monoidal.εIso (openedOrbitCut K passageUnitary N S)).hom ≫ ·)
      ((((openedOrbitCut K passageUnitary N S).map_comp_assoc _ _ _).symm.trans
    ((openedOrbitCut K passageUnitary N S).map_comp_assoc _ _ _).symm))).trans ?_
  refine (congrArg (fun t => (Functor.Monoidal.εIso (openedOrbitCut K passageUnitary N S)).hom ≫
      (openedOrbitCut K passageUnitary N S).map t ≫ (Functor.Monoidal.εIso
          (openedOrbitCut K passageUnitary N S)).inv) hO).trans ?_
  exact openedOrbitCut_scalar K passageUnitary N S _

/-- **The coordinates of the image of a map out of the unit sector on the opened points of a sector at the pointed cut
category are scalars.** -/
theorem cutSector_unit_coord {C : E} (g : 𝟙_ E ⟶ C) (z : F.obj (Cᘁ)) :
    (Functor.Monoidal.εIso (openedOrbitCut K passageUnitary N S)).hom ≫
        (openedOrbitCut K passageUnitary N S).map ((inclusion (centralImage J') F).map
          (Functor.LaxMonoidal.ε (centralImage J') ≫ (centralImage J').map g)) ≫
        (openedOrbitCut K passageUnitary N S).map (sectorCostate (I := centralImage J') (ε_ C (Cᘁ)) z) ≫
        (Functor.Monoidal.εIso (openedOrbitCut K passageUnitary N S)).inv =
      fibreCap (F := F) (ε_ C (Cᘁ)) z (F.map g (Functor.LaxMonoidal.ε F (1 : ℂ))) • 𝟙 _ := by
  have hO : (inclusion (centralImage J') F).map (Functor.LaxMonoidal.ε (centralImage J') ≫ (centralImage J').map g) ≫
      sectorCostate (I := centralImage J') (ε_ C (Cᘁ)) z =
      fibreCap (F := F) (ε_ C (Cᘁ)) z (F.map g (Functor.LaxMonoidal.ε F (1 : ℂ))) •
        𝟙 (𝟙_ (Opened (centralImage J') F)) :=
    (sector_unit_map_costate (J' := J') g z).trans (source_smul_one _)
  refine (congrArg ((Functor.Monoidal.εIso (openedOrbitCut K passageUnitary N S)).hom ≫ ·)
      ((openedOrbitCut K passageUnitary N S).map_comp_assoc _ _ _).symm).trans ?_
  refine (congrArg (fun t => (Functor.Monoidal.εIso (openedOrbitCut K passageUnitary N S)).hom ≫
      (openedOrbitCut K passageUnitary N S).map t ≫ (Functor.Monoidal.εIso
          (openedOrbitCut K passageUnitary N S)).inv) hO).trans ?_
  exact openedOrbitCut_scalar K passageUnitary N S _

/-! ## Coordinates on the points of a sector included into an object of the palette -/

/-- **The coordinates of a product on the included opened points of a sector at the pointed cut category are
scalars**, when the product restricts to the sector as the image of a map of sectors:
`(ι ⊗ ι) h ι^* = μ J'(f)`. -/
theorem cutPoints_tensor_coord {A : E} {V : P} (ι : (centralImage J').obj A ⟶ V) (h : V ⊗ V ⟶ V) (f : A ⊗ A ⟶ A)
    (hι : (ι ⊗ₘ ι) ≫ h ≫ paletteDagger.adjoint ι =
      Functor.LaxMonoidal.μ (centralImage J') A A ≫ (centralImage J').map f) (x y z : F.obj A) :
    tensorPt (((Functor.Monoidal.εIso (openedOrbitCut K passageUnitary N S)).hom ≫
          (openedOrbitCut K passageUnitary N S).map (sectorState (I := centralImage J') A x)) ≫
          ((inclusion (centralImage J') F) ⋙ (openedOrbitCut K passageUnitary N S)).map ι)
        (((Functor.Monoidal.εIso (openedOrbitCut K passageUnitary N S)).hom ≫
          (openedOrbitCut K passageUnitary N S).map (sectorState (I := centralImage J') A y)) ≫
          ((inclusion (centralImage J') F) ⋙ (openedOrbitCut K passageUnitary N S)).map ι) ≫
        Functor.LaxMonoidal.μ ((inclusion (centralImage J') F) ⋙ (openedOrbitCut K passageUnitary N S)) V V ≫
        ((inclusion (centralImage J') F) ⋙ (openedOrbitCut K passageUnitary N S)).map h ≫
        (OCd).adjoint (((Functor.Monoidal.εIso (openedOrbitCut K passageUnitary N S)).hom ≫
          (openedOrbitCut K passageUnitary N S).map (sectorState (I := centralImage J') A z)) ≫
          ((inclusion (centralImage J') F) ⋙ (openedOrbitCut K passageUnitary N S)).map ι) =
      fibreCap (F := F) (ε_ A (Aᘁ)) (K.vectors.conjugate A z)
        (F.map f (Functor.LaxMonoidal.μ F A A (x ⊗ₜ[ℂ] y))) • 𝟙 _ := by
  have hadj : (OCd).adjoint (((Functor.Monoidal.εIso (openedOrbitCut K passageUnitary N S)).hom ≫
      (openedOrbitCut K passageUnitary N S).map (sectorState (I := centralImage J') A z)) ≫
      ((inclusion (centralImage J') F) ⋙ (openedOrbitCut K passageUnitary N S)).map ι) =
      ((inclusion (centralImage J') F) ⋙ (openedOrbitCut K passageUnitary N S)).map (paletteDagger.adjoint ι) ≫
        (openedOrbitCut K passageUnitary N S).map (sectorCostate (I := centralImage J') (ε_ A (Aᘁ))
          (K.vectors.conjugate A z)) ≫ (Functor.Monoidal.εIso (openedOrbitCut K passageUnitary N S)).inv :=
    ((OCd).adjoint_comp _ _).trans (congrArg₂ (· ≫ ·)
      (inclOrbitCut_map_adjoint K passageUnitary N S ι).symm
      (cutSector_adjoint K passageUnitary N S A z))
  have hι' : ((ι ⊗ₘ ι) ≫ h) ≫ paletteDagger.adjoint ι =
      Functor.LaxMonoidal.μ (centralImage J') A A ≫ (centralImage J').map f := by
    rw [Category.assoc]
    exact hι
  refine (congrArg (fun t => tensorPt (((Functor.Monoidal.εIso (openedOrbitCut K passageUnitary N S)).hom ≫
          (openedOrbitCut K passageUnitary N S).map (sectorState (I := centralImage J') A x)) ≫
              ((inclusion (centralImage J') F) ⋙ (openedOrbitCut K passageUnitary N S)).map ι) (((Functor.Monoidal.εIso
                  (openedOrbitCut K passageUnitary N S)).hom ≫
          (openedOrbitCut K passageUnitary N S).map (sectorState (I := centralImage J') A y)) ≫
              ((inclusion (centralImage J') F) ⋙ (openedOrbitCut K passageUnitary N S)).map ι) ≫
      Functor.LaxMonoidal.μ ((inclusion (centralImage J') F) ⋙ (openedOrbitCut K passageUnitary N S)) V V ≫
          ((inclusion (centralImage J') F) ⋙ (openedOrbitCut K passageUnitary N S)).map h ≫ t) hadj).trans ?_
  refine (tensorPt_tensorHom_assoc _ _ _ _ _).symm.trans ?_
  refine (congrArg (tensorPt ((Functor.Monoidal.εIso (openedOrbitCut K passageUnitary N S)).hom ≫
          (openedOrbitCut K passageUnitary N S).map (sectorState (I := centralImage J') A x))
              ((Functor.Monoidal.εIso (openedOrbitCut K passageUnitary N S)).hom ≫
          (openedOrbitCut K passageUnitary N S).map (sectorState (I := centralImage J') A y)) ≫ ·)
    (Functor.LaxMonoidal.μ_natural_assoc ((inclusion (centralImage J') F) ⋙
        (openedOrbitCut K passageUnitary N S)) ι ι _)).trans ?_
  refine (congrArg (fun t => tensorPt ((Functor.Monoidal.εIso (openedOrbitCut K passageUnitary N S)).hom ≫
          (openedOrbitCut K passageUnitary N S).map (sectorState (I := centralImage J') A x))
              ((Functor.Monoidal.εIso (openedOrbitCut K passageUnitary N S)).hom ≫
          (openedOrbitCut K passageUnitary N S).map (sectorState (I := centralImage J') A y)) ≫
      Functor.LaxMonoidal.μ ((inclusion (centralImage J') F) ⋙ (openedOrbitCut K passageUnitary N S))
          ((centralImage J').obj A)
          ((centralImage J').obj A) ≫ t)
    ((((inclusion (centralImage J') F) ⋙ (openedOrbitCut K passageUnitary N S)).map_comp_assoc _ _ _).symm.trans
        (((inclusion (centralImage J') F) ⋙ (openedOrbitCut K passageUnitary N S)).map_comp_assoc _ _ _).symm)).trans ?_
  refine (congrArg (fun t => tensorPt ((Functor.Monoidal.εIso (openedOrbitCut K passageUnitary N S)).hom ≫
          (openedOrbitCut K passageUnitary N S).map (sectorState (I := centralImage J') A x))
              ((Functor.Monoidal.εIso (openedOrbitCut K passageUnitary N S)).hom ≫
          (openedOrbitCut K passageUnitary N S).map (sectorState (I := centralImage J') A y)) ≫
      Functor.LaxMonoidal.μ ((inclusion (centralImage J') F) ⋙ (openedOrbitCut K passageUnitary N S))
          ((centralImage J').obj A)
          ((centralImage J').obj A) ≫ ((inclusion (centralImage J') F) ⋙ (openedOrbitCut K passageUnitary N S)).map t ≫
      (openedOrbitCut K passageUnitary N S).map (sectorCostate (I := centralImage J') (ε_ A (Aᘁ))
          (K.vectors.conjugate A z)) ≫ (Functor.Monoidal.εIso (openedOrbitCut K passageUnitary N S)).inv)
    hι').trans ?_
  refine (congrArg (tensorPt ((Functor.Monoidal.εIso (openedOrbitCut K passageUnitary N S)).hom ≫
          (openedOrbitCut K passageUnitary N S).map (sectorState (I := centralImage J') A x))
              ((Functor.Monoidal.εIso (openedOrbitCut K passageUnitary N S)).hom ≫
          (openedOrbitCut K passageUnitary N S).map (sectorState (I := centralImage J') A y)) ≫ ·)
    (inclOrbitCut_μ_comp_assoc K passageUnitary N S _ _ _ _)).trans ?_
  exact cutSector_tensor_coord K passageUnitary N S f x y _

/-- **The coordinates of a unit on the included opened points of a sector at the pointed cut category are scalars**,
when the unit restricts to the sector as the image of a map out of the unit sector: `e ι^* = ε J'(g)`. -/
theorem cutPoints_unit_coord {A : E} {V : P} (ι : (centralImage J').obj A ⟶ V) (e : 𝟙_ P ⟶ V) (g : 𝟙_ E ⟶ A)
    (hι : e ≫ paletteDagger.adjoint ι = Functor.LaxMonoidal.ε (centralImage J') ≫ (centralImage J').map g)
    (z : F.obj A) :
    Functor.LaxMonoidal.ε ((inclusion (centralImage J') F) ⋙ (openedOrbitCut K passageUnitary N S)) ≫ ((inclusion
        (centralImage J') F) ⋙ (openedOrbitCut K passageUnitary N S)).map e ≫
        (OCd).adjoint (((Functor.Monoidal.εIso (openedOrbitCut K passageUnitary N S)).hom ≫
          (openedOrbitCut K passageUnitary N S).map (sectorState (I := centralImage J') A z)) ≫
          ((inclusion (centralImage J') F) ⋙ (openedOrbitCut K passageUnitary N S)).map ι) =
      fibreCap (F := F) (ε_ A (Aᘁ)) (K.vectors.conjugate A z) (F.map g (Functor.LaxMonoidal.ε F (1 : ℂ))) • 𝟙 _ := by
  have hadj : (OCd).adjoint (((Functor.Monoidal.εIso (openedOrbitCut K passageUnitary N S)).hom ≫
      (openedOrbitCut K passageUnitary N S).map (sectorState (I := centralImage J') A z)) ≫
      ((inclusion (centralImage J') F) ⋙ (openedOrbitCut K passageUnitary N S)).map ι) =
      ((inclusion (centralImage J') F) ⋙ (openedOrbitCut K passageUnitary N S)).map (paletteDagger.adjoint ι) ≫
        (openedOrbitCut K passageUnitary N S).map (sectorCostate (I := centralImage J') (ε_ A (Aᘁ))
          (K.vectors.conjugate A z)) ≫ (Functor.Monoidal.εIso (openedOrbitCut K passageUnitary N S)).inv :=
    ((OCd).adjoint_comp _ _).trans (congrArg₂ (· ≫ ·)
      (inclOrbitCut_map_adjoint K passageUnitary N S ι).symm
      (cutSector_adjoint K passageUnitary N S A z))
  refine (congrArg (fun t => Functor.LaxMonoidal.ε ((inclusion (centralImage J') F) ⋙
      (openedOrbitCut K passageUnitary N S)) ≫
      ((inclusion (centralImage J') F) ⋙ (openedOrbitCut K passageUnitary N S)).map e ≫ t) hadj).trans ?_
  refine (congrArg (Functor.LaxMonoidal.ε ((inclusion (centralImage J') F) ⋙ (openedOrbitCut K passageUnitary N S)) ≫ ·)
      (((inclusion (centralImage J') F) ⋙ (openedOrbitCut K passageUnitary N S)).map_comp_assoc _ _ _).symm).trans ?_
  refine (congrArg (fun t => Functor.LaxMonoidal.ε ((inclusion (centralImage J') F) ⋙
      (openedOrbitCut K passageUnitary N S)) ≫
      ((inclusion (centralImage J') F) ⋙ (openedOrbitCut K passageUnitary N S)).map t ≫
      (openedOrbitCut K passageUnitary N S).map (sectorCostate (I := centralImage J') (ε_ A (Aᘁ))
          (K.vectors.conjugate A z)) ≫ (Functor.Monoidal.εIso (openedOrbitCut K passageUnitary N S)).inv) hι).trans ?_
  refine (inclOrbitCut_ε_comp_assoc K passageUnitary N S _ _).trans ?_
  exact cutSector_unit_coord K passageUnitary N S g _

end SymPlGH.Evaluation.Symmetric
